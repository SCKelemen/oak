package main

import (
	"bytes"
	"context"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
)

// Supply a regular channel to application code. Both invocation paths are
// intercepted before grpc-go picks a transport or starts a connection.
func stubUnary(path string, request, response []byte, code codes.Code) (*grpc.ClientConn, error) {
	if !validMethod(path) || code > codes.Unauthenticated {
		return nil, invalid
	}
	if len(request) > messageLimit || len(response) > messageLimit {
		return nil, tooLarge
	}
	want, reply := bytes.Clone(request), bytes.Clone(response)
	call := func(ctx context.Context, method string, in, out any, _ *grpc.ClientConn, _ grpc.UnaryInvoker, _ ...grpc.CallOption) error {
		if err := ctx.Err(); err != nil {
			return status.FromContextError(err).Err()
		}
		if method != path {
			return status.Error(codes.Unimplemented, "unexpected RPC method")
		}
		if !bytes.Equal(*in.(*[]byte), want) {
			return status.Error(codes.InvalidArgument, "unexpected request message")
		}
		if code != codes.OK {
			return status.Error(code, "configured RPC status")
		}
		*out.(*[]byte) = bytes.Clone(reply)
		return nil
	}
	noStream := func(context.Context, *grpc.StreamDesc, *grpc.ClientConn, string, grpc.Streamer, ...grpc.CallOption) (grpc.ClientStream, error) {
		return nil, status.Error(codes.Unimplemented, "unary test channel")
	}
	return grpc.NewClient("passthrough:///fixture", grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithUnaryInterceptor(call), grpc.WithStreamInterceptor(noStream))
}
