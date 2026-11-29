package main

import (
	"io"
	"testing"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// lib-networking 6: -17 is the wire sentinel for io.EOF (.End); a non-standard
// gRPC status code 17 must map to codes.Unknown (-2), never to -17.
func TestWireCodeSeparatesEOFFromStatus17(t *testing.T) {
	if got := wireCode(io.EOF); got != -17 {
		t.Fatalf("wireCode(io.EOF) = %d, want -17", got)
	}
	if got := wireCode(status.Error(codes.Code(17), "custom")); got == -17 || got != -int64(codes.Unknown) {
		t.Fatalf("wireCode(status 17) = %d, want %d (must not collide with EOF -17)", got, -int64(codes.Unknown))
	}
	if got := wireCode(status.Error(codes.Unauthenticated, "denied")); got != -int64(codes.Unauthenticated) {
		t.Fatalf("wireCode(Unauthenticated) = %d, want %d", got, -int64(codes.Unauthenticated))
	}
}
