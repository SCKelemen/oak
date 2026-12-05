package main

import (
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"io"
	"net"
	"net/http"
	"os"
	"sync"
	"time"

	"github.com/quic-go/quic-go"
	"github.com/quic-go/quic-go/http3"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

func networkError(err error) error {
	if err == nil || err == io.EOF {
		return err
	}
	if errors.Is(err, context.Canceled) {
		return status.FromContextError(context.Canceled).Err()
	}
	var certErr *tls.CertificateVerificationError
	if errors.As(err, &certErr) {
		return status.Error(codes.Unauthenticated, certErr.Error())
	}
	var timeout net.Error
	if errors.As(err, &timeout) && timeout.Timeout() {
		return status.FromContextError(context.DeadlineExceeded).Err()
	}
	if _, ok := status.FromError(err); ok {
		return err
	}
	return status.Error(codes.Unavailable, err.Error())
}

// A nonempty root file supplies the trust anchors for this client. The
// standard TLS verifier always checks the chain and the peer's hostname.
func clientTLS(version uint32, roots string) (*tls.Config, error) {
	conf := &tls.Config{MinVersion: tls.VersionTLS12}
	switch version {
	case 0:
	case 12:
		conf.MaxVersion = tls.VersionTLS12
	case 13:
		conf.MinVersion = tls.VersionTLS13
	default:
		return nil, invalid
	}
	if roots != "" {
		pem, err := os.ReadFile(roots)
		if err != nil {
			return nil, status.Error(codes.InvalidArgument, err.Error())
		}
		conf.RootCAs = x509.NewCertPool()
		if !conf.RootCAs.AppendCertsFromPEM(pem) {
			return nil, invalid
		}
	}
	return conf, nil
}

type httpClient struct {
	mu         sync.RWMutex
	headers    http.Header
	requireTLS bool
	protocol   uint32
	client     http.Client
	close      func()
}

var webClients handles[*httpClient]

func newHTTPClient(protocol, version uint32, roots string) (*httpClient, error) {
	conf, err := clientTLS(version, roots)
	if err != nil {
		return nil, err
	}
	c := &httpClient{protocol: protocol, requireTLS: version != 0 || roots != "" || protocol == 3, headers: make(http.Header)}
	switch protocol {
	case 0, 1, 2:
		protocols := new(http.Protocols)
		protocols.SetHTTP1(protocol != 2)
		protocols.SetHTTP2(protocol != 1)
		protocols.SetUnencryptedHTTP2(protocol == 2)
		var tr *http.Transport
		if dt, ok := http.DefaultTransport.(*http.Transport); ok {
			tr = dt.Clone()
		} else {
			tr = &http.Transport{
				Proxy: http.ProxyFromEnvironment,
				DialContext: (&net.Dialer{
					Timeout:   30 * time.Second,
					KeepAlive: 30 * time.Second,
				}).DialContext,
				MaxIdleConns:          100,
				IdleConnTimeout:       90 * time.Second,
				TLSHandshakeTimeout:   10 * time.Second,
				ExpectContinueTimeout: 1 * time.Second,
			}
		}
		tr.Protocols = protocols
		tr.TLSClientConfig = conf
		c.client.Transport = tr
		c.close = tr.CloseIdleConnections
	case 3:
		if version == 12 {
			return nil, invalid
		}
		tr := &http3.Transport{TLSClientConfig: conf}
		c.client.Transport = tr
		c.close = func() { _ = tr.Close() }
	default:
		return nil, invalid
	}
	c.client.CheckRedirect = func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }
	return c, nil
}

type responseInfo struct{ status, size, protocol, tls uint32 }

func (c *httpClient) open(ctx context.Context, method, url, media string, body []byte, follow bool) (*http.Response, error) {
	if len(body) > messageLimit {
		return nil, tooLarge
	}
	req, err := c.request(ctx, method, url, media)
	if err != nil {
		return nil, err
	}
	if len(body) != 0 {
		data := &requestBytes{original: body, unread: body}
		req.Body, req.GetBody, req.ContentLength = data, data.replay, int64(len(body))
		defer data.detach()
	}
	return c.send(req, follow)
}

func (c *httpClient) request(ctx context.Context, method, url, media string) (*http.Request, error) {
	req, err := http.NewRequestWithContext(ctx, method, url, nil)
	if err != nil {
		return nil, invalid
	}
	if req.URL.Host == "" || (req.URL.Scheme != "http" && req.URL.Scheme != "https") || (c.requireTLS && req.URL.Scheme != "https") {
		return nil, invalid
	}
	c.mu.RLock()
	if len(c.headers) > 0 {
		req.Header = c.headers.Clone()
	}
	c.mu.RUnlock()
	if host := req.Header.Get("Host"); host != "" {
		req.Host = host
		req.Header.Del("Host")
	}
	if media != "" && req.Header.Get("Content-Type") == "" {
		req.Header.Set("Content-Type", media)
	}
	return req, nil
}

func (c *httpClient) send(req *http.Request, follow bool) (*http.Response, error) {
	client := &c.client
	if follow {
		redirecting := c.client
		client = &redirecting
		client.CheckRedirect = func(next *http.Request, via []*http.Request) error {
			if len(via) >= 11 {
				return status.Error(codes.OutOfRange, "redirect limit exceeded")
			}
			if next.URL.Scheme != "http" && next.URL.Scheme != "https" {
				return invalid
			}
			if next.URL.Scheme != "https" {
				if c.requireTLS || (len(via) > 0 && (via[0].URL.Scheme == "https" || via[len(via)-1].URL.Scheme == "https")) {
					return invalid
				}
			}
			return nil
		}
	}
	resp, err := client.Do(req)
	if err != nil {
		return nil, networkError(err)
	}
	if c.protocol != 0 && uint32(resp.ProtoMajor) != c.protocol || (c.protocol == 1 && resp.ProtoMinor != 1) {
		_ = resp.Body.Close()
		return nil, status.Error(codes.FailedPrecondition, "peer negotiated a different HTTP version")
	}
	return resp, nil
}

func responseMetadata(resp *http.Response) responseInfo {
	info := responseInfo{status: uint32(resp.StatusCode), protocol: uint32(resp.ProtoMajor)}
	if resp.TLS != nil {
		switch resp.TLS.Version {
		case tls.VersionTLS12:
			info.tls = 12
		case tls.VersionTLS13:
			info.tls = 13
		}
	}
	return info
}

func (c *httpClient) fetch(ctx context.Context, method, url, media string, body, dst []byte) (responseInfo, error) {
	return c.fetchBody(ctx, method, url, media, body, dst, false)
}

func (c *httpClient) fetchBody(ctx context.Context, method, url, media string, body, dst []byte, direct bool) (responseInfo, error) {
	resp, err := c.open(ctx, method, url, media, body, false)
	if err != nil {
		return responseInfo{}, err
	}
	defer resp.Body.Close()
	limit := len(dst)
	if !direct {
		limit = min(limit, messageLimit)
	}
	// HEAD and 304 can advertise the size of a different response's body.
	// Even when the advertised length fits, read to EOF and enforce bounds.
	if method != http.MethodHead && !noResponseContent(resp.StatusCode) && resp.ContentLength > int64(limit) {
		return responseInfo{}, tooLarge
	}
	var n int
	if direct {
		n, err = readHTTPInto(resp.Body, dst)
	} else {
		n, err = readBoundedHTTPBody(resp.Body, dst)
	}
	if err != nil {
		return responseInfo{}, networkError(err)
	}
	info := responseMetadata(resp)
	info.size = uint32(n)
	return info, nil
}

type byteStream interface {
	io.ReadWriteCloser
	SetReadDeadline(time.Time) error
	SetWriteDeadline(time.Time) error
}

var byteStreams handles[byteStream]
var tcpListeners handles[net.Listener]
var quicListeners handles[*quic.Listener]
var quicConns handles[*quic.Conn]

func serverTLS(cert, key, alpn string) (*tls.Config, error) {
	pair, err := tls.LoadX509KeyPair(cert, key)
	if err != nil {
		return nil, status.Error(codes.InvalidArgument, err.Error())
	}
	config := &tls.Config{MinVersion: tls.VersionTLS12, Certificates: []tls.Certificate{pair}}
	if alpn != "" {
		config.NextProtos = []string{alpn}
		config.MinVersion = tls.VersionTLS13
	}
	return config, nil
}
func streamIO(s byteStream, data []byte, write bool, ms uint32) (int, error) {
	until := time.Now().Add(time.Duration(ms) * time.Millisecond)
	if write {
		if err := s.SetWriteDeadline(until); err != nil {
			return 0, networkError(err)
		}
		n, err := s.Write(data)
		if n > 0 {
			return n, nil
		}
		return n, networkError(err)
	}
	if err := s.SetReadDeadline(until); err != nil {
		return 0, networkError(err)
	}
	n, err := s.Read(data)
	if n > 0 || err == io.EOF {
		return n, nil
	}
	return n, networkError(err)
}
