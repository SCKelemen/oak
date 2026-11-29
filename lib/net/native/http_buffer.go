package main

import (
	"bytes"
	"io"
	"net/http"
	"sync"
)

// Deliver final bytes before reporting the terminal error on the next read.
func readHTTPChunk(body io.Reader, dst []byte, terminal *error) (int, error) {
	if len(dst) == 0 {
		return 0, invalid
	}
	for empty := 0; *terminal == nil; empty++ {
		n, err := body.Read(dst)
		*terminal = err
		if n != 0 {
			return n, nil
		}
		if err == nil && empty == 99 {
			*terminal = io.ErrNoProgress
		}
	}
	if *terminal == io.EOF {
		return 0, nil
	}
	return 0, networkError(*terminal)
}

// The caller has opted into direct writes and discards dst on error.
func readHTTPInto(body io.Reader, dst []byte) (int, error) {
	var terminal error
	total := 0
	for total < len(dst) {
		n, err := readHTTPChunk(body, dst[total:], &terminal)
		total += n
		if n == 0 {
			return total, err
		}
	}
	if terminal == io.EOF || body == http.NoBody {
		return total, nil
	}
	// Some readers report EOF on a separate read even for an exact fit.
	if total == 0 {
		var probe [1]byte
		return 0, checkHTTPEnd(body, probe[:], &terminal)
	}
	last := dst[total-1:]
	saved := last[0]
	err := checkHTTPEnd(body, last, &terminal)
	last[0] = saved
	return total, err
}

func checkHTTPEnd(body io.Reader, probe []byte, terminal *error) error {
	n, err := readHTTPChunk(body, probe, terminal)
	if n != 0 {
		return tooLarge
	}
	return err
}

// A buffered request commits its destination only after the entire body
// succeeds. Stage it in fixed-size blocks shared by client and server reads.
const httpBlockSize = 16 << 10

type httpBlock struct {
	data [httpBlockSize + 1]byte // one extra byte detects overflow at the limit
	next *httpBlock
}

var httpBlocks = sync.Pool{New: func() any { return new(httpBlock) }}

func readBoundedHTTPBody(body io.Reader, dst []byte) (int, error) {
	if body == http.NoBody {
		return 0, nil
	}
	limit := min(len(dst), messageLimit)
	first := httpBlocks.Get().(*httpBlock)
	defer func() {
		for block := first; block != nil; {
			next := block.next
			block.next = nil
			httpBlocks.Put(block)
			block = next
		}
	}()
	block := first
	total, used := 0, 0
	for emptyReads := 0; ; {
		want := min(httpBlockSize-used, limit-total)
		if total+want == limit {
			want++ // read at most one byte beyond the caller's limit
		}
		n, err := body.Read(block.data[used : used+want])
		total += n
		used += n
		if err != nil && err != io.EOF {
			return 0, err
		}
		if total > limit {
			return 0, tooLarge
		}
		if err == io.EOF {
			break
		}
		if n == 0 {
			emptyReads++
			if emptyReads == 100 {
				return 0, io.ErrNoProgress
			}
		} else {
			emptyReads = 0
		}
		if used == httpBlockSize && total < limit {
			block.next = httpBlocks.Get().(*httpBlock)
			block = block.next
			used = 0
		}
	}
	for block, offset := first, 0; offset < total; block = block.next {
		n := min(httpBlockSize, total-offset)
		copy(dst[offset:offset+n], block.data[:n])
		offset += n
	}
	return total, nil
}

// The transport can still be uploading when it returns response headers.
// Borrow the Oak slice during Do. Before crossing back into Oak, preserve
// just the suffix a background reader may still need. Redirects and retries
// get independent owned readers while the original body is in scope.
type requestBytes struct {
	mu       sync.Mutex
	original []byte
	unread   []byte
	closed   bool
}

func (b *requestBytes) Read(dst []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.closed {
		return 0, io.ErrClosedPipe
	}
	if len(b.unread) == 0 {
		return 0, io.EOF
	}
	n := copy(dst, b.unread)
	b.unread = b.unread[n:]
	return n, nil
}

func (b *requestBytes) Close() error {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.closed = true
	b.unread = nil
	return nil
}

func (b *requestBytes) replay() (io.ReadCloser, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.original == nil {
		return nil, io.ErrClosedPipe
	}
	return io.NopCloser(bytes.NewReader(bytes.Clone(b.original))), nil
}

func (b *requestBytes) detach() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.original = nil
	if len(b.unread) == 0 {
		b.unread = nil
	} else {
		b.unread = bytes.Clone(b.unread)
	}
}
