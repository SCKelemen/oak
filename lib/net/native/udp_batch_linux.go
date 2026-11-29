package main

/*
#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <sys/socket.h>
#include <sys/uio.h>

// Keep the kernel ABI layout in libc and the message vectors on the stack.
// The pointers are borrowed only until this nonblocking syscall returns.
#cgo noescape oak_udp_mmsg
#cgo nocallback oak_udp_mmsg
static int oak_udp_mmsg(int fd, int writing, uint8_t *data, size_t width, uint32_t *sizes, unsigned count) {
    struct mmsghdr msgs[32] = {0};
    struct iovec vec[32];
    if (count > 32) return -EINVAL;
    for (unsigned i = 0; i < count; i++) {
        vec[i].iov_base = width ? data + i * width : NULL;
        vec[i].iov_len = writing ? sizes[i] : width;
        msgs[i].msg_hdr.msg_iov = &vec[i];
        msgs[i].msg_hdr.msg_iovlen = 1;
    }
    if (writing) {
        int n = sendmmsg(fd, msgs, count, MSG_DONTWAIT | MSG_NOSIGNAL);
        return n < 0 ? -errno : n;
    }
    int n = recvmmsg(fd, msgs, count, MSG_DONTWAIT | MSG_TRUNC, NULL);
    if (n < 0) return -errno;
    for (int i = 0; i < n; i++) sizes[i] = msgs[i].msg_len;
    return n;
}
*/
import "C"

import (
	"syscall"
	"time"
	"unsafe"
)

type udpBatchState struct{ read, write *udpBatchCall }

// One call per direction, owned by its deadline gate. Bind the callback once.
type udpBatchCall struct {
	raw     syscall.RawConn
	attempt func(uintptr) bool
	writing C.int
	data    []byte
	width   int
	sizes   []uint32
	result  int
}

func (b *udpBatchCall) try(fd uintptr) bool {
	b.result = int(C.oak_udp_mmsg(C.int(fd), b.writing, (*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(b.data))),
		C.size_t(b.width), (*C.uint32_t)(unsafe.Pointer(unsafe.SliceData(b.sizes))), C.uint(len(b.sizes))))
	return b.result != -int(syscall.EAGAIN)
}

func (s *udpSocket) transferBatch(write bool, data []byte, width int, sizes []uint32, until time.Time) (int, error) {
	slot := &s.batches.read
	if write {
		slot = &s.batches.write
	}
	if *slot == nil {
		raw, err := s.SyscallConn()
		if err != nil {
			return 0, err
		}
		b := &udpBatchCall{raw: raw}
		if write {
			b.writing = 1
		}
		b.attempt = b.try
		*slot = b
	}
	b := *slot
	b.data, b.width, b.sizes = data, width, sizes
	defer func() { b.data, b.sizes = nil, nil }()
	for {
		var err error
		if write {
			err = b.raw.Write(b.attempt)
		} else {
			err = b.raw.Read(b.attempt)
		}
		if err != nil {
			return 0, err
		}
		if b.result >= 0 {
			return b.result, nil
		}
		switch errno := syscall.Errno(-b.result); errno {
		case syscall.EINTR:
			// Re-enter RawConn so the original deadline and close are observed.
		case syscall.ENOSYS:
			return s.portableBatch(write, data, width, sizes, until)
		default:
			return 0, errno
		}
	}
}
