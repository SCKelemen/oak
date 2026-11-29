package main

import "time"

const maxUDPBatch = 32

// Both directions share their gate with the scalar operations. Checking all
// slots before I/O makes a malformed send safe to correct and retry.
func (s *udpSocket) batch(write bool, data []byte, width uint32, sizes []uint32, ms uint32) (int, error) {
	until := time.Now().Add(time.Duration(ms) * time.Millisecond)
	if len(sizes) > maxUDPBatch || uint64(width)*uint64(len(sizes)) > uint64(len(data)) {
		return 0, invalid
	}
	if s.RemoteAddr() == nil {
		return 0, udpBatchNeedsPeer
	}
	if len(sizes) == 0 {
		return 0, nil
	}
	if write {
		for _, n := range sizes {
			if n > width {
				return 0, invalid
			}
			if n > 65535 {
				return 0, tooLarge
			}
		}
		if err := s.write.enter(until); err != nil {
			return 0, networkError(err)
		}
		defer s.write.leave()
		if err := s.SetWriteDeadline(until); err != nil {
			return 0, networkError(err)
		}
	} else {
		if err := s.read.enter(until); err != nil {
			return 0, networkError(err)
		}
		defer s.read.leave()
		if err := s.SetReadDeadline(until); err != nil {
			return 0, networkError(err)
		}
	}
	done, err := s.transferBatch(write, data, int(width), sizes, until)
	if done > 0 {
		return done, nil
	}
	return 0, networkError(err)
}

// A portable batch can complete a partial prefix. A read waits for one
// datagram only. Staging it preserves both the full length and slot padding.
func (s *udpSocket) portableBatch(write bool, data []byte, width int, sizes []uint32, until time.Time) (int, error) {
	if write {
		for i, n := range sizes {
			at := i * width
			if _, err := s.Write(data[at : at+int(n)]); err != nil {
				return i, err
			}
		}
		return len(sizes), nil
	}
	if len(s.scratch) < 65536 {
		s.scratch = make([]byte, 65536)
	}
	s.readWait.beforeRead(until)
	n, err := s.Read(s.scratch)
	if err != nil {
		return 0, err
	}
	copy(data[:width], s.scratch[:n])
	sizes[0] = uint32(n)
	return 1, nil
}
