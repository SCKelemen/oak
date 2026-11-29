//go:build !linux

package main

import "time"

func (s *udpSocket) readPayload(buf []byte, _ time.Time) (int, error) {
	return s.Read(buf)
}
