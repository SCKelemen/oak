//go:build !linux

package main

import "time"

type udpBatchState struct{}

func (s *udpSocket) transferBatch(write bool, data []byte, width int, sizes []uint32, until time.Time) (int, error) {
	return s.portableBatch(write, data, width, sizes, until)
}

func (s *udpSocket) readPayload(buf []byte, _ time.Time) (int, error) {
	return s.Read(buf)
}
