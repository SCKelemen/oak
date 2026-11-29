//go:build !darwin

package main

import (
	"net"
	"time"
)

type udpReadWait struct{}

func (*udpReadWait) init(*net.UDPConn)   {}
func (udpReadWait) beforeRead(time.Time) {}
