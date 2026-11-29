package main

import (
	"bytes"
	"io"
	"log"
	"net/http"
	"os"
	"strconv"
	"time"
)

func main() {
	url, method := os.Args[1], os.Args[2]
	size, _ := strconv.Atoi(os.Args[3])
	count, _ := strconv.Atoi(os.Args[4])
	dst := make([]byte, size+1)
	payload := make([]byte, size)
	c := &http.Client{Timeout: 30 * time.Second}
	for i := 0; i < count; i++ {
		var body io.Reader
		if method == "POST" {
			body = bytes.NewReader(payload)
		}
		req, err := http.NewRequest(method, url, body)
		if err != nil {
			log.Fatal(err)
		}
		resp, err := c.Do(req)
		if err != nil {
			log.Fatal(err)
		}
		n, err := io.ReadFull(resp.Body, dst)
		resp.Body.Close()
		if err != io.ErrUnexpectedEOF || n != size || resp.StatusCode != 200 || dst[0] != 42 || dst[size-1] != 42 {
			log.Fatal("bad response")
		}
	}
}
