// A single loopback connection per trial. Time the interval between request
// arrivals after warmup, including the client's consumption of each response.
package main

import (
	"bytes"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strconv"
	"time"
)

func main() {
	method := os.Args[1]
	size, _ := strconv.Atoi(os.Args[2])
	warm, _ := strconv.Atoi(os.Args[3])
	runs, _ := strconv.Atoi(os.Args[4])
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println("http://" + ln.Addr().String() + "/bench")
	reply := bytes.Repeat([]byte{42}, size)
	expected := make([]byte, size)
	buf := make([]byte, size+1)
	var start time.Time
	var calls int
	var remote string
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if calls == warm {
			start = time.Now()
		}
		if calls == warm+runs {
			fmt.Println(time.Since(start).Nanoseconds())
		}
		calls++
		if remote == "" {
			remote = r.RemoteAddr
		}
		if r.Method != method || r.RemoteAddr != remote || r.Proto != "HTTP/1.1" {
			log.Fatal("unexpected request or connection")
		}
		n, err := io.ReadFull(r.Body, buf)
		if err != io.EOF && err != io.ErrUnexpectedEOF {
			log.Fatal("unexpected request size or read error")
		}
		if (method == "GET" && n != 0) || (method == "POST" && !bytes.Equal(buf[:n], expected)) {
			log.Fatal("wrong request body")
		}
		w.Header().Set("Content-Length", strconv.Itoa(size))
		_, _ = w.Write(reply)
	})
	log.Fatal(http.Serve(ln, handler))
}
