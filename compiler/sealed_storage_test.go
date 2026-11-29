package compiler

import (
	"fmt"
	"strings"
	"testing"
)

func TestSealedSumBorrowStorage(t *testing.T) {
	for _, opaque := range []bool{false, true} {
		for _, borrowed := range []bool{false, true} {
			t.Run(fmt.Sprintf("sealed=%t/borrowed=%t", opaque, borrowed), func(t *testing.T) {
				binding := "h := "
				if opaque {
					binding = "h: { Handle: type } = "
				}
				payload := "u8"
				if borrowed {
					payload = "[]u8"
				}
				root := writeModule(t, map[string]string{
					"oak.mod":            helloManifest,
					"handles/handle.oak": "package handles\npub Handle: type = Empty | Data: " + payload + "\n",
					"main.oak":           "package main\n" + binding + "import(\"example.com/hello/handles\")\nforward: (x: h.Handle): h.Handle = x\nmain: (): i32 = 42\n",
				})
				_, err := New().WithPackageDir(root).Check().Get()
				if borrowed {
					if err == nil || !strings.Contains(err.Error(), "OAK-B0109") {
						t.Fatalf("expected a borrow escape, got %v", err)
					}
				} else if err != nil {
					t.Fatal(err)
				}
			})
		}
	}
}
