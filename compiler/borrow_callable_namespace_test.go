package compiler

import (
	"strings"
	"testing"
)

func TestBorrowEffectsUseCallableIdentity(t *testing.T) {
	for _, test := range []struct {
		name, free, method, call string
		conflicts                bool
	}{
		{"direct free writer", "data[0] = 42; true", "true", "touch()", true},
		{"transitive free writer", "data[0] = 42; true", "true", "relay()", true},
		{"direct method writer", "true", "data[0] = 42; true", "flag.touch()", true},
		{"pure free", "true", "data[0] = 42; true", "touch()", false},
		{"pure method", "data[0] = 42; true", "true", "flag.touch()", false},
	} {
		for _, order := range []string{"method first", "free first"} {
			t.Run(test.name+"/"+order, func(t *testing.T) {
				free := "touch: (): Bool { " + test.free + " }\n"
				method := "fn (f: Flag) touch(): Bool { " + test.method + " }\n"
				decls := free + method
				if order == "method first" {
					decls = method + free
				}
				src := "Flag: type = Off | On\ndata: [1]u32\n" + decls +
					"relay: (): Bool = touch()\nprobe: (flag: Flag): Bool { v := view(&data); ok := " + test.call + "; ok && v[0] == 0 }"
				_, err := New().WithSource("effects.oak", src).Check().Get()
				if test.conflicts {
					if err == nil || !strings.Contains(err.Error(), "OAK-B") {
						t.Fatalf("wanted borrow conflict, got %v", err)
					}
				} else if err != nil {
					t.Fatal(err)
				}
			})
		}
	}
}
