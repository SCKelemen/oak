package compiler

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"testing"

	"github.com/SCKelemen/oak/modules"
	"github.com/SCKelemen/oak/packageapi"
)

// modules-packages F5 end-to-end: downloading top -> mid -> lib into a fresh
// cache with VerifyArchiveAPI must succeed when top pins only mid, and the
// resulting cached graph must check cleanly.
func TestTransitiveDownloadWithVerifyArchiveAPI(t *testing.T) {
	var server *httptest.Server
	var libTar, midTar []byte
	server = httptest.NewTLSServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/lib.tar.gz":
			_, _ = w.Write(libTar)
		case "/mid.tar.gz":
			_, _ = w.Write(midTar)
		default:
			http.NotFound(w, r)
		}
	}))
	t.Cleanup(server.Close)

	libDir := writeModule(t, map[string]string{
		"oak.mod":       "module example.org/lib\noak 0.1.0\nversion 0.1.0\n",
		"geom/geom.oak": "package geom\n\npub one: (): i32 = 1\n",
	})
	libSnap, err := ModuleAPISnapshot(libDir, "0.1.0")
	if err != nil {
		t.Fatal(err)
	}
	libAPI, _ := json.Marshal(libSnap)
	libTar, libDigest, err := modules.Pack(libDir, "lib-0.1.0", libAPI)
	if err != nil {
		t.Fatal(err)
	}

	// Stage lib into a temporary cache so mid can be snapshotted and packed.
	packCache := t.TempDir()
	t.Setenv("OAKMODCACHE", packCache)
	packFetcher := &modules.Fetcher{Client: server.Client(), Cache: packCache, Verify: VerifyArchiveAPI}
	if err := packFetcher.Download(context.Background(), modules.Manifest{
		Path: "example.org/packer",
		Requires: []modules.Requirement{{
			Path: "example.org/lib", Version: packageapi.Version{Minor: 1},
			Location: server.URL + "/lib.tar.gz", Digest: libDigest,
		}},
		Replaces: map[string]string{},
	}); err != nil {
		t.Fatal(err)
	}

	midDir := writeModule(t, map[string]string{
		"oak.mod":       fmt.Sprintf("module example.org/mid\noak 0.1.0\nversion 0.1.0\nrequire example.org/lib 0.1.0 %s/lib.tar.gz %s\n", server.URL, libDigest),
		"wrap/wrap.oak": "package wrap\n\nimport(\"example.org/lib/geom\")\n\npub two: (): i32 = geom.one() + 1\n",
	})
	midSnap, err := ModuleAPISnapshot(midDir, "0.1.0")
	if err != nil {
		t.Fatal(err)
	}
	midAPI, _ := json.Marshal(midSnap)
	midTar, midDigest, err := modules.Pack(midDir, "mid-0.1.0", midAPI)
	if err != nil {
		t.Fatal(err)
	}

	// Fresh cache: top requires only mid; Download must fetch & verify lib first,
	// then verify mid's api.json against the freshly populated cache.
	freshCache := t.TempDir()
	t.Setenv("OAKMODCACHE", freshCache)
	freshFetcher := &modules.Fetcher{Client: server.Client(), Cache: freshCache, Verify: VerifyArchiveAPI}
	topManifest := modules.Manifest{
		Path: "example.org/top",
		Requires: []modules.Requirement{{
			Path: "example.org/mid", Version: packageapi.Version{Minor: 1},
			Location: server.URL + "/mid.tar.gz", Digest: midDigest,
		}},
		Replaces: map[string]string{},
	}
	if err := freshFetcher.Download(context.Background(), topManifest); err != nil {
		t.Fatalf("fresh-cache transitive download with VerifyArchiveAPI failed: %v", err)
	}

	topDir := writeModule(t, map[string]string{
		"oak.mod":  fmt.Sprintf("module example.org/top\noak 0.1.0\nrequire example.org/mid 0.1.0 %s/mid.tar.gz %s\n", server.URL, midDigest),
		"main.oak": "package main\n\nimport(\"example.org/mid/wrap\")\n\nmain: (): i32 = wrap.two() - 2\n",
	})
	if _, err := New().WithPackageDir(topDir).WithModuleCache(freshCache).Check().Get(); err != nil {
		t.Fatalf("building top against fresh transitive cache failed: %v", err)
	}
}
