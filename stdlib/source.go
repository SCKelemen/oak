// Package stdlib embeds Oak source, not host-language implementations.
package stdlib

import (
	_ "embed"
	"regexp"
	"strings"
	"sync"
)

// coreSource is the bootstrap core prelude a qualified standard library
// package loads unqualified (docs/spec/75-standard-library.md section 5):
// Optional/Option, Result, Ordering, and Overflow. import(std) adds the
// legacy flat surface below.
//
//go:embed core.oak
var coreSource string

// baseSource is the legacy bootstrap module import(std) begins with: the
// core plus the collection helpers that have not yet moved into qualified
// packages.
//
//go:embed std.oak
var baseSource string

// bytes is the first freestanding foundation package cut out of the flat
// bootstrap prelude. The compatibility flat import is derived below.
//
//go:embed bytes.oak
var bytesSource string

//go:embed slices.oak
var slicesSource string

// bitset is the second freestanding foundation package cut out of the flat
// bootstrap prelude. Its compatibility spelling is derived below.
//
//go:embed bitset.oak
var bitsetSource string

// cmp is three-way comparison over the core Ordering type: the Ordering
// algebra, machine-integer compare/min/max/clamp, and the explicit total and
// partial float orders. It is a library package only (import("cmp")), never
// spliced into import(std): compare, reverse, and then stay behind the
// qualifier.
//
//go:embed cmp.oak
var cmpSource string

// endian is the fixed-width integer codec over caller-owned byte storage.
// The compatibility flat import is derived below.
//
//go:embed endian.oak
var endianSource string

// bits is the leaf of the library: counting, rotation, reversal, and
// multiword arithmetic on fixed-width unsigned integers
// (docs/spec/74-bits.md). It imports nothing and has no flat spelling:
// import(std) never carried these names, so none is derived.
//
//go:embed bits.oak
var bitsSource string

// strconv converts machine integers to and from ASCII text in caller-owned
// byte storage (docs/spec/73-strconv.md). It depends on the core only, so the
// text packages above it share one digit engine. The compatibility flat
// import is derived below.
//
//go:embed strconv.oak
var strconvSource string

// buffer is the allocation-free contiguous byte queue and value-state builder.
// The compatibility flat import is derived below.
//
//go:embed buffer.oak
var bufferSource string

// array_list is the allocation-free bounded vector over caller storage.
// The compatibility flat import is derived below.
//
//go:embed array_list.oak
var arrayListSource string

// The host compiler composes bounded frontier helpers into import(std).
// Generated target code keeps no runtime module descriptor.
//
//go:embed causal_frontier.oak
var causalFrontierSource string

//go:embed strings.oak
var stringsSource string

//go:embed unicode.oak
var unicodeSource string

//go:embed bufio.oak
var bufioSource string

//go:embed json.oak
var jsonSource string

// utf8 is the UTF-8 leaf (docs/spec/72-utf8.md): one package in three
// files, joined below as time's two are. utf8.oak holds the package clause
// and the vector validator, utf8_scalar.oak the scalar operations the text
// packages build on, and utf8_table.oak the Table 3-7 kernel both read.
// Only the scalar file and the kernel enter the flat prelude: the vector
// validator's names (valid, locate) stay qualified.
//
//go:embed utf8.oak
var utf8VectorSource string

//go:embed utf8_scalar.oak
var utf8ScalarSource string

// utf8TableSource is the leaf's one shared fragment. It is part of package
// utf8 and is also compiled into package strings (stringsPackageSource): the
// forced inliner expands private helpers of the calling package only
// (docs/spec/90-backend.md section 9), and strings.utf8_decode needs the
// kernel inside its loads. One source text, a private instance in each of
// the two packages, and exactly one in any flat view.
//
//go:embed utf8_table.oak
var utf8TableSource string

var utf8Source = utf8VectorSource + "\n" + utf8ScalarSource + "\n" + utf8TableSource

var stringsPackageSource = stringsSource + "\n" + utf8TableSource

//go:embed literals.oak
var literalsSource string

//go:embed wide.oak
var wideSource string

//go:embed filters.oak
var filtersSource string

//go:embed hash_table.oak
var hashTableSource string

//go:embed bitset_algebra.oak
var bitsetAlgebraSource string

// sort, varint and random are spliced into the flat prelude like the
// collections: sorting and searching over spans, LEB128/ZigZag integers,
// and a deterministic xoshiro256** stream.
//
//go:embed sort.oak
var sortSource string

//go:embed varint.oak
var varintSource string

//go:embed glob.oak
var globSource string

//go:embed regex.oak
var regexSource string

//go:embed net.oak
var netSource string

//go:embed net/mail.oak
var netMailSource string

//go:embed net/http.oak
var httpSource string

//go:embed net/grpc.oak
var grpcSource string

//go:embed net/tcp.oak
var tcpSource string

//go:embed net/udp.oak
var udpSource string

//go:embed net/quic.oak
var quicSource string

//go:embed net/tls.oak
var tlsSource string

//go:embed net/stream.oak
var netStreamSource string

//go:embed net/status.oak
var netStatusSource string

//go:embed net/internal/nettest.oak
var netTestSource string

//go:embed net/http/httptest.oak
var httpTestSource string

//go:embed net/grpc/grpctest.oak
var grpcTestSource string

//go:embed protobuf.oak
var protobufSource string

//go:embed random.oak
var randomSource string

// uuid: RFC 9562 values (versions 1, 3, 4, 5, 6, 7, 8 and a monotonic
// version 7 generator) over the random and encoding packages
// (stdlib/README.md); a library package and part of the flat prelude.
//
// AsmUnit is an AArch64 `.oakasm` translation unit beside a library
// package (docs/spec/94-assembler.md section 7): the loader attaches it when
// the package is imported, with its function names rewritten to the
// package's internal names, so the units pair with the package's
// declarations exactly as a root package's units do.
type AsmUnit struct {
	Path string
	Text string
}

// The hash package's AArch64 kernels: CRC-32C through crc32cx and SHA-256
// through the SHA-2 extension. Each pairs with an Oak declaration that keeps
// its portable body, so the extraction, the interpreter, and non-AArch64
// builds see the same definition the unit is checked against.
//
//go:embed hash.arm64.oakasm
var hashAsmSource string

// AsmUnits lists the asm units of each library package by package path.
var AsmUnits = map[string][]AsmUnit{
	"hash": {{Path: "<stdlib>/hash.arm64.oakasm", Text: hashAsmSource}},
}

//go:embed uuid.oak
var uuidSource string

// uuidsecure is a library package only (import("uuidsecure")): version 4 and
// 7 UUIDs whose random bits come from a crypto/drbg generator.
//
//go:embed uuidsecure.oak
var uuidsecureSource string

// uuidsimd is a library package only (import("uuidsimd")): the hyphenated
// text of a buffer of UUIDs over the portable 128-bit vectors.
//
//go:embed uuidsimd.oak
var uuidsimdSource string

// uuidshared is a library package only (import("uuidshared")): a monotonic
// version 7 generator in one atomic word, shared by threads without a lock.
//
//go:embed uuidshared.oak
var uuidsharedSource string

// path: slash-separated paths and glob patterns with Go's path semantics
// (stdlib/README.md); a library package and part of the flat prelude.
//
//go:embed path.oak
var pathSource string

// reduce: reductions whose grouping is a language fact — the balanced
// binary-counter tree and the sequential left fold (docs/spec/55-parallelism.md
// section 4); a library package and part of the flat prelude.
//
//go:embed reduce.oak
var reduceSource string

//go:embed tensor.oak
var tensorSource string

// shape: matrices whose dimensions are const parameters, so shape
// agreement is a type equation (docs/spec/56-kernels.md section 8b).
//
//go:embed shape.oak
var shapeSource string

// strided is a library package only (import("strided")): the strided view
// algebra, rank 1 through 4, as plain values (named strided because view
// is a builtin);
// lifted from the ml tensor compiler (ml RFC 0006 item 1).
//
//go:embed strided.oak
var stridedSource string

// canon is a library package only (import("canon")): the canonical
// order's rules (lane counts, tiling, split-K) with their measured
// constants, and canonical_sum over reduce.lanes; lifted from the ml
// tensor compiler (ml RFC 0006 item 3).
//
//go:embed canon.oak
var canonSource string

// kernels is a library package only (import("kernels")): the canonical
// matvec, the wide row sum and the layer norm as kernel declarations, the
// specification faster kernels are checked against; lifted from the ml
// tensor compiler (ml RFC 0006 item 2).
//
//go:embed kernels.oak
var kernelsSource string

// grapheme: UAX #29 extended grapheme cluster segmentation over UTF-8 views
// (stdlib/README.md); a library package and part of the flat prelude.
//
//go:embed grapheme.oak
var graphemeSource string

// normalize: UAX #15 normalization forms over UTF-8 views
// (stdlib/README.md); a library package and part of the flat prelude.
//
//go:embed normalize.oak
var normalizeSource string

// float: shortest and correctly rounded decimal text for f64 and f32
// (stdlib/README.md); a library package and part of the flat prelude.
//
//go:embed float.oak
var floatSource string

// encoding: hex, base64, base32 and percent codecs over borrowed bytes
// (stdlib/README.md); a library package and part of the flat prelude.
//
//go:embed encoding.oak
var encodingSource string

// url is spliced into the flat prelude like the collections: RFC 3986
// reference parsing and resolution over caller storage (stdlib/README.md).
//
//go:embed url.oak
var urlSource string

// math is a library package only (import("math")), never spliced into the
// flat prelude: its names (exp, log, ...) are too common to land
// unqualified in every program (docs/spec/20-types.md section 11.3.6).
//
//go:embed math.oak
var mathSource string

// hash is a library package only (import("hash")): SHA-256 and CRC-32C in
// Oak (stdlib/README.md), bit-identical across the interpreter and backends.
//
//go:embed hash.oak
var hashSource string

// Experimental crypto packages remain qualified and outside import(std).
//
//go:embed crypto/subtle.oak
var cryptoSubtleSource string

//go:embed crypto/hmac.oak
var cryptoHMACSource string

//go:embed crypto/hkdf.oak
var cryptoHKDFSource string

//go:embed crypto/x25519.oak
var cryptoX25519Source string

// mx is a library package only (import("mx")): the OCP Microscaling MXFP4
// block format — E2M1 elements under an E8M0 block scale — in Oak
// (docs/spec/20-types.md section 11.3.1a).
//
//go:embed mx.oak
var mxSource string

// time is a library package only (import("time")): instants, durations,
// the proleptic Gregorian calendar and RFC 3339 text in Oak, with no clock
// (stdlib/README.md); its names (instant_add, weekday, ...) stay qualified.
//
//go:embed time.oak
var timeBaseSource string

//go:embed time_calendar.oak
var timeCalendarSource string

var timeSource = timeBaseSource + "\n" + timeCalendarSource

// timesim is a library package only (import("timesim")): drives a simulated
// TimeSource from the event queue, injects tape-drawn clock faults, and
// generates the instants, durations and text that break time code
// (110-testing.md, "Simulated time").
//
//go:embed timesim.oak
var timesimSource string

// timenative is a library package only (import("timenative")): the native
// TimeSource realization in pure Oak — clock_gettime as an extern, the
// clock ids as target constants (docs/spec/92-ffi.md section 2.11).
//
//go:embed timenative.oak
var timenativeSource string

// timehost is the freestanding realization of the time port
// (docs/spec/90-backend.md §2a): the two clocks are extern hooks the
// kernel or firmware defines, so no target constant and no libc.
//
//go:embed timehost.oak
var timehostSource string

// objc is a library package only (import("objc")), Darwin-only: the
// Objective-C runtime's class and selector lookups; messages are sent with
// the language form c.msg_send (docs/spec/92-ffi.md section 2.12).
//
//go:embed objc.oak
var objcSource string

// host is a library package only (import("host")): the host boundary's
// write hook from Oak (docs/spec/90-backend.md §2a) — the same program
// prints on the host and over a UART on firmware.
//
//go:embed host.oak
var hostSource string

// process is a library package only (import("process")): a program's
// arguments and environment as one value over caller-owned storage, pure,
// captured at the edge by processnative and simulated by processsim.
//
//go:embed process.oak
var processSource string

// processnative is a library package only (import("processnative")): the
// platform layer's capture of the host's arguments and environment into a
// process value (Host.Read), over the code generator's shims.
//
//go:embed processnative.oak
var processnativeSource string

// processsim is a library package only (import("processsim")): process
// inputs drawn from the choice tape for property tests, fuzzing and
// deterministic simulation.
//
//go:embed processsim.oak
var processsimSource string

// stream is a library package only (import("stream")): the byte-stream
// contract — what one read or write reports, the in-memory realization,
// and the bounded read_full, write_all and copy machines
// (docs/spec/122-stream.md). Freestanding; the edges below depend on it.
//
//go:embed stream.oak
var streamSource string

// streamnative is a library package only (import("streamnative")): the
// platform layer's byte-stream edge, filling and draining buffer cursors
// from and to descriptors (Host.Read, Host.Write).
//
//go:embed streamnative.oak
var streamnativeSource string

// streamsim is a library package only (import("streamsim")): simulated
// byte-stream edges over buffer cursors, with tape-drawn short reads and
// writes, errors and early ends of input.
//
//go:embed streamsim.oak
var streamsimSource string

// crypto/drbg is a library package only (import("crypto/drbg")): HMAC_DRBG
// over HMAC-SHA-256 (NIST SP 800-90A), a pure, seedable generator.
//
//go:embed crypto/drbg.oak
var cryptoDRBGSource string

// entropynative is a library package only (import("entropynative")): the
// platform layer's operating-system entropy (Host.Entropy) for seeding.
//
//go:embed entropynative.oak
var entropynativeSource string

// entropysim is a library package only (import("entropysim")): entropy and
// generator seeds drawn from the choice tape.
//
//go:embed entropysim.oak
var entropysimSource string

// pagesnative is a library package only (import("pagesnative")): the
// platform layer's page memory from the host (Memory.Allocate), owned as a
// Buffer and handed to arenas.
//
//go:embed pagesnative.oak
var pagesnativeSource string

// slab is a library package only (import("slab")): a bounded typed slab
// over caller-owned storage with generation handles
// (docs/spec/60-effects-allocation.md sections 7 and 8).
//
//go:embed slab.oak
var slabSource string

// intrusive is a library package only (import("intrusive")): index-linked
// intrusive lists, ordered trees, a chained hash set, an addressable heap
// and a timer wheel over caller-owned hook arrays (stdlib/README.md,
// "Intrusive containers"); the legacy prelude's slist_*/dlist_* stay as
// they are.
//
//go:embed intrusive.oak
var intrusiveBaseSource string

//go:embed intrusive_list.oak
var intrusiveListSource string

//go:embed intrusive_tree.oak
var intrusiveTreeSource string

//go:embed intrusive_hash.oak
var intrusiveHashSource string

//go:embed intrusive_bulk.oak
var intrusiveBulkSource string

var intrusiveSource = intrusiveBaseSource + "\n" + intrusiveListSource + "\n" + intrusiveTreeSource + "\n" + intrusiveHashSource + "\n" + intrusiveBulkSource

// rings is a library package only (import("rings")): SPSC and MPSC rings
// over caller-owned storage as consumers of the memory model
// (docs/spec/65-machine-memory.md section 1; dbs ask 8).
//
//go:embed rings.oak
var ringsSource string

// sync is a library package only (import("sync")): mutex, semaphore,
// reader-writer mutex, once, wait group, event, spin lock, sequence lock
// and atomic helpers over caller-owned storage, as consumers of the memory
// model (docs/spec/65-machine-memory.md section 1). The waiting operations
// are step machines; syncnative drives them on operating-system threads
// through a parking shim (stdlib/native/oak_sync_host.c), syncsim under
// the deterministic scheduler of the testing module.
//
//go:embed sync.oak
var syncSource string

//go:embed syncnative.oak
var syncnativeSource string

//go:embed syncsim.oak
var syncsimSource string

//go:embed native/oak_sync_host.c
var syncHostShimSource string

// arena is a library package only (import("arena")): bump reservations of
// element ranges over an owner such as a Buffer[T]
// (docs/spec/60-effects-allocation.md section 6).
//
//go:embed arena.oak
var arenaSource string

// atomic is a library package only (import("atomic")): the qualified
// namespace of the atomic builtins (BuiltinNamespaces) and the fetch-max and
// fetch-min compositions over span-borrowed cells
// (docs/spec/89-atomic.md). It depends on nothing but the language.
//
//go:embed atomic.oak
var atomicSource string

// iosim and ionative are the two realizations of the IO port
// (docs/spec/120-io.md): completion rings over SimDisk for simulation,
// and over host bindings (stdlib/native/oak_io_host.c) for the operating
// system. A program imports the port as `io` and selects a realization
// with `replace io => iosim` or `replace io => ionative`.
//
//go:embed iosim.oak
var iosimSource string

//go:embed ionative.oak
var ionativeSource string

// objsim is the simulated realization of the object-store port
// (docs/spec/121-object-store.md): keyed objects with generation
// preconditions, tape-driven unavailability and lost acknowledgements.
//
//go:embed objsim.oak
var objsimSource string

// crdt is a library package only (import("crdt")): state-based replicated
// data types with delta mutators, a canonical binary encoding and causal
// delta anti-entropy over caller-owned storage, built on causal_frontier's
// version vectors and varint's LEB128 (stdlib/README.md).
//
//go:embed crdt.oak
var crdtBaseSource string

//go:embed crdt_dots.oak
var crdtDotsSource string

//go:embed crdt_seq.oak
var crdtSeqSource string

//go:embed crdt_codec.oak
var crdtCodecSource string

//go:embed crdt_sync.oak
var crdtSyncSource string

var crdtSource = crdtBaseSource + "\n" + crdtDotsSource + "\n" + crdtSeqSource + "\n" + crdtCodecSource + "\n" + crdtSyncSource

// probabilistic/filters is a library package only
// (import("probabilistic/filters")): Bloom, blocked Bloom, counting Bloom,
// cuckoo, quotient, xor and binary fuse filters over caller-owned storage
// (stdlib/README.md). It is the designed successor of the flat `filters`
// package and is composed from seven files, as `time` is.
//
//go:embed probabilistic/filters.oak
var probabilisticFiltersBaseSource string

//go:embed probabilistic/filters_cuckoo.oak
var probabilisticFiltersCuckooSource string

//go:embed probabilistic/filters_quotient.oak
var probabilisticFiltersQuotientSource string

//go:embed probabilistic/filters_xor.oak
var probabilisticFiltersXorSource string

//go:embed probabilistic/filters_fuse.oak
var probabilisticFiltersFuseSource string

//go:embed probabilistic/filters_concurrent.oak
var probabilisticFiltersConcurrentSource string

//go:embed probabilistic/filters_batch.oak
var probabilisticFiltersBatchSource string

var probabilisticFiltersSource = probabilisticFiltersBaseSource + "\n" + probabilisticFiltersCuckooSource + "\n" + probabilisticFiltersQuotientSource + "\n" + probabilisticFiltersXorSource + "\n" + probabilisticFiltersFuseSource + "\n" + probabilisticFiltersBatchSource + "\n" + probabilisticFiltersConcurrentSource

// NativeShim is the C source a library package's realization links: the
// native IO port (ionative) is completion rings over host bindings
// (stdlib/native/oak_io_host.c). `oak build` and `oak test` link the shim
// whenever the package is part of the program (compiler.LinkInput of kind
// "source"), so `replace io => ionative` needs no `link` line and no copy
// of the shim in the consumer's tree (docs/notes/oak-requests-2026-09-13.md
// finding 6).
type NativeShim struct {
	File   string
	Source string
}

//go:embed native/oak_io_host.c
var ioHostShimSource string

// NativeShims maps a library package to the shim its realization links.
var NativeShims = map[string]NativeShim{
	"ionative":   {File: "oak_io_host.c", Source: ioHostShimSource},
	"syncnative": {File: "oak_sync_host.c", Source: syncHostShimSource},
}

// Prelude is the bootstrap core (core.oak): Option/Optional, Result,
// Ordering, and Overflow. Every standard library package builds on it
// unqualified, and the loader splices it into any program that imports a
// library package. The legacy helpers of import(std) live in std.oak and
// are not part of this core.
var Prelude = coreSource

// FlatSource returns the legacy flat prelude of `import(std)`: the core plus
// every library package flattened — package clauses and imports dropped,
// qualified cross-references de-qualified — in dependency order. Library
// sources are written once as real packages (docs/spec/83-modules.md section
// 9); the flat spelling is derived lazily on first use so commands that never
// load `import(std)` pay no regex or allocation cost at process startup.
func FlatSource() string {
	flatSourceOnce.Do(func() {
		flatSourceParts = flatParts()
		texts := make([]string, len(flatSourceParts))
		for i, part := range flatSourceParts {
			texts[i] = part.flat
		}
		flatSourceValue = strings.Join(texts, "\n")
	})
	return flatSourceValue
}

// flatPartSpec is one library file's contribution to the flat prelude:
// the file's name under stdlib/, its source, and the derivation that
// produces its flat spelling. A nil derive means the file is spliced as
// written.
type flatPartSpec struct {
	file   string
	text   string
	derive func(string) string
}

var (
	flatSpecsOnce sync.Once
	flatSpecs     []flatPartSpec
)

// flatPartSpecs lists the library files the flat prelude is made of, in
// the order it holds them. The list is data only: deriving a part is left
// to the caller, so a command that needs one package's aliases does not
// flatten the whole library.
func flatPartSpecs() []flatPartSpec {
	flatSpecsOnce.Do(func() {
		legacy := func(file, text string) flatPartSpec {
			return flatPartSpec{file: file, text: text, derive: flattenLegacy}
		}
		flatSpecs = []flatPartSpec{
			{file: "std.oak", text: baseSource},
			{file: "bytes.oak", text: bytesSource, derive: flattenBytes},
			{file: "bitset.oak", text: bitsetSource, derive: flattenBitset},
			{file: "endian.oak", text: endianSource, derive: flattenEndian},
			// The utf8 leaf, as flattenUtf8 derives it: the Table 3-7 kernel,
			// then the scalar file under its flat names.
			{file: "utf8_table.oak", text: utf8TableSource, derive: flatten},
			{file: "utf8_scalar.oak", text: utf8ScalarSource, derive: func(text string) string {
				text = flatten(text)
				return utf8ScalarFlatName.ReplaceAllStringFunc(text, utf8FlatName)
			}},
			{file: "strconv.oak", text: strconvSource, derive: flattenStrconv},
			{file: "buffer.oak", text: bufferSource, derive: flattenBuffer},
			{file: "array_list.oak", text: arrayListSource, derive: flattenArrayList},
			legacy("causal_frontier.oak", causalFrontierSource),
			legacy("unicode.oak", unicodeSource),
			{file: "strings.oak", text: stringsSource, derive: func(text string) string {
				return flattenLegacy(flatStringOps(text))
			}},
			legacy("json.oak", jsonSource),
			legacy("filters.oak", filtersSource),
			legacy("hash_table.oak", hashTableSource),
			legacy("bitset_algebra.oak", bitsetAlgebraSource),
			legacy("encoding.oak", encodingSource),
			legacy("sort.oak", sortSource),
			legacy("varint.oak", varintSource),
			legacy("random.oak", randomSource),
			legacy("url.oak", urlSource),
			legacy("uuid.oak", uuidSource),
			legacy("path.oak", pathSource),
			legacy("grapheme.oak", graphemeSource),
			legacy("float.oak", floatSource),
			legacy("normalize.oak", normalizeSource),
		}
	})
	return flatSpecs
}

// flatParts derives the library files the flat prelude is made of, each
// with the text it contributes and the derivation that produced that text
// from the file. FlatSource joins the texts; a Splice (splice.go) reads
// the same list to say which file a line of the prelude came from.
func flatParts() []*splicePart {
	specs := flatPartSpecs()
	parts := make([]*splicePart, 0, len(specs))
	for _, spec := range specs {
		var part *splicePart
		if spec.derive == nil {
			part = writtenPart(spec.file, spec.text)
		} else {
			part = derivedPart(spec.file, spec.text, spec.derive)
		}
		part.pkg = flatPackageOf(spec.file)
		parts = append(parts, part)
	}
	return parts
}

// flatPackageOf names the standard library package a flat-prelude file
// belongs to. The two utf8 files are one package; std.oak is the legacy
// prelude itself and has no qualified package.
func flatPackageOf(file string) string {
	switch file {
	case "std.oak":
		return ""
	case "utf8_table.oak", "utf8_scalar.oak":
		return "utf8"
	default:
		return strings.TrimSuffix(file, ".oak")
	}
}

var (
	flatSourceOnce  sync.Once
	flatSourceValue string
	flatSourceParts []*splicePart

	flattenOnce        sync.Once
	clauseLine         *regexp.Regexp
	importLine         *regexp.Regexp
	qualification      *regexp.Regexp
	stringOpName       *regexp.Regexp
	stringOpRef        *regexp.Regexp
	bytesFlatName      *regexp.Regexp
	bitsetFlatName     *regexp.Regexp
	endianFlatName     *regexp.Regexp
	bufferFlatType     *regexp.Regexp
	bufferFlatFunc     *regexp.Regexp
	arrayListFlatType  *regexp.Regexp
	arrayListFlatFunc  *regexp.Regexp
	utf8Qualified      *regexp.Regexp
	utf8ScalarDecl     *regexp.Regexp
	utf8ScalarFlatName *regexp.Regexp
	strconvDeclaration *regexp.Regexp
	strconvQualified   *regexp.Regexp
	strconvFlatName    *regexp.Regexp
	legacyReplacer     *strings.Replacer
)

func initFlatteners() {
	flattenOnce.Do(func() {
		clauseLine = regexp.MustCompile(`(?m)^package [a-z0-9_]+\n`)
		importLine = regexp.MustCompile(`(?m)^import\("[a-z0-9_]+"\)\n`)
		// A package qualifier is only a qualifier when nothing precedes it: after
		// a `.` it is a field named like a package (the `Url` record's `path`), so
		// the leading context is kept and only the qualifier is dropped.
		qualification = regexp.MustCompile(`(^|[^.\w])(bytes|bitset|endian|strconv|buffer|array_list|unicode|strings|json|filters|hash_table|bitset_algebra|causal_frontier|encoding|sort|varint|random|url|uuid|path|grapheme|float|normalize)\.`)
		const stringOps = `(match_at|has_prefix|has_suffix|order|index_rune)\b`
		stringOpName = regexp.MustCompile(`(^|[^.\w])` + stringOps)
		stringOpRef = regexp.MustCompile(`(^|[^.\w])strings\.` + stringOps)
		bytesFlatName = regexp.MustCompile(`\b(RangeError|range_fits|copy_into|block_equal|prefix_len|order_word|equal|match_at|has_prefix|has_suffix|find|find_last|fill|copy_at|move_within|order|compare)\b`)
		bitsetFlatName = regexp.MustCompile(`\b(Error|storage_bytes|contains|set|count_ones)\b`)
		endianFlatName = regexp.MustCompile(`\b(Error|read_u16_le|write_u16_le|read_u16_be|write_u16_be|read_u32_le|write_u32_le|read_u32_be|write_u32_be|read_u64_le|write_u64_le|read_u64_be|write_u64_be)\b`)
		bufferFlatType = regexp.MustCompile(`\b(Cursor|Error|Builder)\b`)
		bufferFlatFunc = regexp.MustCompile(`\b(check|live_len|tail_space|append|peek|peek_into|consume|read_into|compact|reset|finish)\b`)
		arrayListFlatType = regexp.MustCompile(`\b(Cursor|Error)\b`)
		arrayListFlatFunc = regexp.MustCompile(`\b(check|push|get|set|pop|insert|remove|swap_remove|clear)\b`)
		// A qualified reference to the utf8 leaf from another package's text.
		utf8Qualified = regexp.MustCompile(`(^|[^.\w])utf8\.([A-Za-z_]\w*)`)
		// The types and functions utf8_scalar.oak declares at top level, read from
		// the text itself so a new declaration cannot be missed.
		utf8ScalarDecl = regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_]\w*): (?:type =|\()`)
		var utf8Names []string
		for _, match := range utf8ScalarDecl.FindAllStringSubmatch(utf8ScalarSource, -1) {
			utf8Names = append(utf8Names, regexp.QuoteMeta(match[1]))
		}
		utf8ScalarFlatName = regexp.MustCompile(`\b(` + strings.Join(utf8Names, "|") + `)\b`)
		// Every top-level declaration of strconv, public or private: a function,
		// a constant, a table, or a type, optionally generic.
		strconvDeclaration = regexp.MustCompile(`(?m)^(?:pub )?([A-Za-z_][A-Za-z0-9_]*)(?:\[[A-Za-z, ]*\])?: `)
		strconvQualified = regexp.MustCompile(`\bstrconv\.([A-Za-z_][A-Za-z0-9_]*)`)
		strconvFlatName = strconvFlatNames(strconvSource)
		legacyReplacer = strings.NewReplacer(
			"bytes.RangeError", "ByteRangeError",
			"bytes.range_fits", "bytes_range_fits",
			"bytes.copy_into", "bytes_copy_into",
			"bytes.match_at", "bytes_match_at",
			"bytes.has_prefix", "bytes_has_prefix",
			"bytes.has_suffix", "bytes_has_suffix",
			"bytes.equal", "bytes_equal",
			"bytes.find_last", "bytes_find_last",
			"bytes.find", "bytes_find",
			"bytes.fill", "bytes_fill",
			"bytes.copy_at", "bytes_copy_at",
			"bytes.move_within", "bytes_move_within",
			"bytes.order", "bytes_order",
			"bytes.compare", "bytes_compare",
			"bitset.Error", "BitSetError",
			"bitset.storage_bytes", "bitset_storage_bytes",
			"bitset.contains", "bitset_contains",
			"bitset.set", "bitset_set",
			"bitset.count_ones", "bitset_count",
			"endian.Error", "EndianError",
			"endian.read_u16_le", "bytes_read_u16_le",
			"endian.write_u16_le", "bytes_write_u16_le",
			"endian.read_u16_be", "bytes_read_u16_be",
			"endian.write_u16_be", "bytes_write_u16_be",
			"endian.read_u32_le", "bytes_read_u32_le",
			"endian.write_u32_le", "bytes_write_u32_le",
			"endian.read_u32_be", "bytes_read_u32_be",
			"endian.write_u32_be", "bytes_write_u32_be",
			"endian.read_u64_le", "bytes_read_u64_le",
			"endian.write_u64_le", "bytes_write_u64_le",
			"endian.read_u64_be", "bytes_read_u64_be",
			"endian.write_u64_be", "bytes_write_u64_be",
			"buffer.Cursor", "ByteBufferCursor",
			"buffer.Error", "BufferError",
			"buffer.live_len", "buffer_len",
			"buffer.tail_space", "buffer_tail_space",
			"buffer.append", "buffer_append",
			"buffer.peek_into", "buffer_peek_into",
			"buffer.peek", "buffer_peek",
			"buffer.consume", "buffer_consume",
			"buffer.read_into", "buffer_read_into",
			"buffer.compact", "buffer_compact",
			"buffer.reset", "buffer_reset",
			"buffer.Builder", "ByteBuilder",
			"buffer.builder", "byte_builder",
			"buffer.finish", "finish_bytes",
		)
	})
}

// utf8FlatName is the flat spelling of one utf8 member. The natural
// `utf8_<name>` spellings (utf8_count, utf8_first_error, ...) have belonged
// to the strings package's operations since before the leaf existed and keep
// that meaning, so the leaf's own declarations take `utf8_pkg_<name>` in a
// flat view, and its error type `Utf8Error`.
func utf8FlatName(member string) string {
	if member == "Error" {
		return "Utf8Error"
	}
	return "utf8_pkg_" + member
}

// flatten derives the prelude spelling of a library package: no clause, no
// imports, unqualified references. Library identifiers are unique across
// files (they were one namespace), so de-qualification is unambiguous.
func flatten(text string) string {
	initFlatteners()
	text = clauseLine.ReplaceAllString(text, "")
	text = importLine.ReplaceAllString(text, "")
	text = utf8Qualified.ReplaceAllStringFunc(text, func(reference string) string {
		parts := utf8Qualified.FindStringSubmatch(reference)
		return parts[1] + utf8FlatName(parts[2])
	})
	text = stringOpRef.ReplaceAllString(text, "${1}strings_${2}")
	return qualification.ReplaceAllString(text, "$1")
}

// Keep the string operations distinct from their byte-view counterparts when
// composing the single namespaces used by extraction and import(std).
func flatStringOps(text string) string {
	initFlatteners()
	return stringOpName.ReplaceAllString(text, "${1}strings_${2}")
}

// flattenUtf8 derives the flat spelling of the utf8 leaf: the Table 3-7
// kernel as written (its UTF8_ and utf8_sequence_width names are the ones
// strings.oak reads), then the scalar file with every top-level type and
// function it declares, and every use of one inside it, under its
// utf8FlatName. The vector validator is not part of any flat view.
func flattenUtf8() string {
	return flatten(utf8TableSource) + "\n" + utf8ScalarFlatName.ReplaceAllStringFunc(flatten(utf8ScalarSource), utf8FlatName)
}

// flattenLegacy preserves collision-resistant foundation names when deriving
// import(std). Generic flattening keeps the short names for extraction and
// other internal package composition.
func flattenLegacy(text string) string {
	initFlatteners()
	// Qualified foundation packages deliberately use short Go-shaped names.
	// Preserve the older collision-resistant spellings only in import(std).
	text = strconvQualified.ReplaceAllStringFunc(text, func(name string) string {
		return strconvFlat(strings.TrimPrefix(name, "strconv."))
	})
	text = legacyReplacer.Replace(text)
	return flatten(text)
}

// flattenBytes derives the collision-resistant legacy declarations without
// adding the package's short Go-shaped names to import(std).
func flattenBytes(text string) string {
	text = flatten(text)
	return bytesFlatName.ReplaceAllStringFunc(text, func(name string) string {
		if name == "RangeError" {
			return "ByteRangeError"
		}
		return "bytes_" + name
	})
}

// flattenBitset derives the legacy type and function declarations without
// reserving Error, storage_bytes, contains, set, or count_ones in import(std).
func flattenBitset(text string) string {
	text = flatten(text)
	return bitsetFlatName.ReplaceAllStringFunc(text, func(name string) string {
		if name == "Error" {
			return "BitSetError"
		}
		if name == "count_ones" {
			return "bitset_count"
		}
		return "bitset_" + name
	})
}

// flattenEndian derives the older bytes_read/write spellings while the real
// package exposes the shorter read/write names behind its qualifier.
func flattenEndian(text string) string {
	text = flattenLegacy(text)
	return endianFlatName.ReplaceAllStringFunc(text, func(name string) string {
		if name == "Error" {
			return "EndianError"
		}
		return "bytes_" + name
	})
}

// strconvFlat is the import(std) spelling of one strconv declaration. The
// package's names are short because its qualifier carries the context; the
// flat prelude is one namespace, so each takes the package name as a prefix
// in the casing of its kind: strconv_format_u64, StrconvParseError,
// STRCONV_MAX_DECIMAL_U64.
func strconvFlat(name string) string {
	switch {
	case name == strings.ToUpper(name):
		return "STRCONV_" + name
	case name[0] >= 'A' && name[0] <= 'Z':
		return "Strconv" + name
	default:
		return "strconv_" + name
	}
}

// strconvFlatNames matches every name strconv declares, so the derived flat
// spelling covers the package's private helpers and tables as well and the
// list cannot drift from the source.
func strconvFlatNames(text string) *regexp.Regexp {
	var names []string
	for _, match := range strconvDeclaration.FindAllStringSubmatch(text, -1) {
		names = append(names, regexp.QuoteMeta(match[1]))
	}
	return regexp.MustCompile(`(^|[^.\w])(` + strings.Join(names, "|") + `)\b`)
}

// flattenStrconv derives the prefixed flat declarations without reserving
// format_u64, parse_u64, Scan, or any other short package name in
// import(std).
func flattenStrconv(text string) string {
	text = flatten(text)
	return strconvFlatName.ReplaceAllStringFunc(text, func(match string) string {
		lead := strconvFlatName.FindStringSubmatch(match)[1]
		return lead + strconvFlat(strings.TrimPrefix(match, lead))
	})
}

// flattenBuffer keeps the established byte-buffer and builder names in the
// compatibility prelude without reserving the package's short API names.
func flattenBuffer(text string) string {
	text = flatten(text)
	text = bufferFlatType.ReplaceAllStringFunc(text, func(name string) string {
		switch name {
		case "Cursor":
			return "ByteBufferCursor"
		case "Error":
			return "BufferError"
		default:
			return "ByteBuilder"
		}
	})
	text = bufferFlatFunc.ReplaceAllStringFunc(text, func(name string) string {
		switch name {
		case "live_len":
			return "buffer_len"
		case "finish":
			return "finish_bytes"
		default:
			return "buffer_" + name
		}
	})
	return strings.Replace(text, "pub builder:", "pub byte_builder:", 1)
}

// flattenArrayList preserves the original flat collection API. The qualified
// package has the narrow errors its operations can return; import(std) already
// declares the broader CollectionError shared with intrusive collections.
func flattenArrayList(text string) string {
	text = strings.Replace(text, "pub Error: type = Full | Empty | OutOfBounds\n\n", "", 1)
	text = flatten(text)
	text = arrayListFlatType.ReplaceAllStringFunc(text, func(name string) string {
		if name == "Cursor" {
			return "ArrayListCursor"
		}
		return "CollectionError"
	})
	return arrayListFlatFunc.ReplaceAllString(text, "array_list_$1")
}

//go:embed testing.oak
var testingSource string

// Simulated block storage with tape-driven faults (110-testing.md,
// "Simulated storage"): pure Oak over caller-owned storage, part of the
// testing module so simulation packages get it without a native adapter.
//
//go:embed sim_storage.oak
var simStorageSource string

// Process crash/restart as scheduled events and fair scheduling adapters
// (110-testing.md, "Crashes and scheduling").
//
//go:embed sim_sched.oak
var simSchedSource string

// The testing/* hierarchy (docs/spec/110-testing.md, "The testing
// packages"): library packages over the choice tape, imported by quoted
// path beside the bootstrap import(testing).
//
//go:embed testing/property.oak
var testingPropertySource string

//go:embed testing/iotest.oak
var testingIOTestSource string

//go:embed testing/differential.oak
var testingDifferentialSource string

// testing/simulation is one package in three files: the simulated network,
// schedule exploration, and histories with the linearizability checker.
//
//go:embed testing/simulation.oak
var testingSimulationNetSource string

//go:embed testing/simulation_sched.oak
var testingSimulationSchedSource string

//go:embed testing/simulation_history.oak
var testingSimulationHistorySource string

//go:embed testing/emulation.oak
var testingEmulationToolkitSource string

//go:embed testing/emulation_queue.oak
var testingEmulationQueueSource string

// testing/emulation is the emulator toolkit and the message queue built
// with it.
var testingEmulationSource = testingEmulationToolkitSource + "\n" + testingEmulationQueueSource

//go:embed testing/hypothesis.oak
var testingHypothesisSource string

//go:embed testing/fuzz.oak
var testingFuzzSource string

// testing/stress is the Oak side of a real-thread stress harness: a start
// barrier, per-thread history logs on their own cache lines, and jitter.
// It uses atomics, so simulation packages cannot import it.
//
//go:embed testing/stress.oak
var testingStressSource string

var testingSimulationSource = testingSimulationNetSource + "\n" + testingSimulationSchedSource + "\n" + testingSimulationHistorySource

// testing/laws is a library package only (import("testing/laws")):
// ready-made test properties — algebraic and lattice laws, case analysis,
// recognizers against a reference, and the laws of state-changing
// operations (docs/spec/111-test-properties.md).
//
//go:embed testing/laws.oak
var testingLawsSource string

// testing/consistency is a library package only
// (import("testing/consistency")): consistency-model and isolation
// checkers over the histories of testing/simulation
// (docs/spec/111-test-properties.md sections 5 to 8).
//
//go:embed testing/consistency.oak
var testingConsistencySource string

// TestingSource is the opt-in import(testing) module. Its reporting boundary
// is supplied by oak test; generated target helpers use caller-owned storage.
var TestingSource = testingSource + "\n" + simStorageSource + "\n" + simSchedSource

// Packages are the standard library files importable as qualified packages
// (docs/spec/83-modules.md section 9): `import("strings")` exposes the
// exported declarations of strings.oak as `strings.member` and binds nothing
// else in the importer. The packages build on the core prelude (Prelude),
// which the loader splices in alongside them.
var Packages = map[string]string{
	"glob":                 globSource,
	"regex":                regexSource,
	"net":                  netSource,
	"net/mail":             netMailSource,
	"net/http":             httpSource,
	"net/grpc":             grpcSource,
	"net/tcp":              tcpSource,
	"net/udp":              udpSource,
	"net/quic":             quicSource,
	"net/tls":              tlsSource,
	"net/stream":           netStreamSource,
	"net/status":           netStatusSource,
	"net/internal/nettest": netTestSource,
	"net/http/httptest":    httpTestSource,
	"net/grpc/grpctest":    grpcTestSource,

	"bufio":           bufioSource,
	"bytes":           bytesSource,
	"cmp":             cmpSource,
	"slices":          slicesSource,
	"bitset":          bitsetSource,
	"endian":          endianSource,
	"bits":            bitsSource,
	"strconv":         strconvSource,
	"buffer":          bufferSource,
	"array_list":      arrayListSource,
	"iosim":           iosimSource,
	"ionative":        ionativeSource,
	"objsim":          objsimSource,
	"strings":         stringsPackageSource,
	"unicode":         unicodeSource,
	"json":            jsonSource,
	"utf8":            utf8Source,
	"literals":        literalsSource,
	"wide":            wideSource,
	"filters":         filtersSource,
	"hash_table":      hashTableSource,
	"bitset_algebra":  bitsetAlgebraSource,
	"sort":            sortSource,
	"varint":          varintSource,
	"protobuf":        protobufSource,
	"random":          randomSource,
	"uuid":            uuidSource,
	"uuidsecure":      uuidsecureSource,
	"uuidsimd":        uuidsimdSource,
	"uuidshared":      uuidsharedSource,
	"path":            pathSource,
	"reduce":          reduceSource,
	"tensor":          tensorSource,
	"shape":           shapeSource,
	"strided":         stridedSource,
	"canon":           canonSource,
	"kernels":         kernelsSource,
	"grapheme":        graphemeSource,
	"normalize":       normalizeSource,
	"float":           floatSource,
	"causal_frontier": causalFrontierSource,
	"encoding":        encodingSource,
	"url":             urlSource,
	"math":            mathSource,
	"hash":            hashSource,
	"crypto/subtle":   cryptoSubtleSource,
	"crypto/hmac":     cryptoHMACSource,
	"crypto/hkdf":     cryptoHKDFSource,
	"crypto/x25519":   cryptoX25519Source,
	"mx":              mxSource,
	"time":            timeSource,
	"timesim":         timesimSource,
	"timenative":      timenativeSource,
	"timehost":        timehostSource,
	"arena":           arenaSource,
	"host":            hostSource,
	"process":         processSource,
	"processnative":   processnativeSource,
	"processsim":      processsimSource,
	"stream":          streamSource,
	"streamnative":    streamnativeSource,
	"streamsim":       streamsimSource,
	"crypto/drbg":     cryptoDRBGSource,
	"entropynative":   entropynativeSource,
	"entropysim":      entropysimSource,
	"pagesnative":     pagesnativeSource,
	"slab":            slabSource,
	"rings":           ringsSource,
	"atomic":          atomicSource,
	"sync":            syncSource,
	"syncnative":      syncnativeSource,
	"syncsim":         syncsimSource,

	"intrusive": intrusiveSource,
	"objc":      objcSource,

	// Ready-made test properties (docs/spec/111-test-properties.md).
	"testing/laws":        testingLawsSource,
	"testing/consistency": testingConsistencySource,
	"crdt":                crdtSource,

	"probabilistic/filters": probabilisticFiltersSource,

	"testing/property":     testingPropertySource,
	"testing/iotest":       testingIOTestSource,
	"testing/differential": testingDifferentialSource,
	"testing/simulation":   testingSimulationSource,
	"testing/emulation":    testingEmulationSource,
	"testing/hypothesis":   testingHypothesisSource,
	"testing/fuzz":         testingFuzzSource,
	"testing/stress":       testingStressSource,
}

// BuiltinNamespaces maps a standard library package to the prefix of the
// language builtins its qualified spelling names: with `import("atomic")`,
// `atomic.load_acquire(cell)` is the builtin `atomic_load_acquire(cell)`
// (docs/spec/89-atomic.md section 3). The module loader substitutes the
// builtin's identifier for the qualified reference, only for a name the
// builtin catalogue (semir.LookupAtomicBuiltin) recognizes and the package
// does not itself declare; nothing is wrapped and nothing is emitted.
var BuiltinNamespaces = map[string]string{
	"atomic": "atomic_",
}

// CompatibilityName relates a generated or legacy flat spelling to the real
// exported member of one qualified package. The module loader installs an
// alias only when that package is actually loaded; this table never widens a
// package's exports or emits a second implementation.
type CompatibilityName struct {
	Name   string
	Member string
}

// CompatibilityNames are the flat spellings compiler-generated library sugar
// uses for members of packages whose own names are short: derived codecs
// call bytes.range_fits as bytes_range_fits, and the fluent builder forms
// `b.append_bytes(...)` and `b.append_byte(...)` name buffer's members. Only
// compiler-generated syntax resolves through this table (compiler/stdlib.go);
// a program never reaches a package member by a flat spelling.
var CompatibilityNames = map[string][]CompatibilityName{
	"bytes": {{Name: "bytes_range_fits", Member: "range_fits"}},
	"buffer": {
		{Name: "append_bytes", Member: "append_bytes"},
		{Name: "append_byte", Member: "append_byte"},
	},
}

// SugarPackages are the library packages whose exported members
// compiler-generated sugar names by their own spelling: derived JSON codecs
// (json), and typed text literals, derived formatting and the fluent text
// builder (strings). Their member names carry the package's prefix
// (`json_token`, `text_builder`), so the flat spelling the generators emit
// is the member name. Members of every other package are reached only
// through CompatibilityNames.
var SugarPackages = []string{"json", "strings"}

// Flatten derives the prelude spelling of one library package's text: no
// package clause, no imports, qualified cross-references de-qualified. A
// program assembled from several packages takes each package's text from
// FlatText instead, which knows the two packages Flatten alone is wrong for.
func Flatten(text string) string { return flatten(text) }

// FlatText is the text of one library package in a single-namespace program:
// Flatten of the package, except for the two packages that share the Table
// 3-7 kernel. utf8 contributes the kernel and its scalar file under the
// `utf8_pkg_` spellings of the flat prelude (its short member names — count,
// valid, step — would collide with ordinary locals once unqualified, and
// its vector validator stays qualified); strings contributes strings.oak
// alone and takes the kernel from utf8, which it imports. The Lean
// extraction of the standard library assembles its programs from these
// texts (compiler/lean_stdlib_extract_test.go).
func FlatText(path string) (string, bool) {
	switch path {
	case "utf8":
		return flattenUtf8(), true
	case "strings":
		return flatten(flatStringOps(stringsSource)), true
	}
	text, ok := Packages[path]
	if !ok {
		return "", false
	}
	return flatten(text), true
}
