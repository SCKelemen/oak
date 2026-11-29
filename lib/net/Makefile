.DEFAULT_GOAL := oakcurl
OAK ?= $(abspath ../../build/oak)
SDK := $(dir $(abspath $(OAK)))oak-libs/$(shell go env GOOS)/$(shell go env GOARCH)

.PHONY: native cli oakcurl generate test fuzz-http bench-http fuzz-net bench-net bench-udp

FUZZTIME ?= 3s

fuzz-net: native cli
	cd native && go test -run '^$$' -fuzz '^FuzzNetAddress$$' -fuzztime=$(FUZZTIME) -parallel=3
	cd native && go test -run '^$$' -fuzz '^FuzzUDPConnectedDelivery$$' -fuzztime=$(FUZZTIME) -parallel=3
	cd native && go test -run '^$$' -fuzz '^FuzzUDPBatchSlots$$' -fuzztime=$(FUZZTIME) -parallel=3
	"$(OAK)" test --fuzz '^FuzzEndpointJoin$$' --seed 42 --runs 1000 ../../examples/networking
	"$(OAK)" test --fuzz '^Fuzz(CidrPrefix|IPBytes|AddrPort)$$' --seed 42 --runs 1000 ../../examples/networking

bench-udp: native cli
	python3 ../../benchmarks/net/run.py "$(OAK)" --udp-only
	cd native && go test -run '^$$' -bench '^BenchmarkUDP(TypedLoopback|ConnectedEcho|BatchEcho16)$$' -benchmem

bench-net: native cli
	python3 ../../benchmarks/net/run.py "$(OAK)"
	cd native && go test -run '^$$' -bench '^Benchmark(NetAddress|Mail|UDPTypedLoopback)$$' -benchmem -count=5

fuzz-http:
	cd native && for target in FuzzHTTPGetPost FuzzHTTPPostLifetime FuzzHTTPUploadChunks FuzzHTTPResponseHead; do \
		go test -run '^$$' -fuzz "^$$target$$" -fuzztime=$(FUZZTIME) -parallel=3 || exit 1; \
	done

bench-http:
	cd native && go test -run '^$$' -bench '^BenchmarkHTTP(Fetch(Into)?|RecordedHEAD|ResponseHead)$$' -benchmem -count=5

native:
	mkdir -p "$(SDK)"
	cd native && go build -tags netgo -trimpath -buildmode=c-archive -o "$(SDK)/liboaknet.a" .

cli:
	mkdir -p "$(dir $(abspath $(OAK)))"
	go build -C ../.. -o "$(OAK)" .

oakcurl: native cli
	"$(OAK)" build -o "$(dir $(abspath $(OAK)))oakcurl" ../../cmd/oakcurl

generate:
	cd native && go run ./cmd/oak-rpc-gen -I ../../../examples/networking -out ../../../examples/networking echo.proto health.proto

.PHONY: test-text
test-text: native cli
	go test -C ../.. ./compiler -run '^TestE2E(OakLibrariesTextContracts|Stdlib(Path|Url).*)$$' -count=1
	cd native && go test -race -run '^(TestRegexCloseDuringLookup|TestMail.*|TestNetLookup.*)$$' -count=1
	cd native && go test -run '^$$' -fuzz '^FuzzMailParsing$$' -fuzztime=$(FUZZTIME) -fuzzminimizetime=2s -parallel=3
	"$(OAK)" test --run '^Property(Path|Url|DotSegments)' --seed 42 --runs 100 ../../examples/testing
	"$(OAK)" test --seed 42 --runs 100 ../../examples/text ../../examples/text/regex ../../examples/text/mail
	"$(OAK)" test --fuzz '^FuzzTextPatterns$$' --seed 42 --runs 1000 ../../examples/networking
	"$(OAK)" test --fuzz '^FuzzUrlIPv4Octet$$' --seed 42 --runs 1000 --cover 270:1,271:1 ../../examples/text

test: oakcurl fuzz-http fuzz-net test-text
	cd native && OAK="$(OAK)" go test -race -count=1 ./...
	cd native && go test -run '^$$' -fuzz '^FuzzUnaryRead$$' -fuzztime=3s -parallel=2
	"$(OAK)" test --seed 42 --runs 500 ../../examples/protobuf
	"$(OAK)" test --fuzz '^Fuzz(WireFields|SignedFields|FixedFieldBits|PresenceText|RepeatedWindows)$$' --seed 42 --runs 1000 ../../examples/protobuf
	"$(OAK)" test --sim '^Sim(SignedFieldMerge|FixedFieldChunks|PresenceChunks|OpenEnumUpdates|RepeatedChunks)$$' --seed 42 --runs 500 ../../examples/protobuf
	"$(OAK)" test --seed 42 --runs 100 ../../examples/networking
	"$(OAK)" test --fuzz '^FuzzHealthEnumRoundTrip$$' --seed 42 --runs 1000 ../../examples/networking
	"$(OAK)" test --seed 42 --runs 100 ../../cmd/oakcurl
	python3 tools/mutations.py "$(OAK)"
	cd native && OAK="$(OAK)" OAKCURL="$(dir $(abspath $(OAK)))oakcurl" go test -tags=integration -count=1 -v

.PHONY: formal
formal:
	go test -C ../.. ./compiler -run '^(TestLeanNetTextExtract|TestLeanStdlibExtract)$$/^(net|regex|path|url|protobuf)$$' -count=1
	cd ../../spec/lean && lake build Oak.Stdlib.NetTextLaws Oak.Stdlib.ProtobufLaws
	python3 tools/check_models.py
