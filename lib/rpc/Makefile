OAK := $(CURDIR)/native/.build/oak

.PHONY: native cli generate test

native:
	cd native && go build -tags netgo -trimpath -buildmode=c-archive -o liboakrpc.a .

cli:
	mkdir -p native/.build
	go build -C ../.. -o "$(OAK)" .

generate:
	cd native && go run ./cmd/oak-rpc-gen -I ../examples -out ../examples echo.proto

test: native cli
	cd native && OAK="$(OAK)" go test -race -count=1 ./...
	cd native && go test -run '^$$' -fuzz '^FuzzUnaryRead$$' -fuzztime=3s -parallel=2
	"$(OAK)" test --seed 42 --runs 500 ../../examples/protobuf
	"$(OAK)" test --fuzz '^FuzzWireFields$$' --seed 42 --runs 1000 ../../examples/protobuf
	"$(OAK)" test --seed 42 --runs 100 ../../examples/networking
	python3 tools/mutations.py "$(OAK)"
	cd native && OAK="$(OAK)" go test -tags=integration -count=1 -run '^TestOakNetworking$$' -v
