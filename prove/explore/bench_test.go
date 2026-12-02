package explore

import (
	"context"
	"fmt"
	"testing"

	"github.com/SCKelemen/oak/compiler"
)

func benchmarkCompiledProtocol(b *testing.B, name, src string, opts Options, wantStates uint64) {
	model, err := compiler.New().WithSource(name+".oak", src).Check().Get()
	if err != nil {
		b.Fatal(err)
	}
	ce, err := Compile(model, opts)
	if err != nil {
		b.Fatal(err)
	}
	defer ce.Close()

	// Warm up one execution outside the benchmark timer so host OS first-exec
	// binary signature scanning (e.g. macOS syspolicyd) does not pollute timing.
	warm, err := ce.Run(context.Background())
	if err != nil {
		b.Fatal(err)
	}
	if wantStates > 0 && warm.States != wantStates {
		b.Fatalf("%s states = %d, want %d", name, warm.States, wantStates)
	}
	if warm.Truncated {
		b.Fatalf("%s unexpectedly truncated at %d states", name, warm.States)
	}

	var totalStates uint64
	var totalTrans uint64
	var totalBFSNanos int64
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		res, err := ce.Run(context.Background())
		if err != nil {
			b.Fatal(err)
		}
		if wantStates > 0 && res.States != wantStates {
			b.Fatalf("%s states = %d, want %d", name, res.States, wantStates)
		}
		totalStates += res.States
		totalTrans += res.Transitions
		totalBFSNanos += res.BFSDuration.Nanoseconds()
	}
	b.StopTimer()

	wallSec := b.Elapsed().Seconds()
	if wallSec > 0 {
		b.ReportMetric(float64(totalStates)/wallSec, "states/sec")
	}
	if totalBFSNanos > 0 {
		bfsSec := float64(totalBFSNanos) / 1e9
		b.ReportMetric(float64(totalStates)/bfsSec, "bfs-states/sec")
	}
	b.ReportMetric(float64(totalStates)/float64(b.N), "states")
	b.ReportMetric(float64(totalTrans)/float64(b.N), "transitions")
}

func BenchmarkExploreTwoPhaseCommit3(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc3", twoPhaseCommitSource(3, false), Options{MaxStates: 10_000}, 288)
}

func BenchmarkExploreTwoPhaseCommit4(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc4", twoPhaseCommitSource(4, false), Options{MaxStates: 10_000}, 1_568)
}

func BenchmarkExploreTwoPhaseCommit5(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc5", twoPhaseCommitSource(5, false), Options{MaxStates: 50_000}, 8_832)
}

func BenchmarkExploreTwoPhaseCommit6(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc6", twoPhaseCommitSource(6, false), Options{MaxStates: 100_000}, 50_816)
}

func BenchmarkExploreTwoPhaseCommit7(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc7", twoPhaseCommitSource(7, false), Options{
		MaxStates:  400_000,
		Invariants: []string{"consistency"},
	}, 296_448)
}

func BenchmarkExploreTwoPhaseCommit7PureStateSpace(b *testing.B) {
	benchmarkCompiledProtocol(b, "tpc7_pure", twoPhaseCommitSource(7, false), Options{
		MaxStates:  400_000,
		Invariants: []string{},
	}, 296_448)
}

func BenchmarkExploreSingleDecreePaxos(b *testing.B) {
	benchmarkCompiledProtocol(b, "paxos", singleDecreePaxosSource(false), Options{MaxStates: 200_000}, 3_921)
}

func BenchmarkExploreRaftLeaderElection(b *testing.B) {
	benchmarkCompiledProtocol(b, "raft", raftElectionSource(false), Options{MaxStates: 200_000}, 438)
}

var _ = fmt.Sprintf
