package explore

import "fmt"

// StaterightPolicy identifies one of the five bounded remap/reclamation
// protocol policies from `spec/stateright/src/lib.rs` and
// `spec/stateright/results/2026-09-28.md`.
type StaterightPolicy string

const (
	PolicySafe                StaterightPolicy = "Safe"
	PolicySkipPublicationWait StaterightPolicy = "SkipPublicationWait"
	PolicySkipInflightDrain   StaterightPolicy = "SkipInflightDrain"
	PolicySkipInvalidation    StaterightPolicy = "SkipInvalidation"
	PolicySkipCompletionWait  StaterightPolicy = "SkipCompletionWait"
)

// StaterightPolicySpec records one policy's exact reference counts and verdicts
// from `spec/stateright/results/2026-09-28.md`.
//
// Oak protocols declare a single initial state (`Boot`) that fans out via
// `boot_cache(mask: InitMask)` (4 concrete transitions for masks 0..3) directly
// into Stateright's four initial cache-occupancy states. Therefore:
//   - ExploreStates      == StaterightStates + StaterightBootStates (+1)
//   - ExploreTransitions == StaterightTransitions + StaterightBootTransitions (+4)
//   - ExploreMaxDepth    == StaterightMaxActionDistance + 1 (19)
type StaterightPolicySpec struct {
	Policy                      StaterightPolicy
	StaterightStates            uint64
	StaterightTransitions       uint64
	StaterightMaxActionDistance uint32
	// Expected safety verdicts in order:
	//   [0] acknowledged_before_reclaim
	//   [1] no_old_reference_after_reclaim
	//   [2] no_access_to_reclaimed_page
	SafetyVerdicts [3]Verdict
}

const (
	// StaterightBootStates is the single synthetic `Boot` state used to reach
	// all four Stateright initial cache occupancies in one step.
	StaterightBootStates uint64 = 1
	// StaterightBootTransitions is the four `boot_cache(0..3)` transitions
	// from `Boot` into the four initial `Mapped` states.
	StaterightBootTransitions uint64 = 4
)

// StaterightSafetyNames lists the three safety invariants of the remap model
// in exact parity with `spec/stateright/src/lib.rs`.
var StaterightSafetyNames = [3]string{
	"acknowledged_before_reclaim",
	"no_old_reference_after_reclaim",
	"no_access_to_reclaimed_page",
}

// StaterightReachabilitySpecs lists the three nonvacuity reachability checks
// of the remap model in exact parity with `spec/stateright/src/lib.rs`.
var StaterightReachabilitySpecs = []ReachabilitySpec{
	{Name: "old_page_accessible", PredicateName: "old_page_accessible"},
	{Name: "old_access_can_be_inflight", PredicateName: "old_access_can_be_inflight"},
	{Name: "remap_finishes_and_new_page_accessible", PredicateName: "remap_finishes_and_new_page_accessible"},
}

// AllStaterightPolicies lists all five policies with their exact recorded
// counts and verdicts from `spec/stateright/results/2026-09-28.md`.
var AllStaterightPolicies = []StaterightPolicySpec{
	{
		Policy:                      PolicySafe,
		StaterightStates:            182,
		StaterightTransitions:       392,
		StaterightMaxActionDistance: 18,
		SafetyVerdicts:              [3]Verdict{VerdictDecided, VerdictDecided, VerdictDecided},
	},
	{
		Policy:                      PolicySkipPublicationWait,
		StaterightStates:            1_053,
		StaterightTransitions:       3_319,
		StaterightMaxActionDistance: 18,
		SafetyVerdicts:              [3]Verdict{VerdictDecided, VerdictRefuted, VerdictRefuted},
	},
	{
		Policy:                      PolicySkipInflightDrain,
		StaterightStates:            416,
		StaterightTransitions:       962,
		StaterightMaxActionDistance: 18,
		SafetyVerdicts:              [3]Verdict{VerdictDecided, VerdictRefuted, VerdictRefuted},
	},
	{
		Policy:                      PolicySkipInvalidation,
		StaterightStates:            942,
		StaterightTransitions:       2_818,
		StaterightMaxActionDistance: 18,
		SafetyVerdicts:              [3]Verdict{VerdictDecided, VerdictRefuted, VerdictRefuted},
	},
	{
		Policy:                      PolicySkipCompletionWait,
		StaterightStates:            1_654,
		StaterightTransitions:       5_450,
		StaterightMaxActionDistance: 18,
		SafetyVerdicts:              [3]Verdict{VerdictRefuted, VerdictRefuted, VerdictRefuted},
	},
}

// StaterightRemapSource returns the native Oak `protocol` declaration porting
// `spec/stateright/src/lib.rs` for the given policy.
//
// State mapping:
//   - Control states: `Boot` (single synthetic boot state fanning out via
//     `boot_cache(mask: InitMask)` to all 4 initial cache occupancies) and `Run`.
//   - `data.phase`: 0=Mapped, 1=Broken, 2=Issued, 3=Completed, 4=Made, 5=Reclaimed.
//   - `data.obs[0..2]`: per-observer visible descriptor, cached page, inflight
//     page, invalidated bit, and acknowledged bit.
//   - `data.old_access`, `data.new_access`, `data.stale_access`: history bits.
//   - `access_cached` includes the exact non-stuttering condition corresponding
//     to `(next != *state).then_some(next)` in `spec/stateright/src/lib.rs`,
//     preserving exact legal-transition count parity with Stateright.
func StaterightRemapSource(policy StaterightPolicy) string {
	issueGuard := "data.phase == u8(1) && data.obs[u32(0)].visible != Descriptor.DescOld && data.obs[u32(1)].visible != Descriptor.DescOld"
	if policy == PolicySkipPublicationWait {
		issueGuard = "data.phase == u8(1)"
	}

	serviceGuard := "data.phase >= u8(2) && !data.obs[u32(i)].invalidated && data.obs[u32(i)].inflight == OptPage.NoPage"
	if policy == PolicySkipInflightDrain {
		serviceGuard = "data.phase >= u8(2) && !data.obs[u32(i)].invalidated"
	}

	ackGuard := "data.phase >= u8(2) && !data.obs[u32(i)].acknowledged && data.obs[u32(i)].invalidated"
	if policy == PolicySkipInvalidation {
		ackGuard = "data.phase >= u8(2) && !data.obs[u32(i)].acknowledged"
	}

	completeGuard := "data.phase == u8(2) && data.obs[u32(0)].acknowledged && data.obs[u32(1)].acknowledged"
	if policy == PolicySkipCompletionWait {
		completeGuard = "data.phase == u8(2)"
	}

	return fmt.Sprintf(`// Native Oak port of spec/stateright/src/lib.rs (Policy::%s)
ObsId: type = u8 where value < u8(2)
InitMask: type = u8 where value < u8(4)

Descriptor: type = DescOld | DescInvalid | DescNew
OptPage: type = NoPage | PageOld | PageNew

Observer: type = struct {
  visible: Descriptor,
  cached: OptPage,
  inflight: OptPage,
  invalidated: Bool,
  acknowledged: Bool
}

Remap: protocol = {
  data {
    phase: u8,
    obs: [2]Observer,
    old_access: Bool,
    new_access: Bool,
    stale_access: Bool
  }
  init {
    phase: u8(0),
    obs: [2]Observer{
      Observer { visible: Descriptor.DescOld, cached: OptPage.NoPage, inflight: OptPage.NoPage, invalidated: false, acknowledged: false },
      Observer { visible: Descriptor.DescOld, cached: OptPage.NoPage, inflight: OptPage.NoPage, invalidated: false, acknowledged: false }
    },
    old_access: false,
    new_access: false,
    stale_access: false
  }
  initial Boot

  // Fan out from Boot into all four initial cache occupancies (mask 0..3).
  boot_cache(mask: InitMask): Boot -> Run then {
    (u8(mask) & u8(1)) != u8(0) ? { data.obs[u32(0)].cached = OptPage.PageOld } | { }
    (u8(mask) & u8(2)) != u8(0) ? { data.obs[u32(1)].cached = OptPage.PageOld } | { }
  }

  break_mapping: Run -> Run when data.phase == u8(0) then {
    data.phase = u8(1)
  }

  publish_break(i: ObsId): Run -> Run when data.phase >= u8(1) && data.obs[u32(i)].visible == Descriptor.DescOld then {
    data.obs[u32(i)].visible = Descriptor.DescInvalid
  }

  issue_invalidation: Run -> Run when %s then {
    data.phase = u8(2)
  }

  service_invalidation(i: ObsId): Run -> Run when %s then {
    data.obs[u32(i)].cached = OptPage.NoPage
    data.obs[u32(i)].invalidated = true
  }

  acknowledge(i: ObsId): Run -> Run when %s then {
    data.obs[u32(i)].acknowledged = true
  }

  complete_invalidation: Run -> Run when %s then {
    data.phase = u8(3)
  }

  make_mapping: Run -> Run when data.phase == u8(3) then {
    data.phase = u8(4)
  }

  publish_make(i: ObsId): Run -> Run when data.phase >= u8(4) && data.obs[u32(i)].visible == Descriptor.DescInvalid then {
    data.obs[u32(i)].visible = Descriptor.DescNew
  }

  // Reclaim deliberately does not guard on safety predicates: the preceding
  // protocol steps must establish them.
  reclaim: Run -> Run when data.phase == u8(4) then {
    data.phase = u8(5)
  }

  start_access(i: ObsId): Run -> Run when data.obs[u32(i)].cached == OptPage.NoPage && data.obs[u32(i)].inflight == OptPage.NoPage && data.obs[u32(i)].visible != Descriptor.DescInvalid then {
    data.obs[u32(i)].visible == Descriptor.DescOld ? {
      data.obs[u32(i)].inflight = OptPage.PageOld
    } | {
      data.obs[u32(i)].inflight = OptPage.PageNew
    }
  }

  finish_access(i: ObsId): Run -> Run when data.obs[u32(i)].inflight != OptPage.NoPage then {
    data.obs[u32(i)].inflight == OptPage.PageOld ? {
      data.obs[u32(i)].inflight = OptPage.NoPage
      data.obs[u32(i)].cached = OptPage.PageOld
      data.old_access = true
      data.phase == u8(5) ? { data.stale_access = true } | { }
    } | {
      data.obs[u32(i)].inflight = OptPage.NoPage
      data.obs[u32(i)].cached = OptPage.PageNew
      data.new_access = true
    }
  }

  access_cached(i: ObsId): Run -> Run when (data.obs[u32(i)].cached == OptPage.PageOld && (!data.old_access || (data.phase == u8(5) && !data.stale_access))) || (data.obs[u32(i)].cached == OptPage.PageNew && !data.new_access) then {
    data.obs[u32(i)].cached == OptPage.PageOld ? {
      data.old_access = true
      data.phase == u8(5) ? { data.stale_access = true } | { }
    } | {
      data.new_access = true
    }
  }
}

acknowledged_before_reclaim: invariant (s: RemapState, d: RemapData) {
  d.phase != u8(5) || (d.obs[u32(0)].acknowledged && d.obs[u32(1)].acknowledged)
}

no_old_reference_after_reclaim: invariant (s: RemapState, d: RemapData) {
  d.phase != u8(5) || (
    d.obs[u32(0)].visible != Descriptor.DescOld &&
    d.obs[u32(0)].cached != OptPage.PageOld &&
    d.obs[u32(0)].inflight != OptPage.PageOld &&
    d.obs[u32(1)].visible != Descriptor.DescOld &&
    d.obs[u32(1)].cached != OptPage.PageOld &&
    d.obs[u32(1)].inflight != OptPage.PageOld
  )
}

no_access_to_reclaimed_page: invariant (s: RemapState, d: RemapData) {
  !d.stale_access
}

old_page_accessible: (s: RemapState, d: RemapData): Bool = d.old_access

old_access_can_be_inflight: (s: RemapState, d: RemapData): Bool =
  d.obs[u32(0)].inflight == OptPage.PageOld || d.obs[u32(1)].inflight == OptPage.PageOld

remap_finishes_and_new_page_accessible: (s: RemapState, d: RemapData): Bool =
  d.phase == u8(5) && d.new_access

main: (): i32 = 0
`, policy, issueGuard, serviceGuard, ackGuard, completeGuard)
}
