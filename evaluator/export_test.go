package evaluator

// The NaN classification, for the audit in nan_observation_test.go.

var (
	NaNUses        = nanUses
	FloatUses      = floatUses
	FloatOperators = floatOperators
	NaNMints       = nanMints
	NaNCopies      = nanCopies
)

const (
	NaNObserved = nanObserved
	NaNCarried  = nanCarried
	NaNConstant = nanConstant

	UseNegate             = useNegate
	UseConstructorCopy    = useConstructorCopy
	UseConstructorWiden   = useConstructorWiden
	UseConstructorStorage = useConstructorStorage
	UseRoundFloat         = useRoundFloat
	UseSaturatingInteger  = useSaturatingInteger
	UseCheckedInteger     = useCheckedInteger
	UseTruncInteger       = useTruncInteger
	UseBits               = useBits
	UseStorageConversion  = useStorageConversion
	UseAggregateEqual     = useAggregateEqual
	UseZero               = useZero
	UseAssert             = useAssert
	UseSimdLane           = useSimdLane
	UseInspect            = useInspect
	UseNoFloat            = useNoFloat
)

type NaNUse = nanUse
