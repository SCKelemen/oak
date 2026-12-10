//go:build race

package testrunner

// raceEnabled is true in race-detector builds, where the model checker's
// allocation churn costs an order of magnitude more memory.
const raceEnabled = true
