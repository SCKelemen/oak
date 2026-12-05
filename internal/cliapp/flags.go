package cliapp

// The flags several commands share, defined once so that their names,
// environment variables, and checks agree everywhere they appear.

import (
	"fmt"

	"github.com/SCKelemen/clix/v2"

	"github.com/SCKelemen/oak/toolchain"
)

// ProfileFlag registers --profile, the discipline profile
// (docs/spec/85-discipline.md section 1): "default" or "strict"; empty
// selects the module's profile.
func ProfileFlag(fs *clix.FlagSet, value *string) {
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:  "profile",
			Usage: "<name> discipline profile: default or strict (docs/spec/85-discipline.md)",
			Validate: func(profile string) error {
				if profile == "" || profile == "default" || profile == "strict" {
					return nil
				}
				return fmt.Errorf("unknown profile %q (default or strict; docs/spec/85-discipline.md section 1)", profile)
			},
		},
		Value: value,
	})
}

// TargetFlag registers --target, the platform os/arch of a build
// (docs/spec/90-backend.md section 2a). It names no environment variable
// of its own: OAKOS and OAKARCH each default one component of the target
// when the flag is absent, so the command resolves them with the flag
// through target.FromEnv, which keeps the flag ahead of both and both
// ahead of the host.
func TargetFlag(fs *clix.FlagSet, value *string, usage string) {
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{Name: "target", Usage: "<os/arch> " + usage},
		Value:       value,
	})
}

// CPUFlag registers --cpu, the processor passed to the C compiler as
// -mcpu, read from OAKCPU when the flag is absent; empty leaves the
// target's default.
func CPUFlag(fs *clix.FlagSet, value *string) {
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:   "cpu",
			Usage:  "<name> processor for the C compiler's -mcpu, e.g. cortex_m0 (env OAKCPU; default: the target's)",
			EnvVar: "OAKCPU",
		},
		Value: value,
	})
}

// OptFlag registers --opt, the C compiler's optimization level for
// executables (docs/spec/05-ergonomics-and-cost.md, the mechanical
// backend), read from OAKOPT when the flag is absent. Empty keeps the
// level the build has always used, 1.
func OptFlag(fs *clix.FlagSet, value *string) {
	fs.StringVar(clix.StringVarOptions{
		FlagOptions: clix.FlagOptions{
			Name:   "opt",
			Usage:  "<level> C compiler optimization level 0..3 (env OAKOPT; default 1)",
			EnvVar: "OAKOPT",
			Validate: func(level string) error {
				switch level {
				case "0", "1", "2", "3":
					return nil
				}
				return fmt.Errorf("expected an optimization level 0, 1, 2, or 3, got %q", level)
			},
		},
		Value: value,
	})
}

// SanitizeUsage is --sanitize's help text, the same on every command.
const SanitizeUsage = "instrument the program with sanitizers: bare for address,undefined, or --sanitize=list from address, undefined, thread, memory, leak, hwaddress (availability depends on the host), and elision, Oak's own, which keeps every check the compiler proved unnecessary (docs/spec/115-tooling.md section 1a)"

// SanitizeFlag registers --sanitize, the sanitizers a build instruments the
// emitted C with (docs/spec/115-tooling.md section 1a). It is a switch
// that also takes a list: a bare --sanitize selects
// toolchain.DefaultSanitizers, --sanitize=thread,undefined a list, and
// --sanitize=false none. As a switch it never reads the next argument, so
// `oak test --sanitize ./...` keeps its package pattern.
func SanitizeFlag(fs *clix.FlagSet, set *toolchain.Sanitizers) {
	fs.Var(clix.VarOptions{
		FlagOptions: clix.FlagOptions{Name: "sanitize", Usage: SanitizeUsage},
		Value:       sanitizeValue{set},
	})
}

// sanitizeValue is --sanitize's value: a switch whose explicit value is a
// sanitizer list.
type sanitizeValue struct{ set *toolchain.Sanitizers }

func (v sanitizeValue) Set(text string) error {
	switch text {
	case "true":
		return v.SetBool(true)
	case "false":
		return v.SetBool(false)
	}
	parsed, err := toolchain.ParseSanitizers(text)
	if err != nil {
		return err
	}
	*v.set = parsed
	return nil
}

func (v sanitizeValue) SetBool(on bool) error {
	*v.set = nil
	if on {
		*v.set = append(toolchain.Sanitizers{}, toolchain.DefaultSanitizers...)
	}
	return nil
}

func (v sanitizeValue) String() string {
	if v.set == nil {
		return ""
	}
	return v.set.String()
}

// Reset clears the set before the next run of the same command (clix).
func (v sanitizeValue) Reset() { *v.set = nil }
