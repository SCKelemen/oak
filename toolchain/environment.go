package toolchain

import (
	"slices"
	"strconv"
	"strings"
)

// The C compiler's environment (docs/spec/115-tooling.md §3.1). A C compiler
// reads more than its command line. Under one argument list clang targets
// the macOS release that MACOSX_DEPLOYMENT_TARGET names and builds against
// the SDK that SDKROOT names, GCC searches CPATH for headers and
// LIBRARY_PATH for libraries, and both take __DATE__ from
// SOURCE_DATE_EPOCH. A build cache keyed on the command line alone serves
// what was built under one value to a build under another.
// EnvironmentIdentity is the part of a key that holds these variables.
//
// Listed for each kind of driver are the variables that the compiler, and
// the linker it runs, are documented to read and that change what is
// written for one command line; where a tool documents none (Apple's
// linker, zig), the ones it is known to read. Not listed are variables
// that say where temporary files go (TMPDIR, TEMP, TMP), how diagnostics
// are printed or logged (LANG and LC_*, which gcc(1) says do not affect
// the encodings of input files or of strings in the output;
// GCC_DIAGNOSTICS_LOG, CC_PRINT_OPTIONS, LD_STATS and the like), what else
// is written beside the output (DEPENDENCIES_OUTPUT, SUNPRO_DEPENDENCIES,
// LLD_REPRODUCE), where another language's headers are
// (CPLUS_INCLUDE_PATH, OBJC_INCLUDE_PATH), where a native GNU link looks
// for the libraries that libraries need (LD_LIBRARY_PATH: it decides
// whether the link succeeds, and nothing that is written), where programs
// are found (PATH: the key holds the content of the driver it resolved to,
// and the tools a driver starts are outside the key, as package buildcache
// says), and the working directory (PWD). The whole environment is not the
// key either: every new terminal would then miss every entry.
//
// The lists are what the manuals name today. A compiler that reads a
// variable not listed here (a wrapper script named by OAK_CC with settings
// of its own, a later release of a driver) is served from the cache across
// that variable's values until OAK_CC_ENV names it.

// gccEnvironment is gcc(1), ENVIRONMENT
// (https://gcc.gnu.org/onlinedocs/gcc/Environment-Variables.html).
var gccEnvironment = []string{
	// Header search paths: as -I, and as -isystem when the language is C.
	"CPATH",
	"C_INCLUDE_PATH",
	// Where the driver finds its subprograms, and crt0.o and its like.
	"COMPILER_PATH",
	"GCC_EXEC_PREFIX",
	// Where a native link finds libraries.
	"LIBRARY_PATH",
	// The time that __DATE__ and __TIME__ expand to.
	"SOURCE_DATE_EPOCH",
	// As -fcompare-debug: a second compilation whose difference from the
	// first fails the build.
	"GCC_COMPARE_DEBUG",
}

// clangEnvironment is clang(1), ENVIRONMENT
// (https://clang.llvm.org/docs/CommandGuide/clang.html), and what else a
// clang driver reads.
var clangEnvironment = []string{
	// clang(1): header search paths, and the macOS release a Darwin build
	// targets when no option names one.
	"CPATH",
	"C_INCLUDE_PATH",
	"MACOSX_DEPLOYMENT_TARGET",
	// The Darwin driver reads the other platforms' deployment targets
	// where it reads that one, and a set one selects its platform.
	"IPHONEOS_DEPLOYMENT_TARGET",
	"TVOS_DEPLOYMENT_TARGET",
	"WATCHOS_DEPLOYMENT_TARGET",
	"XROS_DEPLOYMENT_TARGET",
	"DRIVERKIT_DEPLOYMENT_TARGET",
	// Clang Compiler User's Manual, "CCC_OVERRIDE_OPTIONS"
	// (https://clang.llvm.org/docs/UsersManual.html): edits the command
	// line.
	"CCC_OVERRIDE_OPTIONS",
	// Read as gcc(1) documents them.
	"COMPILER_PATH",
	"LIBRARY_PATH",
	"SOURCE_DATE_EPOCH",
	// xcrun(1) and xcode-select(1), ENVIRONMENT. On macOS the compilers in
	// /usr/bin are one launcher: these choose the developer directory and
	// the toolchain whose compiler it starts, and the SDK that compiler
	// builds against.
	"DEVELOPER_DIR",
	"TOOLCHAINS",
	"SDKROOT",
}

// zigEnvironment is what `zig cc` reads besides what its clang does. zig
// has no manual of its environment; these are the names in the zig 0.16
// executable that choose its library directory, its libc, and the system
// paths of a Nix host. Its other ZIG_ variables say where it caches, what
// it prints and how `zig build` runs.
var zigEnvironment = []string{
	"ZIG_LIB_DIR",
	"ZIG_LIBC",
	"NIX_CFLAGS_COMPILE",
	"NIX_CFLAGS_LINK",
	"NIX_LDFLAGS",
}

// linkEnvironment is what the linkers read, whichever driver runs them.
var linkEnvironment = []string{
	// GNU ld(1), ENVIRONMENT
	// (https://sourceware.org/binutils/docs/ld/Environment.html): the
	// format of input files and the default emulation. And -rpath: the
	// run-time search path of an ELF executable linked without that option.
	"GNUTARGET",
	"LDEMULATION",
	"LD_RUN_PATH",
	// ld.lld(1), ENVIRONMENT VARIABLES: the version string lld writes in
	// the .comment section.
	"LLD_VERSION",
	// Apple's linker: zero for the modification times in the debug map.
	// No manual names it.
	"ZERO_AR_DATE",
}

// keyedEnvironment lists the variables for one kind of driver
// (Driver.Kind). Behind `cc` on PATH ("host") and behind OAK_CC
// ("explicit") the compiler is not known, so they, and a kind this file
// has not heard of, take every list.
func keyedEnvironment(kind string) []string {
	switch kind {
	case "clang":
		return slices.Concat(clangEnvironment, linkEnvironment)
	case "gnu":
		return slices.Concat(gccEnvironment, linkEnvironment)
	case "zig":
		return slices.Concat(zigEnvironment, clangEnvironment, linkEnvironment)
	}
	return slices.Concat(gccEnvironment, clangEnvironment, zigEnvironment, linkEnvironment)
}

// EnvironmentIdentity returns the part of a build-cache key that holds the
// C compiler's environment (docs/spec/115-tooling.md §3.1): for a driver of
// the given kind, the variables in the lists above and those that
// OAK_CC_ENV names (split on white space), one line each in name order.
// The line is `NAME="value"` for a variable environ sets, with the value
// quoted as a Go string, and `NAME` alone for one it does not, so an unset
// variable and an empty one give different keys. No other variable changes
// the result. environ has the form of os.Environ; of two entries for one
// name the later counts, as for a process started with that list, and
// names are compared as written.
func EnvironmentIdentity(kind string, environ []string) string {
	values := make(map[string]string, len(environ))
	for _, entry := range environ {
		if name, value, ok := strings.Cut(entry, "="); ok && name != "" {
			values[name] = value
		}
	}
	names := keyedEnvironment(kind)
	for _, name := range strings.Fields(values["OAK_CC_ENV"]) {
		// No variable's name holds a "=", and a line must read one way.
		if !strings.Contains(name, "=") {
			names = append(names, name)
		}
	}
	slices.Sort(names)
	var identity strings.Builder
	for _, name := range slices.Compact(names) {
		identity.WriteString(name)
		if value, set := values[name]; set {
			identity.WriteByte('=')
			identity.WriteString(strconv.Quote(value))
		}
		identity.WriteByte('\n')
	}
	return identity.String()
}
