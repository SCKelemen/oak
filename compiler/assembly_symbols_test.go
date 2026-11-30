package compiler

// keepPrivateSymbols is the C compiler flag of a test that reads the
// machine code of an Oak function by its symbol. A function nothing outside
// the unit names is `static`, and a forced-inline helper `static inline`
// (docs/spec/90-backend.md section 9a), so once the C compiler has inlined
// its calls the function has no code of its own to read.
// OAK_ALL_SYMBOLS keeps every function a symbol of the object, as each was
// before private functions had internal linkage.
const keepPrivateSymbols = "-DOAK_ALL_SYMBOLS"
