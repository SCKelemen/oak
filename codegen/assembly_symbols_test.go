package codegen

// keepPrivateSymbols is the C compiler flag of a test that reads the
// assembly of an Oak function. A function nothing outside the unit names
// is `static`, and a forced-inline helper `static inline`
// (docs/spec/90-backend.md section 9a), and the C compiler writes no code
// for a static function nothing calls. OAK_ALL_SYMBOLS keeps every
// function a symbol of the object, as each was before private functions
// had internal linkage.
const keepPrivateSymbols = "-DOAK_ALL_SYMBOLS"
