# The value differential

## The inputs

| Class | Holds |
| --- | --- |
| `zero-one` | Zero, one, and minus one, which is the pattern with every bit set. |
| `extremes` | The smallest and the largest value of the type read as a signed integer; read as unsigned they are the values on both sides of the sign bit. |
| `beside-extremes` | The value beside each extreme: two, the largest unsigned value less one, the signed minimum plus one and the signed maximum less one. |
| `powers` | Each power of two with the value below it and the value above it, and the negation of each power of two. |
| `shift-counts` | For the count of a shift or a rotation: zero, one, the width less one, the width, the width plus one, twice the width less one, twice the width, and the largest count the type holds. |
| `each-count` | For the count of a shift or a rotation: every count below the width. |
| `float-specials` | Both zeros and both infinities; a format without infinities gives its largest finite value of both signs in their place. |
| `nans` | The quiet NaN without a payload and a signaling NaN with one. |
| `nan-payloads` | Quiet and signaling NaNs with payloads, of both signs. |
| `float-ones` | One and minus one. |
| `float-ends` | The largest normal value and the smallest subnormal value. |
| `float-bounds` | The smallest and the largest subnormal value and the smallest and the largest normal value, of both signs. |
| `float-halves` | A half, one and a half, two, two and a half and three and a half, of both signs, the values beside one, and the largest value below a half: the ties of the rounding intrinsics and the values that round across them. |
| `float-integers` | Where the format stops holding fractions and where it stops holding every integer, and the powers of two at the bounds of the integer types (2^7, 2^8, 2^15, 2^16, 2^31, 2^32, 2^63, 2^64) where the format reaches them: each with the value below it and the value above it, of both signs. |
| `every-pattern` | Every pattern of an 8-bit storage format. |
| `ties` | For a conversion to a floating-point format: in each binade where the source holds more digits than the format, the tie that rounds down to even, the tie that rounds up to even and the last tie, which rounds into the next binade, each with the source's value just below it and just above it. Below the format's normal values, the ties between its subnormal values the same way. |
| `bounds` | For a conversion from a floating-point type to an integer: at the smallest value of the target, at its largest value and at one past each, the source's values at, just below and just above the bound, and those a half and a whole below and above it. |
| `booleans` | False and true. |
