package prove

import "testing"

// Theorems over instances whose payloads apply another generic type to
// the template's parameters (docs/spec/30-adts-patterns.md section 1a):
// Envelope[u8] holds a Box[u8], and Deep[u8] an Envelope[Pair[u8, u8]].
// The interpreter builds each value from the declarations, and the zero
// value of an instance from the declared payload under the instance's
// arguments (section 2). The payload `Box[T]` is not one identifier, so the
// interpreter had no type for it and left the zero value's payload out.
const nestedPayloadLaws = `
Pair[A, B]: type = struct { a: A, b: B }
Box[T]: type = Put: T | Nil
Envelope[T]: type = Wrap: Box[T] | Empty
Deep[T]: type = D: Envelope[Pair[T, u8]] | E

seal: (x: u8): Envelope[u8] = x == u8(0) ? .Wrap(.Nil) | .Wrap(.Put(x))
unbox: (b: Box[u8]): u8 = b ? | .Put(v) => v | .Nil => u8(0)
open: (e: Envelope[u8]): u8 = e ? | .Wrap(b) => unbox(b) | .Empty => u8(255)

pack: (x: u8): Deep[u8] {
  p: Pair[u8, u8]
  p.a = x
  p.b = x
  .D(.Wrap(.Put(p)))
}
first: (b: Box[Pair[u8, u8]]): u8 = b ? | .Put(p) => p.a | .Nil => u8(0)
inner: (e: Envelope[Pair[u8, u8]]): u8 = e ? | .Wrap(b) => first(b) | .Empty => u8(0)
unpack: (d: Deep[u8]): u8 = d ? | .D(e) => inner(e) | .E => u8(0)

blank: (): Envelope[u8] {
  e: Envelope[u8]
  e
}
blank_deep: (): Deep[u8] {
  d: Deep[u8]
  d
}

sum_in_sum: theorem (x: u8) { open(seal(x)) == x }

record_in_sum: theorem (x: u8) { unpack(pack(x)) == x }

zero_is_the_first_variant: theorem (x: u8) {
  open(blank()) == u8(0) && unpack(blank_deep()) == u8(0)
}

main: (): i32 = 0
`

func TestNestedGenericPayloadsAreDecided(t *testing.T) {
	model := check(t, nestedPayloadLaws)
	allDecided(t, model, "sum_in_sum", "record_in_sum", "zero_is_the_first_variant")
	valuesOf(t, model,
		[2]string{"seal(u8(7))", "Envelope.Wrap(Box.Put(7))"},
		[2]string{"seal(u8(0))", "Envelope.Wrap(Box.Nil)"},
		// Zero-initialized storage: the first variant, with the zero of
		// the instance's payload at every depth.
		[2]string{"blank()", "Envelope.Wrap(Box.Put(0))"},
		[2]string{"open(blank())", "0"},
		[2]string{"unpack(blank_deep())", "0"},
	)
}
