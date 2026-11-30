# Intrusive Containers

An intrusive container stores its link structure *inside* the elements —
Linux's `struct list_head`, Serenity's `IntrusiveList<T, &T::m_node>`,
Fuchsia's `fbl::DoublyLinkedList`. Kernels use them because membership
costs no allocation and removal is O(1) from the element itself. The cost
in C/C++ is severe: the links are raw pointers, the container has no idea
what it points at (`container_of` exists to reconstruct the containing
object from a link address), and nothing checks liveness, aliasing, or
even that a node isn't on two queues that both think they own it.

## The Oak doctrine: pools and typed index links

Oak does not imitate the pointer form. The doctrine (surveyed against all
three kernels in `docs/notes/os-structures-survey.md`) is:

> **Elements live in static pools. Links are typed indices into the pool.
> A sentinel index is the null.**

```oak
Thread: type = struct {
  priority: u8
  next: u32
  prev: u32
}

pool: [8]Thread
readyHead: u32 = 255   // sentinel: not linked
```

Executed end to end — enqueue, unlink-from-middle, dequeue —
in `compiler/e2e_scheduler_test.go`.

## Why the index form dominates the pointer form

| Property | `list_head` (pointers) | Oak pool + indices |
| --- | --- | --- |
| identity recovery | `container_of` macro arithmetic | the index *is* the identity |
| link size | 8 bytes per direction | 1–4 bytes (`u8`/`u16`/`u32`) — denser nodes, better cache lines |
| dangling links | undefined behavior | impossible to *dereference outside the pool*: every hop is bounds-checked (or provably in range) |
| stale links | undetectable | detectable: generational handles (index + generation counter) make use-after-free a checked failure |
| allocation | element embeds node, but elements themselves are usually kmalloc'd | pool is static — Power-of-Ten rule 3 by construction |
| serialization / DST | pointer graphs don't serialize | index graphs are position-independent: snapshot the pool, replay deterministically |

The bounds trap per hop is the honest cost. The recorded optimization
path is elision-by-proof: an index that the discipline layer already
proves in-range (a canonical bounded loop over the pool, a link stored
only from checked values) does not need a second dynamic check.

## The hierarchy of intrusive shapes

Ordered by link count per element:

1. **Free list / stack** — one link (`next`): allocation pools.
2. **Singly linked queue** — one link + tail cursor: MPSC mailboxes.
3. **Doubly linked list** — two links: ready queues, LRU, anything with
   O(1) middle removal (the executed example).
4. **Trees** — three links (children + parent) or two + parent-in-tag:
   rbtree/WAVL-style ordered structures (Fuchsia schedules and indexes
   handles with a WAVL tree). Same doctrine, more links; loop form with
   parent links avoids recursion, fitting the discipline profile.
5. **Multi-membership** — an element carrying *several* node structs
   (Linux tasks sit on run queues and wait queues simultaneously) is just
   several typed index fields; the type system keeps queue A's links from
   being used as queue B's, which the pointer form cannot.

## Typed links: phantom indices

Raw `u32` links are honest but promiscuous — nothing stops queue A's index
from landing in pool B. The cure is a one-field generic record:

```oak
Idx[P]: type = struct { raw: u32 }

Thread: type = struct {
  priority: u8
  next: Idx[Thread]     // this link can never point into the Timer pool
}
```

`Idx[Thread]` and `Idx[Timer]` share a shape and are **distinct nominal
types** (declared records are nominal islands; the phantom parameter does
its work purely at compile time), and the monomorphized `oak_Idx_Thread`
is a 4-byte struct — layout-asserted, zero-cost. Executed:
`TestE2EPhantomTypedLinks` runs a free-list over `Idx[Thread]` links, and
`TestNamedRecordsAreNominal` proves the cross-pool rejection. This is the
`Str[Utf8]` doctrine applied to identity: the phantom carries *which pool*
the way the encoding parameter carries *which validity*.

## What's still missing

Monomorphized generic functions (`20-types.md` §11.2) and typestate/resource
protocols (`112-protocols.md` §5a) are now implemented in the compiler, so
generic pool helpers and typestate-tracked handles are expressible directly in
Oak. What remains open for reusable intrusive *libraries* is first-class
single-membership ownership ergonomics over arbitrary pools without manual
assertions (`OAK-B0111` tracks move/ownership rules); asserting pool membership
invariants today is still one rung better than the kernels this chapter
surveyed, where it is an invariant you hope.
