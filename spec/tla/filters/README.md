# TLA+ model of the concurrent Bloom filter

`ConcurrentBloom.tla` models `bloom_add_shared` and `bloom_contains_shared`
(`stdlib/probabilistic/filters_concurrent.oak`): inserters set their key's
bits word by word, each with one atomic fetch-or; readers read a key's probe words one at a time. It is a
hand-written model of the algorithm, not of the compiled code, and its
steps are atomic and totally ordered, so memory orderings are not in it.

```sh
sh spec/tla/filters/check.sh
```

| Configuration | Inserters, readers | Result |
| --- | --- | --- |
| `ConcurrentBloom.N2R1` | 2, 1 | `TypeOK`, `NoFalseNegative`, `Complete`, `OnlyInserted` hold (423 states) |
| `ConcurrentBloom.N3R2` | 3, 2 | the same (153,614 states) |
| `ConcurrentBloom.racy` | 2, 1, `Atomic = FALSE` | `NoFalseNegative` is violated |
| `ConcurrentBloom.racy_complete` | 2, 1, `Atomic = FALSE` | `Complete` is violated |

`NoFalseNegative`: a query that started after its key's insert returned
answers present. `Complete`: once every inserter has returned, every key's
bits are set. `OnlyInserted`: a word holds only bits an insert has written.
The two `racy` configurations replace the fetch-or by a store of the value
read earlier with the bit set (a plain `word = word | bit`); TLC finds the
interleaving in which one inserter's store overwrites the other's bit, so
the model can tell the correct algorithm from the defect.

What this does not show: anything about relaxed memory (the property needs
a happens-before edge between the insert's return and the query's start,
which the program must supply), about more than two words or three
inserters, or about the compiled code, which the pthread stress test in
`compiler/e2e_stdlib_probabilistic_filters_concurrent_test.go` exercises.
