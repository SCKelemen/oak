package compiler

import "testing"

// rb_try_erase and hash_try_erase refuse a hook that is linked but is not
// an element of the container they are given, and change nothing. Each
// case below was accepted before the membership walk was added
// (spec/lean/Oak/Stdlib/IntrusiveTreeHistory.lean try_erase_foreign_refused,
// IntrusiveHashWalk.lean try_erase_stale_refused, IntrusiveHashRehash.lean
// try_erase_wrong_array_refused state the same on the extraction).

const intrusiveOwnerProgram = `package main

import("intrusive")

err: (e: intrusive.Error): u32 = e ?
  | .OutOfBounds => u32(1)
  | .AlreadyLinked => u32(2)
  | .NotLinked => u32(3)
  | .Empty => u32(4)
  | .Duplicate => u32(5)
  | .Full => u32(6)

code: (r: Result[u32, intrusive.Error]): u32 = r ?
  | .Ok(v) => v
  | .Err(e) => u32(1000) + err(e)

// Two trees in one hook array: an element of one is not erased through
// the header of the other.
foreign_tree: (): Bool {
  hooks: [4]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(0))
  intrusive.tree_init(nodes, u32(3))
  intrusive.tree_node_init(nodes, u32(1), u64(1))
  intrusive.tree_node_init(nodes, u32(2), u64(2))
  intrusive.rb_insert_equal(nodes, u32(0), u32(1))
  intrusive.rb_insert_equal(nodes, u32(3), u32(2))
  ok: Bool = code(intrusive.rb_try_erase(nodes, u32(0), u32(2))) == u32(1003)
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(3), u32(1))) == u32(1003)
  ok = ok && intrusive.tree_is_linked(nodes, u32(1)) && intrusive.tree_is_linked(nodes, u32(2))
  ok = ok && intrusive.rb_validate(nodes, u32(0)) && intrusive.rb_validate(nodes, u32(3))
  ok = ok && intrusive.tree_size(nodes, u32(0)) == u32(1) && intrusive.tree_size(nodes, u32(3)) == u32(1)
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(3), u32(2))) == u32(2)
  ok = ok && code(intrusive.rb_try_erase(nodes, u32(0), u32(1))) == u32(1)
  ok && intrusive.tree_is_empty(nodes, u32(0)) && intrusive.tree_is_empty(nodes, u32(3))
}

// A hook whose parent link names an element that does not name it back.
stale_tree: (): Bool {
  hooks: [6]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(5))
  i: u32 = 0
  while i < u32(5) {
    intrusive.tree_node_init(nodes, i, u64(i))
    i = i + u32(1)
  }
  intrusive.rb_insert_equal(nodes, u32(5), u32(0))
  intrusive.rb_insert_equal(nodes, u32(5), u32(1))
  intrusive.rb_insert_equal(nodes, u32(5), u32(2))
  nodes[4].parent = u32(1)
  before: intrusive.TreeNode = nodes[1]
  ok: Bool = code(intrusive.rb_try_erase(nodes, u32(5), u32(4))) == u32(1003)
  ok = ok && nodes[1].parent == before.parent && nodes[1].left == before.left && nodes[1].right == before.right
  ok = ok && nodes[4].parent == u32(1)
  ok && intrusive.tree_size(nodes, u32(5)) == u32(3) && intrusive.rb_validate(nodes, u32(5))
}

// Every element of a large tree is still an element: the walk's limit of
// 64 steps is above the height of any red-black tree.
deep_tree: (): Bool {
  hooks: [4098]intrusive.TreeNode
  nodes: [*]intrusive.TreeNode = span(&hooks)
  intrusive.tree_init(nodes, u32(4096))
  intrusive.tree_init(nodes, u32(4097))
  i: u32 = 0
  while i < u32(4096) {
    intrusive.tree_node_init(nodes, i, u64(i))
    intrusive.rb_insert_equal(nodes, u32(4096), i)
    i = i + u32(1)
  }
  ok: Bool = intrusive.rb_validate(nodes, u32(4096))
  i = u32(0)
  while i < u32(4096) {
    ok = ok && code(intrusive.rb_try_erase(nodes, u32(4097), i)) == u32(1003)
    ok = ok && code(intrusive.rb_try_erase(nodes, u32(4096), i)) == i
    ok = ok && code(intrusive.rb_try_erase(nodes, u32(4096), i)) == u32(1003)
    i = i + u32(1)
  }
  ok && intrusive.tree_is_empty(nodes, u32(4096)) && intrusive.rb_validate(nodes, u32(4096))
}

// A hook in no chain whose prev link names a member.
stale_hash: (): Bool {
  bucket_data: [1]u32
  hooks: [3]intrusive.HashNode
  buckets: [*]u32 = span(&bucket_data)
  nodes: [*]intrusive.HashNode = span(&hooks)
  intrusive.hash_buckets_init(buckets)
  intrusive.hash_node_init(nodes, u32(0), u64(1))
  intrusive.hash_node_init(nodes, u32(1), u64(3))
  intrusive.hash_node_init(nodes, u32(2), u64(2))
  intrusive.hash_insert(buckets, nodes, u32(2))
  intrusive.hash_insert(buckets, nodes, u32(0))
  nodes[1].prev = u32(0)
  ok: Bool = code(intrusive.hash_try_erase(buckets, nodes, u32(1))) == u32(1003)
  ok = ok && intrusive.hash_validate(buckets, nodes) && intrusive.hash_count(buckets, nodes) == u32(2)
  ok = ok && intrusive.hash_find(buckets, nodes, u64(2)) == u32(2) && intrusive.hash_find(buckets, nodes, u64(1)) == u32(0)
  ok = ok && code(intrusive.hash_try_erase(buckets, nodes, u32(2))) == u32(2)
  ok = ok && code(intrusive.hash_try_erase(buckets, nodes, u32(2))) == u32(1003)
  ok && code(intrusive.hash_try_erase(buckets, nodes, u32(0))) == u32(0) && intrusive.hash_count(buckets, nodes) == u32(0)
}

// During a rehash an element that has moved to the new array is not
// erased through the old one, and the reverse.
moved_hash: (): Bool {
  old_data: [2]u32
  new_data: [4]u32
  hooks: [2]intrusive.HashNode
  old: [*]u32 = span(&old_data)
  new: [*]u32 = span(&new_data)
  nodes: [*]intrusive.HashNode = span(&hooks)
  intrusive.hash_buckets_init(old)
  intrusive.hash_buckets_init(new)
  intrusive.hash_node_init(nodes, u32(0), u64(0))
  intrusive.hash_node_init(nodes, u32(1), u64(1))
  intrusive.hash_insert(old, nodes, u32(0))
  intrusive.hash_insert(old, nodes, u32(1))
  cursor: u32 = intrusive.hash_rehash_step(old, new, nodes, u32(0), u32(1))
  // Hook 0 is in new, hook 1 still in old.
  ok: Bool = cursor == u32(1)
  ok = ok && code(intrusive.hash_try_erase(old, nodes, u32(0))) == u32(1003)
  ok = ok && code(intrusive.hash_try_erase(new, nodes, u32(1))) == u32(1003)
  ok = ok && intrusive.hash_validate(old, nodes) && intrusive.hash_validate(new, nodes)
  ok = ok && intrusive.hash_split_find(old, new, nodes, cursor, u64(0)) == u32(0)
  ok = ok && intrusive.hash_split_find(old, new, nodes, cursor, u64(1)) == u32(1)
  ok = ok && code(intrusive.hash_try_erase(new, nodes, u32(0))) == u32(0)
  ok = ok && code(intrusive.hash_try_erase(old, nodes, u32(1))) == u32(1)
  ok && intrusive.hash_count(old, nodes) == u32(0) && intrusive.hash_count(new, nodes) == u32(0)
}

main: (): i32 {
  foreign_tree() && stale_tree() && deep_tree() && stale_hash() && moved_hash() ? 42 | 1
}
`

func TestE2EStdlibIntrusiveTryEraseOwner(t *testing.T) {
	root := writeModule(t, map[string]string{
		"oak.mod":  "module example.com/intrusive-owner\noak 0.1.0\n",
		"main.oak": intrusiveOwnerProgram,
	})
	if got := intrusiveInterpret(t, "intrusive-owner-interp", intrusiveOwnerProgram); got != 42 {
		t.Fatalf("interpreter returned %d", got)
	}
	if code, abnormal := buildPackageAndRun(t, New().WithPackageDir(root)); abnormal || code != 42 {
		t.Fatalf("compiled program exited (%d, abnormal=%v)", code, abnormal)
	}
}
