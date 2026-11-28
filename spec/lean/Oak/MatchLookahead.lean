namespace Oak.MatchLookahead

/-- Token classes inspected by Parser.positionalArmsAhead after layout.
    Delimiter kinds are checked by ordinary parsing. Lookahead needs only depth. -/
inductive Token where
  | trivia | word | pipe | arrow | semi | openGroup | closeGroup | eof
  deriving DecidableEq

def positional (depth : Nat) (leading : Bool) : List Token → Bool
  | [] | .eof :: _ => false
  | .trivia :: rest => positional depth leading rest
  | .pipe :: rest =>
      if leading then positional depth true rest
      else if depth == 0 then true else positional depth false rest
  | .arrow :: rest | .semi :: rest =>
      if depth == 0 then false else positional depth false rest
  | .openGroup :: rest => positional (depth + 1) false rest
  | .closeGroup :: rest =>
      match depth with
      | 0 => false
      | d + 1 => positional d false rest
  | .word :: rest => positional depth false rest

/-- Interior tokens of a balanced group. Arrows, separators and semicolons
    inside it are allowed. End of input cannot appear in a complete group. -/
inductive Balanced : List Token → Prop where
  | nil : Balanced []
  | ordinary {t xs} (h : t = .trivia ∨ t = .word ∨ t = .pipe ∨ t = .arrow ∨ t = .semi)
      (rest : Balanced xs) : Balanced (t :: xs)
  | group {xs ys} (inside : Balanced xs) (rest : Balanced ys) :
      Balanced (.openGroup :: (xs ++ .closeGroup :: ys))

theorem skip_interior {xs : List Token} (h : Balanced xs) (depth : Nat) (suffix : List Token) :
    positional (depth + 1) false (xs ++ suffix) = positional (depth + 1) false suffix := by
  induction h generalizing depth suffix with
  | nil => rfl
  | ordinary h _ ih =>
      rcases h with rfl | rfl | rfl | rfl | rfl <;> simpa [positional] using ih depth suffix
  | group _ _ inside rest =>
      simp only [List.cons_append, List.append_assoc]
      change positional (depth + 1 + 1) false (_ ++ _) = _
      rw [inside]
      exact rest depth suffix

theorem skip_initial_group {xs : List Token} (h : Balanced xs) (suffix : List Token) :
    positional 0 true (.openGroup :: (xs ++ .closeGroup :: suffix)) =
      positional 0 false suffix := by
  change positional (0 + 1) false (xs ++ .closeGroup :: suffix) = _
  rw [skip_interior h]
  rfl

/-- The rest of an arm segment after its first atom. Only outer-level
    separators can decide the match form. -/
inductive ArmTail : List Token → Prop where
  | nil : ArmTail []
  | word {xs} : ArmTail xs → ArmTail (.word :: xs)
  | trivia {xs} : ArmTail xs → ArmTail (.trivia :: xs)
  | group {xs ys} : Balanced xs → ArmTail ys → ArmTail (.openGroup :: (xs ++ .closeGroup :: ys))

theorem skip_arm_tail {xs : List Token} (h : ArmTail xs) (suffix : List Token) :
    positional 0 false (xs ++ suffix) = positional 0 false suffix := by
  induction h with
  | nil => rfl
  | word _ ih => exact ih
  | trivia _ ih => exact ih
  | group inside _ ih =>
      simp only [List.cons_append, List.append_assoc]
      change positional (0 + 1) false (_ ++ _) = _
      rw [skip_interior inside]
      exact ih

theorem route_arm {xs : List Token} (h : ArmTail xs) (suffix : List Token) :
    positional 0 true (.word :: (xs ++ .pipe :: suffix)) = true ∧
    positional 0 true (.word :: (xs ++ .arrow :: suffix)) = false ∧
    positional 0 true (.word :: (xs ++ .semi :: suffix)) = false := by
  simp [positional, skip_arm_tail h]

theorem skip_leading {xs : List Token} (h : ∀ t ∈ xs, t = .trivia ∨ t = .pipe)
    (suffix : List Token) : positional 0 true (xs ++ suffix) = positional 0 true suffix := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have rest := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      rcases h x (by simp) with rfl | rfl <;> exact rest

end Oak.MatchLookahead
