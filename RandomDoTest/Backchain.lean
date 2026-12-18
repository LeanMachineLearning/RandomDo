module

public import RandomDo

set_option linter.style.header false

/-!
# The `backchain` tactic

These tests check the search of `backchain`: the candidates it tries, its backtracking, its
failure cache and its limits.
-/

@[expose] public section

namespace Test.Backchain

/-! ## Hypotheses and premises -/

example (p : Prop) (h : p) : p := by backchain

-- The premise of a hypothesis is proved by another one.
example (p : ℕ → Prop) (h : ∀ c, 0 < c → p c) (c : ℕ) (hc : 0 < c) : p c := by backchain

-- The premises of one hypothesis are not limited in number.
example (p : Prop) (q : ℕ → Prop) (h : q 0 → q 1 → q 2 → q 3 → q 4 → q 5 → p) (h0 : q 0)
    (h1 : q 1) (h2 : q 2) (h3 : q 3) (h4 : q 4) (h5 : q 5) : p := by
  backchain

-- The goal and a premise `∀ x, q x` are proved under their binders.
example (p q : ℕ → Prop) (hp : ∀ c, p c) (h : (∀ c, p c) → ∀ c, q c) : ∀ c, q c := by
  backchain

-- A hypothesis `b ≥ a` is read as `a ≤ b`, which unfolds a reducible definition.
example (a : ℕ) (h : 1 ≥ a) : a ≤ 1 := by backchain

/-! ## Backtracking -/

-- `0 < ?c` is first proved by `_ha`, with which `?c < 5` has no proof.
example (p : Prop) (a b : ℕ) (hb : 0 < b) (_ha : 0 < a) (hb5 : b < 5)
    (h : ∀ c, 0 < c → c < 5 → p) : p := by
  backchain

-- A premise `let y := ?c; q y` has a hole in the value of `y`: the choice of `_hqa` is undone.
example (p : Prop) (q r : ℕ → Prop) (a b : ℕ) (hqb : q b) (_hqa : q a) (hrb : r b)
    (h : ∀ c, (let y := c; q y) → r c → p) : p := by
  backchain

/-! ## The failure cache -/

-- Each goal without holes fails once. Without the cache, the `3 ^ 6` ways to chain `a`, `b` and
-- `c` would exceed the budget.
/--
error: no hypothesis or lemma proves
  p 8
-/
#guard_msgs in
example (p : ℕ → Prop) (a b c : ∀ n, p n → p (n + 1)) : p 8 := by backchain

-- The premise `let y := ?c; q y` reads `q a`, then `q b`: its failure with `a` is not reused.
example (p : Prop) (q s : ℕ → Prop) (a b : ℕ) (hqb : q b) (hsb : s b) (_hsa : s a)
    (h : ∀ c, s c → (let y := c; q y) → p) : p := by
  backchain

-- The hypothesis `hx : t ?c x` of a premise reads `t a x`, then `t b x`: its failure with `a` is
-- not reused.
example (p : Prop) (q s : ℕ → Prop) (t : ℕ → ℕ → Prop) (a b : ℕ) (hsb : s b) (_hsa : s a)
    (hq : ∀ x, t b x → q x) (h : ∀ c, s c → (∀ x, t c x → q x) → p) : p := by
  backchain

/-! ## Constructors -/

example (c : ℕ) (hc : 0 < c) (hc5 : c < 5) : 0 < c ∧ c < 5 := by backchain

-- The witness is found by proving the premise.
example (c : ℕ) (hc : 0 < c) : ∃ x, 0 < x := by backchain

example (p q : Prop) (hpq : p → q) (hqp : q → p) : p ↔ q := by backchain

example : True := by backchain

example (a : ℕ) : a = a := by backchain

-- A conjunction in a premise.
example (p : ℕ → Prop) (h : ∀ c, 0 < c ∧ c < 5 → p c) (c : ℕ) (hc : 0 < c) (hc5 : c < 5) :
    p c := by
  backchain

-- A disjunction has two constructors, and is not split.
/--
error: no hypothesis or lemma proves
  p ∨ q
-/
#guard_msgs in
example (p q : Prop) (hp : p) : p ∨ q := by backchain

/-! ## Symmetry -/

example (c : ℕ) (hc : 1 = c) : c = 1 := by backchain

-- The premise `c = 1` is proved from `1 = c`.
example (p : ℕ → Prop) (h : ∀ c, c = 1 → p c) (c : ℕ) (hc : 1 = c) : p c := by backchain

-- A hypothesis is turned around after its arguments are found.
example (f : ℕ → ℕ) (h : ∀ x, f x = 0) (a : ℕ) : 0 = f a := by backchain

example (a b : ℕ) (h : a ≠ b) : b ≠ a := by backchain

example (p q : Prop) (h : p ↔ q) : q ↔ p := by backchain

/-! ## Lemmas given -/

example (a b : ℕ) (h : a < b) : a ≤ b := by backchain [Nat.le_of_lt]

-- A term other than a name.
example (a b : ℕ) (h : a < b) : a ≤ b := by backchain [Nat.le_of_lt h]

-- The name of a hypothesis changes nothing, and a term that is not a proof is ignored.
example (p : Prop) (h : p) : p := by backchain [h, Nat.succ]

theorem nonempty_of_inhabited.{u} {α : Sort u} [Inhabited α] : Nonempty α := ⟨default⟩

-- A lemma is used at two universe levels, and its instance arguments are synthesized.
example (p : Prop) (h : Nonempty ℕ → Nonempty Type → p) : p := by
  backchain [nonempty_of_inhabited]

theorem zero_le_of_nonempty {α : Type} [Inhabited α] (_h : Nonempty α) (n : ℕ) : 0 ≤ n :=
  n.zero_le

-- The premise `Nonempty ?α` fills `?α`, then the instance `Inhabited ?α` is synthesized.
example (n : ℕ) (h : Nonempty Bool) : 0 ≤ n := by backchain [zero_le_of_nonempty]

-- A lemma whose instance does not exist is not used.
/--
error: no hypothesis or lemma proves
  0 ≤ n
-/
#guard_msgs in
example (n : ℕ) (h : Nonempty Empty) : 0 ≤ n := by backchain [zero_le_of_nonempty]

/-! ## What `backchain` does not do -/

/-- A definition that is not reducible. -/
def Positive (n : ℕ) : Prop := 0 < n

-- A definition is not unfolded.
/--
error: no hypothesis or lemma proves
  Positive n
-/
#guard_msgs in
example (n : ℕ) (h : 0 < n) : Positive n := by backchain

-- An argument that no premise determines is not guessed.
/--
error: no hypothesis or lemma proves
  p
-/
#guard_msgs in
example (p : Prop) (h : ℕ → p) : p := by backchain

-- `False` is not used.
/--
error: no hypothesis or lemma proves
  p
-/
#guard_msgs in
example (p : Prop) (h : False) : p := by backchain

/-! ## Limits -/

-- Six premises are nested.
example (p : ℕ → Prop) (h0 : p 0) (h : ∀ n, p n → p (n + 1)) : p 6 := by backchain

-- A seventh one is not.
/--
error: no hypothesis or lemma proves
  p 7
-/
#guard_msgs in
example (p : ℕ → Prop) (h0 : p 0) (h : ∀ n, p n → p (n + 1)) : p 7 := by backchain

-- Hypotheses that prove each other.
/--
error: no hypothesis or lemma proves
  p
-/
#guard_msgs in
example (p q : Prop) (hpq : p → q) (hqp : q → p) : p := by backchain

-- The premise `t` has no holes: it is tried first, before the `12 ^ 3` values of `a`, `b` and `c`.
/--
error: no hypothesis or lemma proves
  p
-/
#guard_msgs in
example (p t : Prop) (q : ℕ → Prop)
    (h1 : q 1) (h2 : q 2) (h3 : q 3) (h4 : q 4) (h5 : q 5) (h6 : q 6) (h7 : q 7) (h8 : q 8)
    (h9 : q 9) (h10 : q 10) (h11 : q 11) (h12 : q 12)
    (h : ∀ a b c, q a → q b → q c → t → p) : p := by
  backchain

-- The `12 ^ 4` values of `a`, `b`, `c` and `d` are too many to try.
/--
error: `backchain` gave up after 2000 candidates
-/
#guard_msgs in
example (p : Prop) (q : ℕ → Prop) (r : ℕ → ℕ → ℕ → ℕ → Prop)
    (h1 : q 1) (h2 : q 2) (h3 : q 3) (h4 : q 4) (h5 : q 5) (h6 : q 6) (h7 : q 7) (h8 : q 8)
    (h9 : q 9) (h10 : q 10) (h11 : q 11) (h12 : q 12)
    (h : ∀ a b c d, q a → q b → q c → q d → r a b c d → p) : p := by
  backchain

end Test.Backchain
