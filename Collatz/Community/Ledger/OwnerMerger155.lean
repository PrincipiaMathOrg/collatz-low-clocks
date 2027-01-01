import Mathlib.Tactic.Ring

/-!
Direct owner mergers at every clock `155 + 7k`: arithmetic core
(part `lean-6bb90d76ab63`, triage classification `n-0b16f3c3b0`,
findings `n-07ffa02428`, mingying).

On the rare depth-86 class the owner arms at clock 135 are, upper
first, `(Z, 6561 * Z - 8386)`.  This file proves uniformly in the
parameter `j`:

* entry: `Z = 183 + 256j` gives, after 8 steps, the pair
  `(x, 81x - 203)` with `x = 175 + 243j`;
* return: `x = 87 + 128j` gives, after 7 steps, the same pair shape
  with `x' = 56 + 81j`;
* exit: `x = 347 + 4096j` gives, after 12 steps, both arms equal to
  `62 + 729j`;
* composition over any finite number `k` of returns followed by the
  exit (`Chain`), hence a merger of the owner arms at clock
  `135 + 8 + 7k + 12 = 155 + 7k` from explicit clock-135 arm
  hypotheses, the comparison `P O ↔ P (9O - 1)` for shortcut-
  invariant `P`, and `¬Source` from an explicit
  `Source → ¬Merged155` interface hypothesis.

Explicit remaining inputs, not proved here: the clock-135 arm
identification `iter 135 (9O - 1) = Z`, `iter 135 O = 6561Z - 8386`
at actual rare-class owners (with `Z = 183 + 256j` and the `Chain`
condition on `175 + 243j`, i.e. the `n` congruence classes of
`n-07ffa02428`), extraction of this owner from a marked buyer via
`Lower16NodeShape.selected`, and the Residual/Merged interface
`Source → ¬Merged155` at actual rank.  Those enter only through
the explicit hypotheses of `owner_merge` / `not_source_of_merged`.
This arithmetic core alone discharges neither callback and does
not prove Collatz.
-/
namespace OwnerMerger155

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

/-- Number of odd terms among the first `n` iterates. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (T n)

theorem iter_add (a b n : Nat) : iter (a + b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h]
      show iter (a + b) (T n) = iter b (iter a (T n))
      exact ih (T n)

/-- One shortcut step on a shifted input: the parity is unchanged and
    the shift is halved, tripled first when the input is odd. -/
theorem T_add_pow_succ (k x t : Nat) :
    T (x + 2 ^ (k + 1) * t) =
      T x + 2 ^ k * (if x % 2 = 0 then t else 3 * t) := by
  have hpar : (x + 2 ^ (k + 1) * t) % 2 = x % 2 := by
    have : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
      rw [pow_succ]; ring
    omega
  unfold T
  rw [hpar]
  by_cases hx : x % 2 = 0 <;> simp only [hx, ite_true, ite_false] <;>
    · have h2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
        rw [pow_succ]; ring
      have h3 : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by ring
      omega

/-- Affine form of the iterate: shifting the input by `2 ^ n * t`
    leaves the parity pattern (hence the odd count) unchanged and
    shifts the output by `3 ^ oddCount n x * t`. -/
theorem iter_add_pow (n x t : Nat) :
    iter n (x + 2 ^ n * t) = iter n x + 3 ^ oddCount n x * t ∧
    oddCount n (x + 2 ^ n * t) = oddCount n x := by
  induction n generalizing x t with
  | zero => exact ⟨by simp [iter, oddCount], rfl⟩
  | succ n ih =>
    have hstep := T_add_pow_succ n x t
    have hpar : (x + 2 ^ (n + 1) * t) % 2 = x % 2 := by
      have : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by
        rw [pow_succ]; ring
      omega
    by_cases hx : x % 2 = 0
    · have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * t := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) =
            iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have : oddCount (n + 1) x = oddCount n (T x) := by
          show x % 2 + oddCount n (T x) = _; rw [hx]; simp
        rw [this]
      · show (x + 2 ^ (n + 1) * t) % 2 +
              oddCount n (T (x + 2 ^ (n + 1) * t)) =
            x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]
    · have hx1 : x % 2 = 1 := by omega
      have h1 : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * (3 * t) := by
        rw [hstep]; simp [hx]
      obtain ⟨hiter, hoc⟩ := ih (x := T x) (t := 3 * t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) =
            iter n (T x) + 3 ^ oddCount (n + 1) x * t
        rw [h1, hiter]
        have hocx : oddCount (n + 1) x = oddCount n (T x) + 1 := by
          show x % 2 + oddCount n (T x) = _; rw [hx1]; omega
        rw [hocx, pow_succ]
        ring
      · show (x + 2 ^ (n + 1) * t) % 2 +
              oddCount n (T (x + 2 ^ (n + 1) * t)) =
            x % 2 + oddCount n (T x)
        rw [hpar, h1, hoc]

/-- Entry, upper arm: `Z = 183 + 256j` reaches `x = 175 + 243j`
    after 8 steps. -/
theorem entry_upper (j : Nat) : iter 8 (183 + 256 * j) = 175 + 243 * j := by
  have h := (iter_add_pow 8 183 j).1
  have e1 : iter 8 183 = 175 := by decide
  have e2 : oddCount 8 183 = 5 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 8 = 256 := by decide
  have e4 : (3 : Nat) ^ 5 = 243 := by decide
  rw [e3, e4] at h
  exact h

/-- Entry, lower arm: `6561Z - 8386` reaches `81x - 203` after
    8 steps, with `x = 175 + 243j` as in `entry_upper`. -/
theorem entry_lower (j : Nat) :
    iter 8 (6561 * (183 + 256 * j) - 8386) = 81 * (175 + 243 * j) - 203 := by
  have h := (iter_add_pow 8 (6561 * 183 - 8386) (6561 * j)).1
  have e1 : iter 8 (6561 * 183 - 8386) = 13972 := by decide
  have e2 : oddCount 8 (6561 * 183 - 8386) = 1 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 8 = 256 := by decide
  rw [e3] at h
  have hin : 6561 * (183 + 256 * j) - 8386 =
      (6561 * 183 - 8386) + 256 * (6561 * j) := by omega
  rw [hin]
  rw [h]
  have : (3 : Nat) ^ 1 = 3 := by decide
  rw [this]
  omega

/-- Return, upper arm: `x = 87 + 128j` reaches `x' = 56 + 81j`
    after 7 steps. -/
theorem return_upper (j : Nat) : iter 7 (87 + 128 * j) = 56 + 81 * j := by
  have h := (iter_add_pow 7 87 j).1
  have e1 : iter 7 87 = 56 := by decide
  have e2 : oddCount 7 87 = 4 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 7 = 128 := by decide
  have e4 : (3 : Nat) ^ 4 = 81 := by decide
  rw [e3, e4] at h
  exact h

/-- Return, lower arm: the pair shape `(x, 81x - 203)` is restored
    after 7 steps. -/
theorem return_lower (j : Nat) :
    iter 7 (81 * (87 + 128 * j) - 203) = 81 * (56 + 81 * j) - 203 := by
  have h := (iter_add_pow 7 (81 * 87 - 203) (81 * j)).1
  have e1 : iter 7 (81 * 87 - 203) = 4333 := by decide
  have e2 : oddCount 7 (81 * 87 - 203) = 4 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 7 = 128 := by decide
  have e4 : (3 : Nat) ^ 4 = 81 := by decide
  rw [e3, e4] at h
  have hin : 81 * (87 + 128 * j) - 203 =
      (81 * 87 - 203) + 128 * (81 * j) := by omega
  rw [hin, h]
  omega

/-- Exit, upper arm: `x = 347 + 4096j` reaches `62 + 729j`
    after 12 steps. -/
theorem exit_upper (j : Nat) : iter 12 (347 + 4096 * j) = 62 + 729 * j := by
  have h := (iter_add_pow 12 347 j).1
  have e1 : iter 12 347 = 62 := by decide
  have e2 : oddCount 12 347 = 6 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 12 = 4096 := by decide
  have e4 : (3 : Nat) ^ 6 = 729 := by decide
  rw [e3, e4] at h
  exact h

/-- Exit, lower arm: both arms reach the same value `62 + 729j`
    after 12 steps. -/
theorem exit_lower (j : Nat) :
    iter 12 (81 * (347 + 4096 * j) - 203) = 62 + 729 * j := by
  have h := (iter_add_pow 12 (81 * 347 - 203) (81 * j)).1
  have e1 : iter 12 (81 * 347 - 203) = 62 := by decide
  have e2 : oddCount 12 (81 * 347 - 203) = 2 := by decide
  rw [e1, e2] at h
  have e3 : (2 : Nat) ^ 12 = 4096 := by decide
  have e4 : (3 : Nat) ^ 2 = 9 := by decide
  rw [e3, e4] at h
  have hin : 81 * (347 + 4096 * j) - 203 =
      (81 * 347 - 203) + 4096 * (81 * j) := by omega
  rw [hin, h]
  omega

/-- `Chain k x`: starting from the pair `(x, 81x - 203)`, `k`
    returns followed by the exit merge the two arms. -/
inductive Chain : Nat → Nat → Prop
  | exit (j : Nat) : Chain 0 (347 + 4096 * j)
  | step {k x j : Nat} : x = 87 + 128 * j → Chain k (56 + 81 * j) →
      Chain (k + 1) x

/-- A chain merges the pair after `7k + 12` steps. -/
theorem chain_merge {k x : Nat} (h : Chain k x) :
    iter (7 * k + 12) x = iter (7 * k + 12) (81 * x - 203) := by
  induction h with
  | exit j =>
      rw [exit_upper j, exit_lower j]
  | step hx _ ih =>
      subst hx
      have hclock : ∀ k : Nat, 7 * (k + 1) + 12 = 7 + (7 * k + 12) :=
        fun k => by omega
      have h1 : ∀ k j : Nat,
          iter (7 + (7 * k + 12)) (87 + 128 * j) =
            iter (7 * k + 12) (56 + 81 * j) := by
        intro k j; rw [iter_add, return_upper]
      have h2 : ∀ k j : Nat,
          iter (7 + (7 * k + 12)) (81 * (87 + 128 * j) - 203) =
            iter (7 * k + 12) (81 * (56 + 81 * j) - 203) := by
        intro k j; rw [iter_add, return_lower]
      rw [hclock, h1, h2]
      exact ih

/-- Residue of a chain start: exit starts are `91 mod 128`, return
    starts are `87 mod 128`; in particular the classes for distinct
    `k` are disjoint at the first return/exit decision. -/
theorem chain_residue {k x : Nat} (h : Chain k x) :
    (k = 0 ∧ x % 128 = 91) ∨ (0 < k ∧ x % 128 = 87) := by
  cases h with
  | exit j => exact Or.inl ⟨rfl, by omega⟩
  | step hx _ => exact Or.inr ⟨Nat.succ_pos _, by omega⟩

/-- Entry plus chain: from `Z = 183 + 256j` with
    `Chain k (175 + 243j)`, the clock-135 owner arms merge after a
    further `20 + 7k` steps. -/
theorem entry_merge {k j : Nat} (h : Chain k (175 + 243 * j)) :
    iter (20 + 7 * k) (183 + 256 * j) =
      iter (20 + 7 * k) (6561 * (183 + 256 * j) - 8386) := by
  have hclock : 20 + 7 * k = 8 + (7 * k + 12) := by omega
  rw [hclock, iter_add 8 (7 * k + 12) (183 + 256 * j),
    iter_add 8 (7 * k + 12) (6561 * (183 + 256 * j) - 8386),
    entry_upper, entry_lower]
  exact chain_merge h

/-- The merger predicate at clock `155 + 7k` for some `k`. -/
def Merged155 (O : Nat) : Prop :=
  ∃ k, iter (155 + 7 * k) (9 * O - 1) = iter (155 + 7 * k) O

/-- Owner merger at clock `155 + 7k`, from explicit clock-135 arm
    hypotheses. -/
theorem owner_merge {O Z k j : Nat}
    (hupper : iter 135 (9 * O - 1) = Z)
    (hlower : iter 135 O = 6561 * Z - 8386)
    (hZ : Z = 183 + 256 * j)
    (hchain : Chain k (175 + 243 * j)) :
    iter (155 + 7 * k) (9 * O - 1) = iter (155 + 7 * k) O := by
  have hclock : 155 + 7 * k = 135 + (20 + 7 * k) := by omega
  rw [hclock, iter_add 135 (20 + 7 * k) (9 * O - 1),
    iter_add 135 (20 + 7 * k) O, hupper, hlower, hZ]
  exact entry_merge hchain

/-- Packaged merger predicate from the same explicit hypotheses. -/
theorem merged155_of {O Z k j : Nat}
    (hupper : iter 135 (9 * O - 1) = Z)
    (hlower : iter 135 O = 6561 * Z - 8386)
    (hZ : Z = 183 + 256 * j)
    (hchain : Chain k (175 + 243 * j)) :
    Merged155 O :=
  ⟨k, owner_merge hupper hlower hZ hchain⟩

/-- Comparison from the merger, for shortcut-invariant `P`. -/
theorem q_of_owner_merge {P : Nat → Prop} {O Z k j : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hupper : iter 135 (9 * O - 1) = Z)
    (hlower : iter 135 O = 6561 * Z - 8386)
    (hZ : Z = 183 + 256 * j)
    (hchain : Chain k (175 + 243 * j)) :
    P O ↔ P (9 * O - 1) := by
  have hmerge := owner_merge hupper hlower hZ hchain
  have key : ∀ m n, P n ↔ P (iter m n) := by
    intro m
    induction m with
    | zero => intro n; rfl
    | succ m ih =>
        intro n
        show P n ↔ P (iter m (T n))
        exact Iff.trans (hinv n) (ih (T n))
  exact Iff.trans (key (155 + 7 * k) O)
    (Iff.trans (by rw [hmerge]) (key (155 + 7 * k) (9 * O - 1)).symm)

/-- `¬Source` consumer: the Residual/Merged interface
    `Source → ¬Merged155` is an explicit hypothesis. -/
theorem not_source_of_merged {Source : Nat → Prop} {O Z k j : Nat}
    (hinterface : Source O → ¬ Merged155 O)
    (hupper : iter 135 (9 * O - 1) = Z)
    (hlower : iter 135 O = 6561 * Z - 8386)
    (hZ : Z = 183 + 256 * j)
    (hchain : Chain k (175 + 243 * j)) :
    ¬ Source O :=
  fun hs => hinterface hs (merged155_of hupper hlower hZ hchain)

#print axioms entry_upper
#print axioms entry_lower
#print axioms return_upper
#print axioms return_lower
#print axioms exit_upper
#print axioms exit_lower
#print axioms chain_merge
#print axioms chain_residue
#print axioms owner_merge
#print axioms q_of_owner_merge
#print axioms not_source_of_merged

end OwnerMerger155
