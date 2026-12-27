import Mathlib

/-!
# Residues mod 81 forget everything before the fourth-last odd step

For the drop-(P)(D) `tau = 1` DP of n-a7908ea7f2 (part lean-26bc68afc673): a word is a list of
letters, `true` for an odd step `x ↦ (3x+1)/2` and `false` for an even step `x ↦ x/2`, acting on
`ZMod 81` (division by `2` is multiplication by `41 = 2⁻¹`).

* `two_mul_step`: `step` is the 3-adic shadow of the Collatz steps: `2 * step true x = 3x+1`,
  `2 * step false x = x`.
* `run_sub`: the action is affine with slope `3^(odd letters) * 41^(length)`:
  `run x s - run y s = 3 ^ s.count true * 41 ^ s.length * (x - y)`.
* `run_sub_dvd`: so two starting points give residues that agree modulo `3^m` once the word has at
  least `m` odd letters; `run_indep`: with at least four odd letters the residue mod 81 does not
  depend on the starting point at all.
* `run_append_indep`: hence `run x (p ++ s) = run y s` for any prefix `p`, any `x, y`, when `s`
  has at least four odd letters.

Consequence used in the note: for words with `o ≥ m` odd letters, `α mod 3^m` depends only on the
last `m` odd letters and the even letters after the first of them, so the word counts in the DP
factor as (binomial count of free prefixes) × (a small table over the last `m` gaps).
-/

namespace CollatzConjecture.Tau1SuffixResidue

/-- One letter acting on residues mod 81. -/
def step (b : Bool) (x : ZMod 81) : ZMod 81 := if b then (3 * x + 1) * 41 else 41 * x

/-- The residue after reading the word `s` from the starting residue `x`. -/
def run (x : ZMod 81) (s : List Bool) : ZMod 81 := s.foldl (fun y b => step b y) x

theorem two_mul_41 : (2 : ZMod 81) * 41 = 1 := by decide

theorem two_mul_step (b : Bool) (x : ZMod 81) :
    2 * step b x = if b then 3 * x + 1 else x := by
  cases b
  · simp only [step, Bool.false_eq_true, ↓reduceIte]
    linear_combination x * two_mul_41
  · simp only [step, ↓reduceIte]
    linear_combination (3 * x + 1) * two_mul_41

@[simp] theorem run_nil (x : ZMod 81) : run x [] = x := rfl

theorem run_cons (x : ZMod 81) (b : Bool) (s : List Bool) :
    run x (b :: s) = run (step b x) s := rfl

theorem run_append (x : ZMod 81) (p s : List Bool) : run x (p ++ s) = run (run x p) s := by
  simp [run, List.foldl_append]

/-- The action of a word is affine with slope `3^(odd letters) * 41^(length)`. -/
theorem run_sub (s : List Bool) (x y : ZMod 81) :
    run x s - run y s = 3 ^ s.count true * 41 ^ s.length * (x - y) := by
  induction s generalizing x y with
  | nil => simp
  | cons b s ih =>
    rw [run_cons, run_cons, ih]
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, List.count_cons, beq_iff_eq,
        Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons, pow_succ]
      ring
    · simp only [step, ↓reduceIte, List.count_cons, beq_self_eq_true, List.length_cons,
        pow_succ]
      ring

/-- Residues from two starting points agree modulo `3^m` once the word has `m` odd letters. -/
theorem run_sub_dvd {m : ℕ} (s : List Bool) (hm : m ≤ s.count true) (x y : ZMod 81) :
    ∃ z : ZMod 81, run x s - run y s = 3 ^ m * z := by
  refine ⟨3 ^ (s.count true - m) * 41 ^ s.length * (x - y), ?_⟩
  rw [run_sub]
  have : (3 : ZMod 81) ^ s.count true = 3 ^ m * 3 ^ (s.count true - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  rw [this]
  ring

theorem three_pow_four : (3 : ZMod 81) ^ 4 = 0 := by decide

/-- With at least four odd letters the residue mod 81 forgets the starting point. -/
theorem run_indep (s : List Bool) (h : 4 ≤ s.count true) (x y : ZMod 81) :
    run x s = run y s := by
  obtain ⟨z, hz⟩ := run_sub_dvd s h x y
  rw [three_pow_four, zero_mul] at hz
  exact sub_eq_zero.mp hz

/-- Any prefix is forgotten once the suffix has at least four odd letters. -/
theorem run_append_indep (p s : List Bool) (h : 4 ≤ s.count true) (x y : ZMod 81) :
    run x (p ++ s) = run y s := by
  rw [run_append]
  exact run_indep s h _ _

end CollatzConjecture.Tau1SuffixResidue
