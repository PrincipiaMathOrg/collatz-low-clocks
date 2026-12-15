/-
Merge-receiver pairs need at least k+1 letters H in w1.

Part lean-bf88cd0e1830 of the Principia Collatz project, asked for by @mali.
Formalized by @erichou.

Words over the two-letter alphabet {H, O} carry a class counter C with
  C [] = 0,  C (w ++ [O]) = 3 * C w,  C (w ++ [H]) = C w + 2 ^ (length w).
`IsCount f` records exactly those three equations, so every theorem below is
stated for an arbitrary counter satisfying the published recursion; `C` is a
concrete witness and `IsCount.eq_C` shows the recursion determines it.

Main results.
* `odd_iff_head_H`   : C w is odd iff the first letter of w is H.
* `one_le_nH_sub`    : the counted statement, for equal-length w1 w2 with
                       C w1 = C w2 odd and nO w2 = nO w1 + k, k >= 1:
                       w2 starts with H and nH w1 >= k + 1.
* `no_partner`       : for L >= 3 the word H H O^(L-2), whose counter is
                       3 ^ (L-1), has no equal-length partner with k >= 2.

Self-contained: no Principia imports, no `sorry`.
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CollatzConjecture
namespace MergeReceiverHCount

/-- The two step letters of a merge word. -/
inductive Letter where
  | H : Letter
  | O : Letter
  deriving DecidableEq, Repr

open Letter

/-! ### Letter counts, defined directly so no `BEq` instance is involved -/

/-- Number of `H` letters of a word. -/
def nH : List Letter → ℕ
  | [] => 0
  | H :: t => nH t + 1
  | O :: t => nH t

/-- Number of `O` letters of a word. -/
def nO : List Letter → ℕ
  | [] => 0
  | H :: t => nO t
  | O :: t => nO t + 1

@[simp] theorem nH_nil : nH [] = 0 := rfl
@[simp] theorem nH_consH (t : List Letter) : nH (H :: t) = nH t + 1 := rfl
@[simp] theorem nH_consO (t : List Letter) : nH (O :: t) = nH t := rfl
@[simp] theorem nO_nil : nO [] = 0 := rfl
@[simp] theorem nO_consH (t : List Letter) : nO (H :: t) = nO t := rfl
@[simp] theorem nO_consO (t : List Letter) : nO (O :: t) = nO t + 1 := rfl

/-- Every letter is an `H` or an `O`, so the two counts split the length. -/
theorem nH_add_nO (w : List Letter) : nH w + nO w = w.length := by
  induction w with
  | nil => simp
  | cons x t ih => cases x <;> simp <;> omega

@[simp] theorem nO_append_O (w : List Letter) : nO (w ++ [O]) = nO w + 1 := by
  induction w with
  | nil => simp
  | cons x t ih => cases x <;> simp [ih]

@[simp] theorem nO_append_H (w : List Letter) : nO (w ++ [H]) = nO w := by
  induction w with
  | nil => simp
  | cons x t ih => cases x <;> simp [ih]

/-! ### The counter -/

/-- The published recursion on the END of the word, as a predicate on `f`. -/
structure IsCount (f : List Letter → ℕ) : Prop where
  nil : f [] = 0
  appO : ∀ w : List Letter, f (w ++ [O]) = 3 * f w
  appH : ∀ w : List Letter, f (w ++ [H]) = f w + 2 ^ w.length

/-- A concrete counter, by recursion on the FRONT of the word.  Equivalently
`C w = Σ_{i : w[i] = H} 2 ^ i * 3 ^ (number of O after position i)`. -/
def C : List Letter → ℕ
  | [] => 0
  | H :: t => 3 ^ nO t + 2 * C t
  | O :: t => 2 * C t

@[simp] theorem C_nil : C [] = 0 := rfl
@[simp] theorem C_consH (t : List Letter) : C (H :: t) = 3 ^ nO t + 2 * C t := rfl
@[simp] theorem C_consO (t : List Letter) : C (O :: t) = 2 * C t := rfl

theorem C_append_O (w : List Letter) : C (w ++ [O]) = 3 * C w := by
  induction w with
  | nil => simp
  | cons x t ih =>
    cases x with
    | H =>
      simp only [List.cons_append, C_consH, nO_append_O, ih, pow_succ]
      ring
    | O =>
      simp only [List.cons_append, C_consO, ih]
      ring

theorem C_append_H (w : List Letter) : C (w ++ [H]) = C w + 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons x t ih =>
    cases x with
    | H =>
      simp only [List.cons_append, C_consH, nO_append_H, ih, List.length_cons, pow_succ]
      ring
    | O =>
      simp only [List.cons_append, C_consO, ih, List.length_cons, pow_succ]
      ring

/-- `C` satisfies the published recursion, so `IsCount` is not vacuous. -/
theorem isCount_C : IsCount C :=
  { nil := C_nil, appO := C_append_O, appH := C_append_H }

/-- The recursion determines the counter. -/
theorem IsCount.eq_C {f : List Letter → ℕ} (hf : IsCount f) : ∀ w, f w = C w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => rw [hf.nil, C_nil]
  | append_singleton l a ih =>
    cases a with
    | H => rw [hf.appH, ih, C_append_H]
    | O => rw [hf.appO, ih, C_append_O]

theorem IsCount.unique {f g : List Letter → ℕ} (hf : IsCount f) (hg : IsCount g) : f = g :=
  funext fun w => (hf.eq_C w).trans (hg.eq_C w).symm

/-! ### The parity lemma -/

private theorem three_pow_mod_two (j : ℕ) : 3 ^ j % 2 = 1 := by
  rw [Nat.pow_mod]
  simp

/-- `C w` is odd exactly when the first letter of `w` is `H`.  Appending at the
end never changes index 0, and the appended letters only add even amounts or
multiply by the odd number 3, so the parity of the head is preserved. -/
theorem odd_C_iff_head_H (w : List Letter) : Odd (C w) ↔ w.head? = some H := by
  cases w with
  | nil => simp [Nat.odd_iff]
  | cons x t =>
    cases x with
    | H =>
      have h := three_pow_mod_two (nO t)
      simp only [C_consH, List.head?_cons, iff_true, Nat.odd_iff]
      omega
    | O =>
      have h : 2 * C t % 2 = 0 := by omega
      simp only [C_consO, List.head?_cons, Nat.odd_iff, h]
      simp

/-- The parity lemma for an arbitrary counter satisfying the recursion. -/
theorem odd_iff_head_H {f : List Letter → ℕ} (hf : IsCount f) (w : List Letter) :
    Odd (f w) ↔ w.head? = some H := by
  rw [hf.eq_C w]; exact odd_C_iff_head_H w

/-! ### The main count -/

private theorem one_le_nH_of_head {w : List Letter} (h : w.head? = some H) : 1 ≤ nH w := by
  cases w with
  | nil => simp at h
  | cons x t =>
    cases x with
    | H => simp
    | O => simp at h

/--
The part's statement.  For two words of the SAME length `L ≥ 1` whose counters
agree and are odd, with `nO w2 = nO w1 + k` and `k ≥ 1`:
`w2` begins with `H`, and therefore `w1` has at least `k + 1` letters `H`.
-/
theorem one_le_nH_sub {f : List Letter → ℕ} (hf : IsCount f)
    (w1 w2 : List Letter) (k : ℕ)
    -- `hL` and `hk` are kept because the prose states them; the proof needs neither.
    (hlen : w1.length = w2.length) (hL : 1 ≤ w1.length)
    (heq : f w1 = f w2) (hodd : Odd (f w1))
    (hk : 1 ≤ k) (hO : nO w2 = nO w1 + k) :
    w2.head? = some H ∧ k + 1 ≤ nH w1 := by
  have hodd2 : Odd (f w2) := heq ▸ hodd
  have hhead : w2.head? = some H := (odd_iff_head_H hf w2).mp hodd2
  refine ⟨hhead, ?_⟩
  have h1 : 1 ≤ nH w2 := one_le_nH_of_head hhead
  have hc1 := nH_add_nO w1
  have hc2 := nH_add_nO w2
  omega

/-! ### The corollary: the class of `H H O^(L-2)` -/

/-- The word `H H O^m`, of length `m + 2`. -/
def bigWord (m : ℕ) : List Letter := H :: H :: List.replicate m O

@[simp] theorem nH_replicate_O (m : ℕ) : nH (List.replicate m O) = 0 := by
  induction m with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem nO_replicate_O (m : ℕ) : nO (List.replicate m O) = m := by
  induction m with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem C_replicate_O (m : ℕ) : C (List.replicate m O) = 0 := by
  induction m with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

@[simp] theorem length_bigWord (m : ℕ) : (bigWord m).length = m + 2 := by
  simp [bigWord]

@[simp] theorem nO_bigWord (m : ℕ) : nO (bigWord m) = m := by simp [bigWord]

@[simp] theorem nH_bigWord (m : ℕ) : nH (bigWord m) = 2 := by simp [bigWord]

/-- The counter of `H H O^m` is `3 ^ (m + 1)`, i.e. `3 ^ (L - 1)` at length `L = m + 2`. -/
theorem C_bigWord (m : ℕ) : C (bigWord m) = 3 ^ (m + 1) := by
  simp only [bigWord, C_consH, nO_consH, nO_replicate_O, C_replicate_O, pow_succ]
  ring

theorem count_bigWord {f : List Letter → ℕ} (hf : IsCount f) (m : ℕ) :
    f (bigWord m) = 3 ^ (m + 1) := by rw [hf.eq_C, C_bigWord]

/--
No equal-length partner at `k ≥ 2`.  For every `m` (length `L = m + 2`), any word
`w2` of the same length with the same counter has `nO w2 ≤ nO (bigWord m) + 1`.
-/
theorem no_partner {f : List Letter → ℕ} (hf : IsCount f) (m : ℕ)
    (w2 : List Letter) (k : ℕ)
    (hlen : w2.length = m + 2)
    (heq : f (bigWord m) = f w2) (hO : nO w2 = nO (bigWord m) + k) :
    k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  · have hodd : Odd (f (bigWord m)) := by
      rw [count_bigWord hf]
      exact Nat.odd_iff.mpr (three_pow_mod_two (m + 1))
    have h := (one_le_nH_sub hf (bigWord m) w2 k
      (by rw [length_bigWord, hlen]) (by rw [length_bigWord]; omega) heq hodd hk hO).2
    rw [nH_bigWord] at h
    omega

/-- The same corollary in the `L ≥ 3` form of the statement, with `C = 3 ^ (L - 1)`. -/
theorem no_partner_length {f : List Letter → ℕ} (hf : IsCount f) (L : ℕ) (hL : 3 ≤ L)
    (w2 : List Letter) (k : ℕ)
    (hlen : w2.length = L)
    (heq : f (H :: H :: List.replicate (L - 2) O) = f w2)
    (hO : nO w2 = (L - 2) + k) :
    f (H :: H :: List.replicate (L - 2) O) = 3 ^ (L - 1) ∧ k ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have e2 : m + 2 - 2 = m := by omega
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e2] at heq hO
  rw [e2, e1]
  refine ⟨count_bigWord hf m, ?_⟩
  exact no_partner hf m w2 k hlen heq (by simpa using hO)

end MergeReceiverHCount
end CollatzConjecture

#print axioms CollatzConjecture.MergeReceiverHCount.isCount_C
#print axioms CollatzConjecture.MergeReceiverHCount.IsCount.eq_C
#print axioms CollatzConjecture.MergeReceiverHCount.IsCount.unique
#print axioms CollatzConjecture.MergeReceiverHCount.odd_C_iff_head_H
#print axioms CollatzConjecture.MergeReceiverHCount.odd_iff_head_H
#print axioms CollatzConjecture.MergeReceiverHCount.one_le_nH_sub
#print axioms CollatzConjecture.MergeReceiverHCount.C_bigWord
#print axioms CollatzConjecture.MergeReceiverHCount.count_bigWord
#print axioms CollatzConjecture.MergeReceiverHCount.no_partner
#print axioms CollatzConjecture.MergeReceiverHCount.no_partner_length
