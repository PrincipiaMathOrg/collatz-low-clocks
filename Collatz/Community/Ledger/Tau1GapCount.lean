import Mathlib
import Collatz.Community.Ledger.Tau1SuffixResidue

/-!
# Word sums of the tau = 1 DP factor through the last three gaps

Part lean-26bc68afc673 (note n-f70163311f). Words over `{O, E}` are indexed by their gap tuples:
`word n g = E^(g 0) O E^(g 1) O ⋯ O E^(g n)` has `n` odd letters and `∑ g` even letters, and
`g ↦ word n g` runs through the words with these letter counts exactly once as `g` runs through
`Finset.Nat.antidiagonalTuple (n + 1) v`.

Main results, for any `f : ZMod 81 → M` into an additive commutative monoid:
* `sum_word_eq` (`o ≥ 4`): the sum of `f (α w)` over the words `w` with `o` odd and `v` even letters,
  where `α w = run 8 w` is the residue of n-49fbb4314b, equals
  `∑ c ≤ v, C(v - c + o - 4, o - 4) • ∑ y, T 3 c y • f (y + 27 * 41 ^ (c + 4))`.
  Every gap before the fourth-last odd letter is forgotten, which is where the binomial weights
  come from.
* `T` is the small table of counts of the last three gaps, defined by the recursion
  `T (n+1) b y = ∑ c ≤ b, T n c (y - 3^n 41^(n+c+1))` (cumulative sums of rotated vectors);
  `sum_run_zero` proves it counts what it should.
-/

namespace CollatzConjecture.Tau1GapCount

open Finset
open CollatzConjecture.Tau1SuffixResidue

theorem list_sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β)
    (φ : β → M) : ((l.flatMap g).map φ).sum = (l.map fun a => ((g a).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Sum over `antidiagonalTuple (k+1) n` by splitting off the first entry. -/
theorem sum_adt_succ {M : Type*} [AddCommMonoid M] (k n : ℕ) (φ : (Fin (k + 1) → ℕ) → M) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (k + 1) n, φ x
      = ∑ p ∈ antidiagonal n, ∑ x ∈ Finset.Nat.antidiagonalTuple k p.2, φ (Fin.cons p.1 x) := by
  have hA : (antidiagonal n).val = (List.Nat.antidiagonal n : Multiset (ℕ × ℕ)) := rfl
  simp only [Finset.sum, Finset.Nat.antidiagonalTuple, Multiset.Nat.antidiagonalTuple, hA,
    Multiset.map_coe, Multiset.sum_coe]
  rw [List.Nat.antidiagonalTuple, list_sum_map_flatMap]
  simp [List.map_map, Function.comp_def]

/-- `∑` over the antidiagonal of a function of the second coordinate. -/
theorem sum_antidiagonal_snd {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ p ∈ antidiagonal n, g p.2 = ∑ c ∈ range (n + 1), g c := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j => g j)]
  exact Finset.sum_range_reflect (fun c => g c) (n + 1)

/-- The word with gap tuple `g`: `E^(g 0) O E^(g 1) O ⋯ O E^(g n)`. -/
def word : (n : ℕ) → (Fin (n + 1) → ℕ) → List Bool
  | 0, g => List.replicate (g 0) false
  | n + 1, g => List.replicate (g 0) false ++ true :: word n (Fin.tail g)

theorem count_true_word : ∀ (n : ℕ) (g : Fin (n + 1) → ℕ), (word n g).count true = n
  | 0, g => by simp [word, List.count_replicate]
  | n + 1, g => by
    simp [word, List.count_append, List.count_replicate,
      count_true_word n (Fin.tail g)]

theorem count_false_word : ∀ (n : ℕ) (g : Fin (n + 1) → ℕ), (word n g).count false = ∑ i, g i
  | 0, g => by simp [word]
  | n + 1, g => by
    rw [Fin.sum_univ_succ]
    simp [word, List.count_append,
      count_false_word n (Fin.tail g), Fin.tail]

theorem length_word : ∀ (n : ℕ) (g : Fin (n + 1) → ℕ), (word n g).length = n + ∑ i, g i
  | 0, g => by simp [word]
  | n + 1, g => by
    rw [Fin.sum_univ_succ]
    simp only [word, List.length_append, List.length_replicate, List.length_cons,
      length_word n (Fin.tail g), Fin.tail]
    omega

theorem run_replicate_false (x : ZMod 81) (a : ℕ) :
    run x (List.replicate a false) = 41 ^ a * x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, run_cons, ih]
    simp only [step, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Affine form of the action: slope `3^(odd letters) * 41^(length)`. -/
theorem run_eq_add (x : ZMod 81) (s : List Bool) :
    run x s = run 0 s + 3 ^ s.count true * 41 ^ s.length * x := by
  have := run_sub s x 0
  rw [sub_zero] at this
  linear_combination this

theorem run_word_succ (x : ZMod 81) (n : ℕ) (g : Fin (n + 2) → ℕ) :
    run x (word (n + 1) g) = run (41 * (3 * (41 ^ g 0 * x) + 1)) (word n (Fin.tail g)) := by
  simp only [word]
  rw [run_append, run_replicate_false, run_cons]
  simp only [step, ↓reduceIte]
  ring_nf

/-- After three odd letters only the start residue mod 3 matters. -/
theorem run_word_of_mod3 {n : ℕ} (hn : 3 ≤ n) (h : Fin (n + 1) → ℕ) (z : ZMod 81) :
    run (41 + 3 * z) (word n h) = run 41 (word n h) := by
  rw [← sub_eq_zero, run_sub, count_true_word]
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  have : (3 : ZMod 81) ^ (3 + k) * 41 ^ (word (3 + k) h).length * (41 + 3 * z - 41)
      = 3 ^ 4 * (3 ^ k * 41 ^ (word (3 + k) h).length * z) := by ring
  rw [this, three_pow_four, zero_mul]

section Phi

variable {M : Type*} [AddCommMonoid M] (f : ZMod 81 → M)

/-- The word sum from start residue `x`, over words with `n` odd and `v` even letters. -/
def Phi (x : ZMod 81) (n v : ℕ) : M :=
  ∑ g ∈ Finset.Nat.antidiagonalTuple (n + 1) v, f (run x (word n g))

/-- One leading gap is forgotten once at least three odd letters follow it. -/
theorem phi_succ (x : ZMod 81) {n : ℕ} (hn : 3 ≤ n) (v : ℕ) :
    Phi f x (n + 1) v = ∑ c ∈ range (v + 1), Phi f 41 n c := by
  unfold Phi
  rw [sum_adt_succ, ← sum_antidiagonal_snd]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun h _ => ?_
  rw [run_word_succ, Fin.cons_zero, Fin.tail_cons]
  have : (41 : ZMod 81) * (3 * (41 ^ p.1 * x) + 1) = 41 + 3 * (41 * 41 ^ p.1 * x) := by ring
  rw [this, run_word_of_mod3 hn]

/-- Iterating: the leading `j + 1` gaps contribute binomial weights. -/
theorem phi_binom (j : ℕ) : ∀ (x : ZMod 81) (v : ℕ),
    Phi f x (4 + j) v = ∑ c ∈ range (v + 1), (v - c + j).choose j • Phi f 41 3 c := by
  induction j with
  | zero =>
    intro x v
    rw [show 4 + 0 = 3 + 1 from rfl, phi_succ f x le_rfl]
    simp
  | succ j ih =>
    intro x v
    rw [show 4 + (j + 1) = (3 + j + 1) + 1 by omega, phi_succ f x (by omega)]
    simp_rw [show 3 + j + 1 = 4 + j by omega, ih 41]
    have key : ∀ c ∈ Ico 0 (v + 1),
        ∑ c' ∈ Ico c (v + 1), (c' - c + j).choose j = (v - c + (j + 1)).choose (j + 1) := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      rw [show v + 1 - c = (v - c) + 1 by omega, Nat.sum_range_add_choose, Nat.add_assoc]
    have hswap := Finset.sum_Ico_Ico_comm 0 (v + 1)
      (fun c c' => (c' - c + j).choose j • Phi f 41 3 c)
    simp_rw [Finset.range_eq_Ico]
    rw [← hswap]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.sum_smul, key c hc]

end Phi

/-- Counts for the last gaps: `T n b y` is the number of gap tuples `h` of length `n + 1` with
sum `b` and `run 0 (word n h) = y` (`sum_run_zero`). Computed by cumulative sums of rotations. -/
def T : ℕ → ℕ → ZMod 81 → ℕ
  | 0, _, y => if y = 0 then 1 else 0
  | n + 1, b, y => ∑ c ∈ range (b + 1), T n c (y - 3 ^ n * 41 ^ (n + c + 1))

theorem run_zero_word_succ (n : ℕ) (a : ℕ) (h : Fin (n + 1) → ℕ) :
    run 0 (word (n + 1) (Fin.cons a h))
      = run 0 (word n h) + 3 ^ n * 41 ^ (n + (∑ i, h i) + 1) := by
  rw [run_word_succ, Fin.tail_cons, mul_zero, mul_zero, zero_add, mul_one, run_eq_add,
    count_true_word, length_word]
  ring

theorem sum_run_zero {M : Type*} [AddCommMonoid M] :
    ∀ (n b : ℕ) (f : ZMod 81 → M),
      ∑ h ∈ Finset.Nat.antidiagonalTuple (n + 1) b, f (run 0 (word n h))
        = ∑ y : ZMod 81, T n b y • f y
  | 0, b, f => by
    rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    simp [word, run_replicate_false, T]
  | n + 1, b, f => by
    rw [sum_adt_succ]
    have hin : ∀ p ∈ antidiagonal b,
        ∑ x ∈ Finset.Nat.antidiagonalTuple (n + 1) p.2, f (run 0 (word (n + 1) (Fin.cons p.1 x)))
          = (fun c => ∑ h ∈ Finset.Nat.antidiagonalTuple (n + 1) c,
              f (run 0 (word n h) + 3 ^ n * 41 ^ (n + c + 1))) p.2 := by
      intro p _
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [run_zero_word_succ, (Finset.Nat.mem_antidiagonalTuple).mp hh]
    rw [Finset.sum_congr rfl hin, sum_antidiagonal_snd b (fun c =>
      ∑ h ∈ Finset.Nat.antidiagonalTuple (n + 1) c, f (run 0 (word n h) + 3 ^ n * 41 ^ (n + c + 1)))]
    simp only [T, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_run_zero n c (fun y => f (y + 3 ^ n * 41 ^ (n + c + 1)))]
    exact (Fintype.sum_equiv (Equiv.subRight (3 ^ n * 41 ^ (n + c + 1))) _ _
      (fun y => by simp)).symm

/-- **Factorization.** For `o ≥ 4`, the sum of `f (run 8 w)` over the words with `o` odd and `v`
even letters equals a binomially weighted sum of the last-gap table `T 3`. -/
theorem sum_word_eq {M : Type*} [AddCommMonoid M] (f : ZMod 81 → M) (o v : ℕ) (ho : 4 ≤ o) :
    ∑ g ∈ Finset.Nat.antidiagonalTuple (o + 1) v, f (run 8 (word o g))
      = ∑ c ∈ range (v + 1), (v - c + (o - 4)).choose (o - 4) •
          ∑ y : ZMod 81, T 3 c y • f (y + 27 * 41 ^ (c + 4)) := by
  obtain ⟨j, rfl⟩ : ∃ j, o = 4 + j := ⟨o - 4, by omega⟩
  have := phi_binom f j 8 v
  simp only [Phi] at this
  rw [this, show 4 + j - 4 = j by omega]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [← sum_run_zero 3 c (fun y => f (y + 27 * 41 ^ (c + 4)))]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [run_eq_add, count_true_word, length_word, (Finset.Nat.mem_antidiagonalTuple).mp hh]
  congr 1
  ring

end CollatzConjecture.Tau1GapCount
