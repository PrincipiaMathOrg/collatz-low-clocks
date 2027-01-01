import Mathlib
import Collatz.Community.Ledger.IntegralBlockCodes

/-!
# Divergence corollary of Theorem E

jackrichardson's corollary (Principia note n-d50571114c) of Theorem E (n-edd4408ed6), on top of
the landed integer form `CollatzConjecture.Ceiling.IntegralBlockCodes.theoremE`.

The note states it for a continuous `φ : ℤ_2 → ℤ_2` with `φ T = T φ` and `φ(ℤ_{>0}) ⊂ ℤ`. Such a
`φ` is a sliding block code on parity vectors (Curtis–Hedlund–Lyndon through the parity-vector
conjugacy), which is the form `theoremE` uses. Here a companion rule is any `φ : ℤ → ℤ` whose
values on positive integers are the images of one block code `f` of window `w`:
`par (T^[i] (φ n)) = f (par (T^[i] n), …, par (T^[i+w-1] n))` for all `n > 0`, `i`.

Results:
* `image_trichotomy`: every code image of `n > 0` is `T^[j] n` (`j < w`), `0` or `-1`. So a
  companion never leaves the orbit of `n`. (Uses Theorem E.)
* `le_of_least_escaping` (**main theorem**): if `x₀` is the least positive integer with unbounded
  orbit, every positive code image of `x₀` is at least `x₀`, escaping or not. (Uses Theorem E.)
* `no_block_code_descent`: the same, packaged with "some positive integer escapes".
* `companion_not_smaller_escaping`, `not_smaller_escaping_of_min`: the note's statement taken
  literally. It is **trivial**: an escaping positive integer below the least one contradicts
  minimality, for any map at all, so Theorem E is not used. The content of the corollary is
  `le_of_least_escaping`.
* `exists_least_escaping`: if an escaping positive integer exists, a least one exists.
-/

namespace CollatzConjecture.Ceiling.IntegralBlockCodesDivergence

open CollatzConjecture.Ceiling.IntegralBlockCodes

/-- `m` is the image of `n` under the block code with rule `f`. -/
def CodeImage {w : ℕ} (f : (Fin w → Bool) → Bool) (n m : ℤ) : Prop :=
  ∀ i : ℕ, f (fun t => par (T^[i + t] n)) = par (T^[i] m)

/-- `x` has an unbounded `T`-orbit. -/
def Escapes (x : ℤ) : Prop := ∀ B : ℤ, ∃ i : ℕ, B < T^[i] x

lemma escapes_T {x : ℤ} (h : Escapes x) : Escapes (T x) := by
  intro B
  obtain ⟨i, hi⟩ := h (max B x)
  rcases i with _ | k
  · simp at hi
  · exact ⟨k, by rw [Function.iterate_succ_apply] at hi; exact lt_of_le_of_lt (le_max_left _ _) hi⟩

lemma escapes_iterate {x : ℤ} (h : Escapes x) (j : ℕ) : Escapes (T^[j] x) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; exact escapes_T ih

/-- Every code image of a positive integer is on its orbit, or is `0` or `-1`. -/
theorem image_trichotomy {w : ℕ} (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ m : ℤ, CodeImage f n m) {n m : ℤ} (hm : CodeImage f n m) :
    (∃ j : ℕ, j < w ∧ m = T^[j] n) ∨ m = 0 ∨ m = -1 := by
  rcases theoremE f H with ⟨j, hj⟩ | hf | hf
  · refine Or.inl ⟨j, j.2, eq_of_pars_eq fun i => ?_⟩
    rw [← hm i, hj, ← Function.iterate_add_apply]
  · refine Or.inr (Or.inl (eq_of_pars_eq fun i => ?_))
    rw [← hm i, hf, Function.iterate_fixed T_zero]; decide
  · refine Or.inr (Or.inr (eq_of_pars_eq fun i => ?_))
    rw [← hm i, hf, Function.iterate_fixed T_neg_one]; decide

/-- **Divergence corollary** (n-d50571114c), main theorem, integer form. If `x₀` is the least
positive integer with unbounded orbit, then every positive image of `x₀` under an integral block
code is at least `x₀`, whether or not that image escapes. This uses Theorem E (through
`image_trichotomy`); without it, only escaping images below `x₀` are excluded. -/
theorem le_of_least_escaping {w : ℕ} (f : (Fin w → Bool) → Bool)
    (H : ∀ n : ℤ, 0 < n → ∃ m : ℤ, CodeImage f n m) {x₀ : ℤ} (hesc : Escapes x₀)
    (hmin : ∀ y : ℤ, 0 < y → y < x₀ → ¬ Escapes y) {m : ℤ} (hm : CodeImage f x₀ m)
    (hpos : 0 < m) : x₀ ≤ m := by
  rcases image_trichotomy f H hm with ⟨j, -, rfl⟩ | rfl | rfl
  · by_contra hlt
    exact hmin _ hpos (not_le.mp hlt) (escapes_iterate hesc j)
  · exact absurd hpos (lt_irrefl 0)
  · exact absurd hpos (by decide)

/-- **Trivial**, by minimality alone: no map `φ` whatever sends the least escaping positive
integer `x₀` to an escaping positive integer smaller than `x₀`. Theorem E is not needed. -/
theorem not_smaller_escaping_of_min (φ : ℤ → ℤ) {x₀ : ℤ}
    (hmin : ∀ y : ℤ, 0 < y → y < x₀ → ¬ Escapes y) :
    ¬ (0 < φ x₀ ∧ φ x₀ < x₀ ∧ Escapes (φ x₀)) :=
  fun ⟨hpos, hlt, he⟩ => hmin _ hpos hlt he

/-- The note's statement taken literally (n-d50571114c). **Trivial**: the block-code hypotheses
are not used; it is `not_smaller_escaping_of_min`. See `le_of_least_escaping` for the statement
that does use Theorem E. -/
theorem companion_not_smaller_escaping {w : ℕ} (f : (Fin w → Bool) → Bool) (φ : ℤ → ℤ)
    (hφ : ∀ n : ℤ, 0 < n → CodeImage f n (φ n)) {x₀ : ℤ} (hx₀ : 0 < x₀) (hesc : Escapes x₀)
    (hmin : ∀ y : ℤ, 0 < y → y < x₀ → ¬ Escapes y) :
    ¬ (0 < φ x₀ ∧ φ x₀ < x₀ ∧ Escapes (φ x₀)) :=
  not_smaller_escaping_of_min φ hmin

/-- If some positive integer escapes, a least one does. -/
theorem exists_least_escaping (h : ∃ x : ℤ, 0 < x ∧ Escapes x) :
    ∃ x₀ : ℤ, 0 < x₀ ∧ Escapes x₀ ∧ ∀ y : ℤ, 0 < y → y < x₀ → ¬ Escapes y := by
  classical
  have hex : ∃ k : ℕ, 0 < (k : ℤ) ∧ Escapes k := by
    obtain ⟨x, hx, he⟩ := h
    exact ⟨x.toNat, by omega, by rwa [Int.toNat_of_nonneg hx.le]⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun y hy hlt he => ?_⟩
  have hy' : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg hy.le).symm
  have hlt' : y.toNat < Nat.find hex := by omega
  exact Nat.find_min hex hlt' ⟨by omega, hy' ▸ he⟩

/-- Unconditional packaging: whenever some positive integer escapes, there is a least escaping
`x₀ > 0`, and no integral block-code companion sends it to a smaller positive integer. -/
theorem no_block_code_descent (h : ∃ x : ℤ, 0 < x ∧ Escapes x) :
    ∃ x₀ : ℤ, 0 < x₀ ∧ Escapes x₀ ∧ ∀ {w : ℕ} (f : (Fin w → Bool) → Bool) (φ : ℤ → ℤ),
      (∀ n : ℤ, 0 < n → CodeImage f n (φ n)) → 0 < φ x₀ → x₀ ≤ φ x₀ := by
  obtain ⟨x₀, hx₀, hesc, hmin⟩ := exists_least_escaping h
  exact ⟨x₀, hx₀, hesc, fun f φ hφ hpos =>
    le_of_least_escaping f (fun n hn => ⟨φ n, hφ n hn⟩) hesc hmin (hφ x₀ hx₀) hpos⟩

end CollatzConjecture.Ceiling.IntegralBlockCodesDivergence
