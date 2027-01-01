import Mathlib

/-! Limit-tree `A_tau` identity (delegate lean-4df92ed269c7).

Abstract finite-path interface only: for a finite family of limit paths
with exponents `nu`, `A_tau(L) = ∑ max(0, nu - L + 3)`.  Spine-child
decomposition, reset vanishing, shift invariance and the
`beta ≤ 2^tau - 1` bound are proved from the stated interfaces.
No counting bound, centre-zero equidistribution, StepOnS or Collatz
conclusion is claimed; those remain unproved inputs. -/

namespace LimitTreeAtau

open Finset

/-- Contribution of one limit path with exponent `nu` at level `L`. -/
def term (nu L : ℤ) : ℤ := max 0 (nu - L + 3)

/-- `A_tau(L)`: sum over a finite family of limit paths. -/
def A {ι : Type*} (s : Finset ι) (nu : ι → ℤ) (L : ℤ) : ℤ :=
  ∑ i ∈ s, term (nu i) L

/-- The defining identity, stated explicitly. -/
theorem A_eq {ι : Type*} (s : Finset ι) (nu : ι → ℤ) (L : ℤ) :
    A s nu L = ∑ i ∈ s, max 0 (nu i - L + 3) := rfl

theorem term_nonneg (nu L : ℤ) : 0 ≤ term nu L := le_max_left _ _

theorem A_nonneg {ι : Type*} (s : Finset ι) (nu : ι → ℤ) (L : ℤ) :
    0 ≤ A s nu L :=
  Finset.sum_nonneg fun i _ => term_nonneg (nu i) L

/-- Raising the level never increases a path contribution. -/
theorem term_antitone {nu L L' : ℤ} (h : L ≤ L') :
    term nu L' ≤ term nu L := by
  unfold term
  exact max_le_max le_rfl (by omega)

theorem A_antitone {ι : Type*} (s : Finset ι) (nu : ι → ℤ)
    {L L' : ℤ} (h : L ≤ L') :
    A s nu L' ≤ A s nu L :=
  Finset.sum_le_sum fun i _ => term_antitone h

/-- One level step: a positive contribution drops by exactly one,
    a zero contribution stays at zero (reset behaviour). -/
theorem term_succ (nu L : ℤ) :
    term nu (L + 1) = max 0 (term nu L - 1) := by
  unfold term
  by_cases h : 0 ≤ nu - L + 3
  · rw [max_eq_right h]
    by_cases h' : 0 ≤ nu - (L + 1) + 3
    · rw [max_eq_right h', max_eq_right (by omega)]; ring
    · rw [max_eq_left (by omega : nu - (L + 1) + 3 ≤ 0),
        max_eq_left (by omega : nu - L + 3 - 1 ≤ 0)]
  · rw [max_eq_left (by omega : nu - L + 3 ≤ 0),
      max_eq_left (by omega : nu - (L + 1) + 3 ≤ 0),
      max_eq_left (by norm_num : (0 : ℤ) - 1 ≤ 0)]

theorem A_succ_le {ι : Type*} (s : Finset ι) (nu : ι → ℤ) (L : ℤ) :
    A s nu (L + 1) ≤ A s nu L :=
  A_antitone s nu (by omega)

/-- Spine-child decomposition: peeling one distinguished path
    (the spine child) off the family splits the sum. -/
theorem A_insert {ι : Type*} [DecidableEq ι] {a : ι} {t : Finset ι} (ha : a ∉ t)
    (nu : ι → ℤ) (L : ℤ) :
    A (insert a t) nu L = term (nu a) L + A t nu L := by
  unfold A
  rw [Finset.sum_insert ha]

/-- Reset: if every path exponent is at most `L - 3`, `A_tau(L) = 0`. -/
theorem A_eq_zero_of_forall_le {ι : Type*} (s : Finset ι) (nu : ι → ℤ)
    (L : ℤ) (h : ∀ i ∈ s, nu i ≤ L - 3) :
    A s nu L = 0 := by
  unfold A term
  apply Finset.sum_eq_zero
  intro i hi
  exact max_eq_left (by have := h i hi; omega)

/-- Conversely, vanishing forces every contribution to vanish. -/
theorem term_eq_zero_of_A_eq_zero {ι : Type*} (s : Finset ι) (nu : ι → ℤ)
    (L : ℤ) (hA : A s nu L = 0) {i : ι} (hi : i ∈ s) :
    term (nu i) L = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => term_nonneg (nu j) L)).mp hA i hi
  exact h

/-- Shift invariance: shifting all exponents and the level together
    leaves `A_tau` unchanged. -/
theorem A_shift {ι : Type*} (s : Finset ι) (nu : ι → ℤ) (L c : ℤ) :
    A s (fun i => nu i + c) (L + c) = A s nu L := by
  unfold A term
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

/-- Uniform exponent bound gives a cardinality bound on `A_tau`. -/
theorem A_le_card_mul {ι : Type*} (s : Finset ι) (nu : ι → ℤ)
    (L M : ℤ) (h : ∀ i ∈ s, nu i ≤ M) :
    A s nu L ≤ s.card * max 0 (M - L + 3) := by
  unfold A
  calc ∑ i ∈ s, term (nu i) L
      ≤ ∑ _i ∈ s, max 0 (M - L + 3) := by
        apply Finset.sum_le_sum
        intro i hi
        unfold term
        exact max_le_max le_rfl (by have := h i hi; omega)
    _ = s.card * max 0 (M - L + 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The `beta ≤ 2^tau - 1` interface bound: a strict bound
    `beta < 2^tau` is the same statement over the naturals. -/
theorem beta_le_of_lt {tau beta : ℕ} (h : beta < 2 ^ tau) :
    beta ≤ 2 ^ tau - 1 :=
  Nat.le_sub_one_of_lt h

theorem lt_of_beta_le {tau beta : ℕ} (h : beta ≤ 2 ^ tau - 1) :
    beta < 2 ^ tau := by
  have hpos : 0 < 2 ^ tau := pow_pos (by norm_num) tau
  omega

/-- Concrete reset/spine sanity values (exact arithmetic). -/
theorem sanity :
    term 5 2 = 6 ∧ term 0 3 = 0 ∧ term (-4) 0 = 0
      ∧ (2 : ℕ) ^ 4 - 1 = 15 := by
  norm_num [term]

end LimitTreeAtau
