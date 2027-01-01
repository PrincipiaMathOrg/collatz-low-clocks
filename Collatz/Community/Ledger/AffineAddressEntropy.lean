import Mathlib

/-!
Affine address injectivity / tube fiber entropy core
(part lean-b44cabdb20aa).

Exact conditional interface: an affine address map `x ↦ a * x + b` with
`a ≠ 0` is injective over `ℤ` (and over `ℕ` for `a ≥ 1`), so distinct
addresses have distinct images and counting measure is preserved;
multiplying by `2^k` shifts the 2-adic factorization exponent by
exactly `k` for nonzero `x`; balanced tube fibers (each fiber at most `F`) bound the
total count by `F * (number of tubes)`, the finite entropy step.
Identification of the concrete `T`, `b`, `beta`, `rho` and the
`exp(oN)` fiber bound are explicit hypotheses, not proved here.
Conditional interface only.
-/

namespace CollatzConjecture.AffineAddressEntropy

open Finset

/-- Affine address injectivity over `ℤ` when the slope is nonzero. -/
theorem affine_injective_int {a b : ℤ} (ha : a ≠ 0) :
    Function.Injective (fun x : ℤ => a * x + b) := by
  intro x y h
  simp only at h
  have : a * x = a * y := by linarith
  exact mul_left_cancel₀ ha this

/-- Affine address injectivity over `ℕ` when the slope is positive. -/
theorem affine_injective_nat {a b : ℕ} (ha : 0 < a) :
    Function.Injective (fun x : ℕ => a * x + b) := by
  intro x y h
  simp only at h
  have h1 : a * x = a * y := Nat.add_right_cancel h
  exact Nat.mul_left_cancel ha h1

/-- Injective address map preserves counting measure of a finset. -/
theorem card_image_affine_nat {a b : ℕ} (ha : 0 < a) (s : Finset ℕ) :
    (s.image (fun x => a * x + b)).card = s.card :=
  Finset.card_image_of_injective s (affine_injective_nat ha)

/-- Valuation shift: `padicValNat 2 (2^k * x) = k + padicValNat 2 x`
for nonzero `x`. -/
theorem factorization_two_pow_mul {k x : ℕ} (hx : x ≠ 0) :
    (2 ^ k * x).factorization 2 = k + x.factorization 2 := by
  have h2 : (2 : ℕ).factorization = Finsupp.single 2 1 :=
    Nat.Prime.factorization Nat.prime_two
  rw [Nat.factorization_mul (by positivity) hx, Nat.factorization_pow, h2]
  simp [Finsupp.add_apply]

/-- Balanced tube fibers: if every fiber over the tube index set has
at most `F` points, the total is at most `F * (number of tubes)`. -/
theorem total_le_fiber_mul_card {α ι : Type*} [DecidableEq α]
    (tubes : Finset ι) (fiber : ι → Finset α) (F : ℕ)
    (hdisj : (tubes : Set ι).PairwiseDisjoint fiber)
    (hF : ∀ i ∈ tubes, (fiber i).card ≤ F) :
    (tubes.biUnion fiber).card ≤ tubes.card * F := by
  rw [Finset.card_biUnion hdisj]
  calc ∑ i ∈ tubes, (fiber i).card ≤ ∑ _i ∈ tubes, F :=
        Finset.sum_le_sum hF
    _ = tubes.card * F := by rw [Finset.sum_const, smul_eq_mul]

/-- Entropy form: a total of at least `2^(N+1)` points in tubes with
fibers at most `2^k` forces more than `2^(N-k)` tubes when `k ≤ N`
(exact finite form of the fiber/entropy tradeoff). -/
theorem tubes_card_gt_of_total_ge {α ι : Type*} [DecidableEq α]
    (tubes : Finset ι) (fiber : ι → Finset α) (N k : ℕ) (hk : k ≤ N)
    (hdisj : (tubes : Set ι).PairwiseDisjoint fiber)
    (hF : ∀ i ∈ tubes, (fiber i).card ≤ 2 ^ k)
    (htotal : 2 ^ (N + 1) ≤ (tubes.biUnion fiber).card) :
    2 ^ (N - k) < tubes.card := by
  have h := total_le_fiber_mul_card tubes fiber (2 ^ k) hdisj hF
  by_contra hcon
  push Not at hcon
  have h1 : tubes.card * 2 ^ k ≤ 2 ^ (N - k) * 2 ^ k :=
    Nat.mul_le_mul_right _ hcon
  have h2 : 2 ^ (N - k) * 2 ^ k = 2 ^ N := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : (2 : ℕ) ^ N < 2 ^ (N + 1) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  omega

end CollatzConjecture.AffineAddressEntropy
