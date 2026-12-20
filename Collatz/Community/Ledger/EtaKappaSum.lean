import Mathlib
import Collatz.Community.Ledger.EtaKappaExcess

/-!
# Eta/kappa identity with the total written as a sum (part lean-5166c97f3cf3)

Companion to `EtaKappaExcess` (ryansandford), which states the identity with a scalar total.
Here the total is `∑ d ∈ s, κ d`, as in the part goal `η_p = 1 - κ_p / ∑_d κ_d`:
* `eta_sum_eq`: `etaOf (κ p) (∑ d ∈ s, κ d) = 1 - κ p / ∑ d ∈ s, κ d`.
* `eta_sum_eq_erase`: for `p ∈ s`, `η_p = (∑ d ∈ s.erase p, κ d) / ∑ d ∈ s, κ d`.
* `eta_sum_mem`: for nonnegative `κ` with positive total, `0 ≤ η_p ≤ 1`.
* `excess_bound`: if `e` satisfies the excess step at every index and is bounded by `M`,
  then `e i ≤ (1 - η θ)^n * M` for all `n, i`.
-/

namespace EtaKappaSum

open EtaKappaExcess

theorem eta_sum_eq {ι : Type*} (s : Finset ι) (κ : ι → ℚ) (p : ι)
    (h : (∑ d ∈ s, κ d) ≠ 0) :
    etaOf (κ p) (∑ d ∈ s, κ d) = 1 - κ p / ∑ d ∈ s, κ d :=
  eta_eq (κ p) _ h

theorem eta_sum_eq_erase {ι : Type*} [DecidableEq ι] (s : Finset ι) (κ : ι → ℚ) {p : ι}
    (hp : p ∈ s) :
    etaOf (κ p) (∑ d ∈ s, κ d) = (∑ d ∈ s.erase p, κ d) / ∑ d ∈ s, κ d := by
  unfold etaOf
  rw [← Finset.add_sum_erase s κ hp, add_sub_cancel_left]

theorem eta_sum_mem {ι : Type*} (s : Finset ι) (κ : ι → ℚ) {p : ι} (hp : p ∈ s)
    (hκ : ∀ d ∈ s, 0 ≤ κ d) (ht : 0 < ∑ d ∈ s, κ d) :
    0 ≤ etaOf (κ p) (∑ d ∈ s, κ d) ∧ etaOf (κ p) (∑ d ∈ s, κ d) ≤ 1 :=
  ⟨eta_nonneg _ _ (Finset.single_le_sum hκ hp) ht, eta_le_one _ _ (hκ p hp) ht⟩

theorem excess_bound (e : ℕ → ℚ) (eta theta M : ℚ) (G : ℕ)
    (hfactor : 0 ≤ 1 - eta * theta)
    (hstep : ∀ i, e i ≤ (1 - eta * theta) * e (i + G))
    (hM : ∀ j, e j ≤ M) (n i : ℕ) :
    e i ≤ (1 - eta * theta) ^ n * M := by
  have h := excess_iter e eta theta G hfactor hstep n i
  have hp : 0 ≤ (1 - eta * theta) ^ n := pow_nonneg hfactor n
  calc e i ≤ (1 - eta * theta) ^ n * e (i + n * G) := h
    _ ≤ (1 - eta * theta) ^ n * M := mul_le_mul_of_nonneg_left (hM _) hp

end EtaKappaSum
