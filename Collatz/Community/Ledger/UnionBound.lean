import Mathlib
import Collatz.Community.Ledger.TiltWeight

/-!
# Fiber/union bound for the few-mismatch mass (generic-slope assembly)

Generic-slope assembly: the few-mismatch mass
`sum_{q in S, mismatch < m} pairProb q` in landed
`sum_sqrt_mu_le_of_mass_le_one` is bounded on paper by a union bound
over agreement-interval starting positions (landed AgreementRun) and
prescribed-bit patterns (landed pairProb_le_pow / EndpointAgreement).
The abstract counting step is a fiber bound: if every element of a
finite family is assigned a key in a finite key set and each fiber
has mass at most `B`, total mass is at most `|keys| * B`.  Combined
corollary: total Hellinger weight `<= R^m + |keys| * B` given total
pair mass `<= 1` and a fiber bound on the few-mismatch part.
Identifying keys/fibers with interval positions/patterns and the
valuation bound remain paper-only.
-/

namespace TiltWeight

/-- Abstract union/fiber bound. -/
theorem sum_le_card_mul_of_fiber_le {α κ : Type*} [DecidableEq κ]
    (T : Finset α) (K : Finset κ) (key : α → κ) (f : α → ℝ)
    (hkey : ∀ q ∈ T, key q ∈ K) {B : ℝ}
    (hfiber : ∀ k ∈ K, (∑ q ∈ T.filter (fun q => key q = k), f q) ≤ B) :
    (∑ q ∈ T, f q) ≤ K.card * B := by
  have hsplit : (∑ q ∈ T, f q) =
      ∑ k ∈ K, ∑ q ∈ T.filter (fun q => key q = k), f q :=
    (Finset.sum_fiberwise_of_maps_to hkey f).symm
  rw [hsplit]
  calc (∑ k ∈ K, ∑ q ∈ T.filter (fun q => key q = k), f q)
      ≤ ∑ _k ∈ K, B := Finset.sum_le_sum hfiber
    _ = K.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 400000 in
/-- Assembly corollary: Hellinger weight `<= R^m + |keys| * B` when
total pair mass is at most `1` and the few-mismatch mass has a fiber
bound `B` over keys `K` (interval positions/patterns on paper). -/
theorem sum_sqrt_mu_le_of_fiber {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {κ : Type*} [DecidableEq κ]
    (S : Finset (List Bool × List Bool))
    (hlen : ∀ q ∈ S, q.1.length = q.2.length) (m : ℕ)
    (hmass : (∑ q ∈ S, pairProb p q.1 q.2) ≤ 1)
    (K : Finset κ) (key : List Bool × List Bool → κ) {B : ℝ}
    (hkey : ∀ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
      key q ∈ K)
    (hfiber : ∀ k ∈ K,
      (∑ q ∈ (S.filter (fun q => ¬ m ≤ mismatch q.1 q.2)).filter
        (fun q => key q = k), pairProb p q.1 q.2) ≤ B) :
    (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m + K.card * B := by
  have h : (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m + ∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2 :=
    sum_sqrt_mu_le_of_mass_le_one hp0 hp1 S hlen m hmass
  have hf : (∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) ≤ K.card * B :=
    @sum_le_card_mul_of_fiber_le (List Bool × List Bool) κ inferInstance
      (S.filter (fun q => ¬ m ≤ mismatch q.1 q.2)) K key
      (fun q => pairProb p q.1 q.2) hkey B hfiber
  exact h.trans (add_le_add le_rfl hf)

end TiltWeight
