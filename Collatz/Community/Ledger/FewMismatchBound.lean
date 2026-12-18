import Mathlib
import Collatz.Community.Ledger.UnionBound

/-!
# Explicit few-mismatch bound `R^m + fewCard * p^H`

Generic-slope assembly, explicit form of the landed fiber/union
bound (`UnionBound.lean`): each coupled pair of length-`H` words has
pair-process mass at most `p^H` for `1/2 ≤ p ≤ 1` (landed
`pairProb_le_pow`, the prescribed-bits bound), so a finite family's
pair mass is at most `card * p^H`, and the total Hellinger weight is
at most `R^m + fewCard * p^H` given total pair mass at most `1`
(landed `sum_sqrt_mu_le_of_mass_le_one`).  Bounding `fewCard` itself
by agreement-interval positions / prescribed patterns
(`AgreementRun`, `EndpointAgreement`) and the valuation bound remain
paper-only.
-/

namespace TiltWeight

/-- Pair mass of a finite length-`H` family is at most `card * p^H`. -/
theorem sum_pairProb_le_card_mul_pow {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (S : Finset (List Bool × List Bool)) (H : ℕ)
    (hH : ∀ q ∈ S, q.1.length = H ∧ q.2.length = H) :
    (∑ q ∈ S, pairProb p q.1 q.2) ≤ S.card * p ^ H := by
  calc (∑ q ∈ S, pairProb p q.1 q.2)
      ≤ ∑ _q ∈ S, p ^ H := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨h1, h2⟩ := hH q hq
        have h := pairProb_le_pow hp hp1 q.1 q.2 (by rw [h1, h2])
        rwa [h1] at h
    _ = S.card * p ^ H := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Assembly corollary, explicit form: total Hellinger weight
`≤ R^m + fewCard * p^H` when total pair mass is at most `1`. -/
theorem sum_sqrt_mu_le_card_mul_pow {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (S : Finset (List Bool × List Bool)) (H m : ℕ)
    (hH : ∀ q ∈ S, q.1.length = H ∧ q.2.length = H)
    (hmass : (∑ q ∈ S, pairProb p q.1 q.2) ≤ 1) :
    (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m +
        (S.filter (fun q => ¬ m ≤ mismatch q.1 q.2)).card * p ^ H := by
  have hp0 : 0 ≤ p := by linarith
  have hlen : ∀ q ∈ S, q.1.length = q.2.length := by
    intro q hq
    obtain ⟨h1, h2⟩ := hH q hq
    rw [h1, h2]
  have h : (∑ q ∈ S, Real.sqrt (mu p q.1 * mu p q.2)) ≤
      R p ^ m + ∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2 :=
    sum_sqrt_mu_le_of_mass_le_one hp0 hp1 S hlen m hmass
  have hf : (∑ q ∈ S.filter (fun q => ¬ m ≤ mismatch q.1 q.2),
        pairProb p q.1 q.2) ≤
      (S.filter (fun q => ¬ m ≤ mismatch q.1 q.2)).card * p ^ H :=
    sum_pairProb_le_card_mul_pow hp hp1 _ H (fun q hq =>
      hH q (Finset.mem_filter.mp hq).1)
  exact h.trans (add_le_add le_rfl hf)

end TiltWeight
