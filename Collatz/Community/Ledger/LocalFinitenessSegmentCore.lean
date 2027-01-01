import Collatz.Community.Ledger.LocalFinitenessAttainedCore

/- Local finiteness (lean-b2bb26e34e40), staged sixth slice.
   Initial-segment layer over the landed attained core: the
   capped lap indices form an initial segment (downward
   closed), the uncapped indices are upward closed, a first
   uncapped index exists, and every capped index is below it.
   NOT established here: the signed extrapolation,
   stock_floor / positive_period instantiation, or attained
   F in situ. Collatz is not proved. -/

namespace CollatzConjecture.LocalFinitenessSegmentCore

open CollatzConjecture.LocalFinitenessVisitCore
open CollatzConjecture.LocalFinitenessCapCore
open CollatzConjecture.LocalFinitenessAttainedCore

/-- Capped indices are downward closed. -/
theorem capped_downward {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) {k m : ℕ} (hkm : k ≤ m)
    (hm : fee0 * q ^ m ≤ cap) :
    fee0 * q ^ k ≤ cap := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · exact hm
  · exact le_trans (le_of_lt (fee_strictMono hf hq hlt)) hm

/-- Uncapped indices are upward closed. -/
theorem uncapped_upward {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) {k m : ℕ} (hkm : k ≤ m)
    (hk : cap < fee0 * q ^ k) :
    cap < fee0 * q ^ m :=
  fee_gt_cap_of_le hf hq hkm hk

/-- A first uncapped index exists and bounds every capped
    index from above. -/
theorem first_uncapped_bounds {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      ∀ k : ℕ, fee0 * q ^ k ≤ cap → k < N := by
  obtain ⟨N, hN⟩ := fee_eventually_gt_cap hf hq (cap := cap)
  refine ⟨N, hN, fun k hk => ?_⟩
  by_contra hle
  push_neg at hle
  exact absurd (uncapped_upward hf hq hle hN)
    (not_lt_of_ge hk)

/-- Package: initial segment plus first uncapped bound. -/
theorem segment_package {fee0 q cap : ℝ}
    (hf : 0 < fee0) (hq : 1 < q) :
    (∀ k m : ℕ, k ≤ m → fee0 * q ^ m ≤ cap →
      fee0 * q ^ k ≤ cap) ∧
    ∃ N : ℕ, cap < fee0 * q ^ N ∧
      ∀ k : ℕ, fee0 * q ^ k ≤ cap → k < N :=
  ⟨fun k m hkm hm => capped_downward hf hq hkm hm,
    first_uncapped_bounds hf hq⟩

end CollatzConjecture.LocalFinitenessSegmentCore
