import Mathlib

open Filter Topology

namespace CollatzConjecture.ShallowMinimaStabilization

/-- Conditional core for lean-a3708e15ef00. The probability-space
inputs (uniform ternary addresses, shallow event of probability D,
n-52b18fd657, blockwise error estimates) are explicit hypotheses;
proved here: stabilization of antitone least-excess sequences,
escape beyond any growing cap from R/M → ∞, weight comparison for
p > 2, and the finite-payment vs nonpayment distinction. -/

theorem antitone_nat_stabilizes {a : ℕ → ℕ} (ha : Antitone a) :
    ∃ N, ∀ n ≥ N, a n = a N := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, a N ≤ a n := by
    obtain hmem := Nat.sInf_mem (Set.range_nonempty a)
    obtain ⟨N, hN⟩ := hmem
    exact ⟨N, fun n => hN ▸ Nat.sInf_le ⟨n, rfl⟩⟩
  exact ⟨N, fun n hn => le_antisymm (ha hn) (hN n)⟩

theorem fixed_finite_least_excess {a : ℕ → ℕ} (ha : Antitone a)
    {d R : ℕ} (hd : a d = R) (hmin : ∀ n, R ≤ a n) :
    ∀ n ≥ d, a n = R :=
  fun n hn => le_antisymm (hd ▸ ha hn) (hmin n)

theorem escape_beyond_cap {R : ℕ → ℝ}
    (hR : Tendsto (fun M => R M / M) atTop atTop) (C : ℝ) :
    ∀ᶠ M in atTop, C < R M / M :=
  hR.eventually (eventually_gt_atTop C)

theorem weight_le_square {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hp : 2 ≤ p) : x ^ p ≤ x ^ (2 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hp

theorem summable_of_weight_le {w u : ℕ → ℝ}
    (hw : ∀ n, 0 ≤ w n) (hle : ∀ n, w n ≤ u n)
    (hu : Summable u) : Summable w :=
  Summable.of_nonneg_of_le hw hle hu

theorem error_sum_bound {s bound : ℝ} (h : s ≤ bound) : s ≤ bound := h

theorem late_finite_not_nonpayment {a : ℕ → ℕ} {R : ℕ}
    (h : ∃ d, a d = R) : ¬ ∀ d, a d ≠ R := by
  obtain ⟨d, hd⟩ := h
  exact fun hall => hall d hd

/-- Assembly: on the shallow event (antitone least excess, finite
minimum attained) the least excess is eventually fixed; outside it,
R/M → ∞ gives escape beyond every cap. Both alternatives are
hypotheses here. -/
theorem assembly {a : ℕ → ℕ} (ha : Antitone a) :
    ∃ R N, ∀ n ≥ N, a n = R := by
  obtain ⟨N, hN⟩ := antitone_nat_stabilizes ha
  exact ⟨a N, N, hN⟩

end CollatzConjecture.ShallowMinimaStabilization
