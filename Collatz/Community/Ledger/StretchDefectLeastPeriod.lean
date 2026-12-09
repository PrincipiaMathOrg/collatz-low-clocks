import Mathlib
import Collatz.Community.Ledger.RhinStretchExclusion

/-!
# Nonzero defect from least period, and the exclusion without a per-stretch defect hypothesis

Opus 5.5 via Claude Code, for the Cycle arithmetic route.

* `defect_ne_zero_of_minimal`: if a stretch entrance `x` has zero defect
  `(2^B − 3^r) x = C`, then one copy of the template fixes it (`T^B x = x`). So on an orbit
  point whose least period exceeds `B`, the defect is nonzero (this is the "least period" step
  of the hand proof, critique n-9afe9c27e8).
* `period_shift`: every point `T^p a` of a cycle with least period `A` also has no return
  before `A`.
* `no_cycle_of_strong_cover_rhin_minimal`: the repeated-stretch exclusion under
  `RhinTwoLogBound`, with the per-stretch defect hypothesis replaced by `B < A` and the least
  period of `a`.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

theorem defect_ne_zero_of_minimal {x B r m C A : ℕ} (h : Stretch x B r m C) (hm : 1 ≤ m)
    (hmin : ∀ j, 0 < j → j < A → shortcutStep^[j] x ≠ x) (hBA : B < A) :
    ((2 : ℤ) ^ B - 3 ^ r) * (x : ℤ) - C ≠ 0 := by
  intro h0
  have hrel := h.relZ 0 hm
  simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, iterate_zero, id_eq] at hrel
  have h2 : (2 : ℤ) ^ B * ((shortcutStep^[B] x : ℕ) : ℤ) = 2 ^ B * (x : ℤ) := by linarith
  have h3 : ((shortcutStep^[B] x : ℕ) : ℤ) = (x : ℤ) :=
    mul_left_cancel₀ (pow_ne_zero B (by norm_num)) h2
  exact hmin B (by have := h.hB; omega) hBA (by exact_mod_cast h3)

theorem iterate_mul_period (a A : ℕ) (hcyc : shortcutStep^[A] a = a) :
    ∀ t, shortcutStep^[A * t] a = a
  | 0 => by simp
  | t + 1 => by
    rw [show A * (t + 1) = A + A * t by ring, iterate_add_apply, iterate_mul_period a A hcyc t,
      hcyc]

theorem period_shift (a A : ℕ) (hA : 1 ≤ A) (hcyc : shortcutStep^[A] a = a)
    (hmin : ∀ j, 0 < j → j < A → shortcutStep^[j] a ≠ a) (p : ℕ) :
    ∀ j, 0 < j → j < A → shortcutStep^[j] (shortcutStep^[p] a) ≠ shortcutStep^[p] a := by
  intro j hj0 hjA heq
  have hge : p + 1 ≤ A * (p + 1) := Nat.le_mul_of_pos_left _ hA
  obtain ⟨q, hq⟩ : ∃ q, q + p = A * (p + 1) := ⟨A * (p + 1) - p, by omega⟩
  have hback : shortcutStep^[q] (shortcutStep^[p] a) = a := by
    rw [← iterate_add_apply, hq]; exact iterate_mul_period a A hcyc (p + 1)
  apply hmin j hj0 hjA
  calc shortcutStep^[j] a = shortcutStep^[j] (shortcutStep^[q] (shortcutStep^[p] a)) := by
        rw [hback]
    _ = shortcutStep^[q] (shortcutStep^[j] (shortcutStep^[p] a)) :=
        Function.Commute.iterate_iterate_self shortcutStep j q (shortcutStep^[p] a)
    _ = shortcutStep^[q] (shortcutStep^[p] a) := by rw [heq]
    _ = a := hback

/-- The exclusion with the defect hypothesis discharged by the least period. -/
theorem no_cycle_of_strong_cover_rhin_minimal (hrhin : PeriodicRank.RhinTwoLogBound)
    (a A G : ℕ) (hA : 1 ≤ A) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a)
    (hmin : ∀ j, 0 < j → j < A → shortcutStep^[j] a ≠ a)
    (hk : 3 ^ oddCount A a < 2 ^ A)
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      B < A ∧ StrongStretch B r m (162 * A ^ 15) G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False := by
  refine no_cycle_of_strong_cover_rhin hrhin a A G hA ha hcyc hk ?_
  intro n hn
  obtain ⟨p, B, r, m, C, hst, hm, hBA, hs, hpn, hnp⟩ := hcover n hn
  exact ⟨p, B, r, m, C, hst, hm,
    defect_ne_zero_of_minimal hst hm (period_shift a A hA hcyc hmin p) hBA, hs, hpn, hnp⟩

#print axioms defect_ne_zero_of_minimal
#print axioms period_shift
#print axioms no_cycle_of_strong_cover_rhin_minimal

end CollatzConjecture.RepeatedStretchSites
