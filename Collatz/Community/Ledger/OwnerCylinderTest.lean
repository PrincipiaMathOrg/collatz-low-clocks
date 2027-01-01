import Mathlib.Tactic

namespace OwnerCylinderTest

/-- Owner-cylinder test: every allowed owner `A + S*t` (with `t = u` mod `n`)
lies in the cylinder `c` mod `m` if and only if `m ∣ S*n` and `m ∣ A + S*u - c`,
provided the allowed domain contains two parameters distance `n` (`t0` and `t0+n`).
Necessity uses `t0` and `t0+n`; sufficiency uses that `S*(t-u)` is a multiple of `S*n`. -/
theorem owner_cylinder_iff {A S u n c m t0 : ℤ}
    (ht0 : t0 ≡ u [ZMOD n]) (ht1 : t0 + n ≡ u [ZMOD n]) :
    (∀ t : ℤ, t ≡ u [ZMOD n] → A + S * t ≡ c [ZMOD m]) ↔
      (m ∣ S * n ∧ m ∣ A + S * u - c) := by
  constructor
  · intro h
    have h0 := h t0 ht0
    have h1 := h (t0 + n) ht1
    have hu := h u (Int.ModEq.refl u)
    obtain ⟨q0, hq0⟩ := Int.modEq_iff_dvd.mp h0
    obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp h1
    obtain ⟨qu, hqu⟩ := Int.modEq_iff_dvd.mp hu
    constructor
    · refine ⟨q0 - q1, ?_⟩
      have e1 : S * n = (c - (A + S * t0)) - (c - (A + S * (t0 + n))) := by ring
      rw [e1, hq0, hq1]; ring
    · refine ⟨-qu, ?_⟩
      have e2 : A + S * u - c = -(c - (A + S * u)) := by ring
      rw [e2, hqu]; ring
  · rintro ⟨hSn, hAu⟩ t ht
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ht
    obtain ⟨qv, hqv⟩ := hSn
    obtain ⟨qa, hqa⟩ := hAu
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-qa + qv * k, ?_⟩
    have e3 : c - (A + S * t) = -(A + S * u - c) + S * (u - t) := by ring
    rw [e3, hqa, hk]
    have e4 : S * (n * k) = (S * n) * k := by ring
    rw [e4, hqv]; ring

/-- Smallest-chart algebra: with `u = 6 + 16*k`, the chart value
`V = 726 + 1728*k` is constantly `150` modulo `576`. -/
theorem smallest_chart_V (k : ℕ) : (726 + 1728 * k) % 576 = 150 := by
  have e : 726 + 1728 * k = 150 + 576 * (1 + 3 * k) := by ring
  rw [e, Nat.add_mul_mod_self_left]

end OwnerCylinderTest
