import Mathlib
import Collatz.Community.Ledger.FiniteNearestPowerGaps
import Collatz.Community.Ledger.LagariasIntegerTail

/-!
Lagarias join: finite extension `119 ≤ a < 126` of the nearest-power gaps,
joined with the landed finite range `a < 119`
(`FiniteNearestPowerGaps`) and the landed tail `a ≥ 126`
(`LagariasIntegerTail`) to give Hpos/Hneg for all `a ≥ 2`, conditional
only on the explicit measure integer hypotheses stated in the theorems.
The measure hypotheses are not proved here.  No logarithms are used.
-/

namespace LagariasJoin

/-- Finite check, upper side, `119 ≤ a < 126`: gap at the first power of
two above `3^a`. -/
theorem finite_upper_119 :
    ∀ a < 126, 119 ≤ a →
      5 * 3 ^ a < 2 * 2 ^ a * (2 ^ (Nat.log2 (3 ^ a) + 1) - 3 ^ a) := by
  decide

/-- Finite check, lower side, `119 ≤ a < 126`: gap at the last power of
two below `3^a`. -/
theorem finite_lower_119 :
    ∀ a < 126, 119 ≤ a →
      13 * 3 ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ Nat.log2 (3 ^ a)) := by
  decide

/-- Upper nearest-power gap for `119 ≤ a < 126`. -/
theorem upper_gap_119 {a t : ℕ} (ha119 : 119 ≤ a) (ha : a < 126)
    (h : 3 ^ a < 2 ^ t) :
    5 * 3 ^ a < 2 * 2 ^ a * (2 ^ t - 3 ^ a) := by
  set L := Nat.log2 (3 ^ a) with hL
  have ht : L + 1 ≤ t :=
    (Nat.log2_lt (by positivity)).mpr h
  have hpow : 2 ^ (L + 1) ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by norm_num) ht
  calc 5 * 3 ^ a < 2 * 2 ^ a * (2 ^ (L + 1) - 3 ^ a) :=
        finite_upper_119 a ha ha119
    _ ≤ 2 * 2 ^ a * (2 ^ t - 3 ^ a) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow _)

/-- Lower nearest-power gap for `119 ≤ a < 126`. -/
theorem lower_gap_119 {a t : ℕ} (ha119 : 119 ≤ a) (ha : a < 126)
    (h : 2 ^ t < 3 ^ a) :
    13 * 3 ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ t) := by
  set L := Nat.log2 (3 ^ a) with hL
  have hlt : 3 ^ a < 2 ^ (L + 1) :=
    (Nat.log2_lt (by positivity)).mp (Nat.lt_succ_self L)
  have ht : t ≤ L := by
    by_contra hc
    push_neg at hc
    have hpow : 2 ^ (L + 1) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hpow : 2 ^ t ≤ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) ht
  calc 13 * 3 ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ L) :=
        finite_lower_119 a ha ha119
    _ ≤ 2 * 2 ^ a * (3 ^ a - 2 ^ t) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hpow _)

/-- Hpos for all `a ≥ 2`, `a ∉ {3, 5}`, conditional only on the measure
integer hypothesis for `a ≥ 126`:
`3^a < 19660800 * a^14 * (2^t - 3^a)` whenever `3^a < 2^t`. -/
theorem hpos
    (hmeas : ∀ a t : ℕ, 126 ≤ a → 3 ^ a < 2 ^ t →
      3 ^ a < 19660800 * a ^ 14 * (2 ^ t - 3 ^ a))
    {a t : ℕ} (ha2 : 2 ≤ a) (h3 : a ≠ 3) (h5 : a ≠ 5)
    (h : 3 ^ a < 2 ^ t) :
    416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by
  by_cases h126 : 126 ≤ a
  · exact LagariasIntegerTail.hpos_of_tail h126
      (LagariasIntegerTail.gap_pos h126 (by omega) (hmeas a t h126 h))
  · push_neg at h126
    by_cases h119 : a < 119
    · exact LagariasIntegerTail.hpos_of_finite ha2 h126 h3 h5
        (FiniteNearestPowerGaps.upper_gap ha2 h119 h3 h5 h)
    · push_neg at h119
      exact LagariasIntegerTail.hpos_of_finite ha2 h126 h3 h5
        (upper_gap_119 h119 h126 h)

/-- Hneg for all `a ≥ 2`, `a ∉ {2, 3, 4}`, conditional only on the measure
integer hypothesis for `a ≥ 126`:
`3^a < 2 * 19660800 * a^14 * (3^a - 2^t)` whenever `2^t < 3^a`. -/
theorem hneg
    (hmeas : ∀ a t : ℕ, 126 ≤ a → 2 ^ t < 3 ^ a →
      3 ^ a < 2 * 19660800 * a ^ 14 * (3 ^ a - 2 ^ t))
    {a t : ℕ} (ha2 : 2 ≤ a) (h2 : a ≠ 2) (h3 : a ≠ 3) (h4 : a ≠ 4)
    (h : 2 ^ t < 3 ^ a) :
    272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by
  by_cases h126 : 126 ≤ a
  · exact LagariasIntegerTail.hneg_of_gap
      (LagariasIntegerTail.gap_neg h126 (by omega) (hmeas a t h126 h))
  · push_neg at h126
    by_cases h119 : a < 119
    · exact LagariasIntegerTail.hneg_of_gap
        (FiniteNearestPowerGaps.lower_gap ha2 h119 h2 h3 h4 h)
    · push_neg at h119
      exact LagariasIntegerTail.hneg_of_gap
        (lower_gap_119 h119 h126 h)

end LagariasJoin
