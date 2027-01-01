import Mathlib

/-!
Finite nearest-power gaps for `3^a` versus powers of two, `2 ≤ a < 119`.

These are the finite pieces of the Hpos/Hneg discharge: for fixed `a` the
worst `t` is the nearest power of two to `3^a`, i.e. `Nat.log2 (3^a)`
below and `Nat.log2 (3^a) + 1` above, so both statements reduce to a
finite exact check over `a`.  No logarithms or external bounds are used.
The excluded small cases are genuine counterexamples at the nearest
power (`a = 3, 5` above; `a = 2, 3, 4` below).
-/

namespace FiniteNearestPowerGaps

/-- Finite check, upper side: the gap at the first power of two above `3^a`. -/
theorem finite_upper :
    ∀ a < 119, 2 ≤ a → a ≠ 3 → a ≠ 5 →
      5 * 3 ^ a < 2 * 2 ^ a * (2 ^ (Nat.log2 (3 ^ a) + 1) - 3 ^ a) := by
  decide

/-- Finite check, lower side: the gap at the last power of two below `3^a`. -/
theorem finite_lower :
    ∀ a < 119, 2 ≤ a → a ≠ 2 → a ≠ 3 → a ≠ 4 →
      13 * 3 ^ a < 2 * 2 ^ a * (3 ^ a - 2 ^ Nat.log2 (3 ^ a)) := by
  decide

/-- Upper nearest-power gap: if `3^a < 2^t` then
`5 * 3^a < 2 * 2^a * (2^t - 3^a)`, for `2 ≤ a < 119`, `a ∉ {3, 5}`. -/
theorem upper_gap {a t : ℕ} (ha2 : 2 ≤ a) (ha : a < 119)
    (h3 : a ≠ 3) (h5 : a ≠ 5) (h : 3 ^ a < 2 ^ t) :
    5 * 3 ^ a < 2 * 2 ^ a * (2 ^ t - 3 ^ a) := by
  set L := Nat.log2 (3 ^ a) with hL
  have ht : L + 1 ≤ t :=
    (Nat.log2_lt (by positivity)).mpr h
  have hpow : 2 ^ (L + 1) ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by norm_num) ht
  calc 5 * 3 ^ a < 2 * 2 ^ a * (2 ^ (L + 1) - 3 ^ a) :=
        finite_upper a ha ha2 h3 h5
    _ ≤ 2 * 2 ^ a * (2 ^ t - 3 ^ a) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow _)

/-- Lower nearest-power gap: if `2^t < 3^a` then
`13 * 3^a < 2 * 2^a * (3^a - 2^t)`, for `2 ≤ a < 119`, `a ∉ {2, 3, 4}`. -/
theorem lower_gap {a t : ℕ} (ha2 : 2 ≤ a) (ha : a < 119)
    (h2 : a ≠ 2) (h3 : a ≠ 3) (h4 : a ≠ 4) (h : 2 ^ t < 3 ^ a) :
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
        finite_lower a ha ha2 h2 h3 h4
    _ ≤ 2 * 2 ^ a * (3 ^ a - 2 ^ t) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hpow _)

end FiniteNearestPowerGaps
