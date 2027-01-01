import Mathlib

/-!
# Size of the halving clock in the unbounded family (n-4ee0ace044 §4, `r < h`)

`r` is least with `18·196609·3^h ≤ 2^(h+r)`, so `2^(h+r) < 2·18·196609·3^h`.
From `3^5 < 2^8` one gets `r < 30 + 3⌊h/5⌋ - (h mod 5)`, hence `r < h` once `h ≥ 75`
(the family uses `h ≥ 230`). This discharges the hypothesis `r < h` of
`UnequalClockRigidity.rigidity`.
-/

namespace CollatzConjecture.UnequalClockSize

theorem three_pow_le (h : ℕ) : 3 ^ h ≤ 81 * 2 ^ (8 * (h / 5)) := by
  have hs : h % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have e : 3 ^ h = 3 ^ (h % 5) * 243 ^ (h / 5) := by
    conv_lhs => rw [← Nat.mod_add_div h 5]
    rw [pow_add, pow_mul]; norm_num
  have h1 : 3 ^ (h % 5) ≤ 81 := by
    calc 3 ^ (h % 5) ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 81 := by norm_num
  have h2 : 243 ^ (h / 5) ≤ 2 ^ (8 * (h / 5)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  rw [e]; exact Nat.mul_le_mul h1 h2

theorem clock_bound {h r : ℕ} (hmin : 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h)) :
    h + r < 30 + 8 * (h / 5) := by
  have h1 := three_pow_le h
  have h2 : 2 ^ (h + r) < 2 ^ (30 + 8 * (h / 5)) := by
    calc 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) := hmin
      _ ≤ 2 * (18 * 196609 * (81 * 2 ^ (8 * (h / 5)))) := by gcongr
      _ < 2 ^ 30 * 2 ^ (8 * (h / 5)) := by
          have : 0 < 2 ^ (8 * (h / 5)) := by positivity
          nlinarith
      _ = 2 ^ (30 + 8 * (h / 5)) := by rw [pow_add]
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- **`r < h`** for the least clock `r`, whenever `h ≥ 75`. -/
theorem r_lt_h {h r : ℕ} (hh : 75 ≤ h) (hmin : 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h)) :
    r < h := by
  have := clock_bound hmin
  omega

/-- The least clock exists and satisfies both conditions used downstream. -/
theorem least_clock (h : ℕ) (hh : 75 ≤ h) :
    ∃ r, 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) ∧ 2 ^ (h + r) < 2 * (18 * 196609 * 3 ^ h) ∧ r < h := by
  have hex : ∃ r, 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r) :=
    ⟨h + 22, by
      have h1 : 3 ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
      have e : 2 ^ (h + (h + 22)) = 2 ^ 22 * 4 ^ h := by
        rw [show h + (h + 22) = 22 + 2 * h by omega, pow_add, pow_mul]; norm_num
      rw [e]
      calc 18 * 196609 * 3 ^ h ≤ 2 ^ 22 * 3 ^ h := by gcongr; norm_num
        _ ≤ 2 ^ 22 * 4 ^ h := by gcongr⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, add_zero]
      have : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
      have : 0 < 3 ^ h := by positivity
      omega
    · have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push_neg at hlt
      have e : h + Nat.find hex = (h + (Nat.find hex - 1)) + 1 := by omega
      rw [e, pow_succ]
      omega
  · exact r_lt_h hh (by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, add_zero]
        have : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
        have : 0 < 3 ^ h := by positivity
        omega
      · have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        push_neg at hlt
        have e : h + Nat.find hex = (h + (Nat.find hex - 1)) + 1 := by omega
        rw [e, pow_succ]
        omega)

end CollatzConjecture.UnequalClockSize
