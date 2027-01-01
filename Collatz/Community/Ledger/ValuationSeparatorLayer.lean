import Mathlib.Tactic

namespace CollatzConjecture.ValuationSeparator

/-- 3-adic layer at least `k`, stated as exact divisibility of the offset
    from a centre.  This avoids any unproved identification with a specific
    orbit or twist map. -/
def LayerAtLeast (k x c : ℕ) : Prop := 3 ^ k ∣ x + c ∨ 3 ^ k ∣ x - c

/-- Offset form used below: layer at least `k` for a plain offset `d`. -/
def OffsetLayer (k d : ℕ) : Prop := 3 ^ k ∣ d

theorem offsetLayer_three_iff {d : ℕ} : OffsetLayer 3 d ↔ 27 ∣ d := by
  norm_num [OffsetLayer]

theorem offsetLayer_mono {k l d : ℕ} (hkl : k ≤ l) (h : OffsetLayer l d) :
    OffsetLayer k d := by
  obtain ⟨m, hm⟩ := h
  refine ⟨3 ^ (l - k) * m, ?_⟩
  rw [hm]
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

theorem mod_eq_zero_of_offsetLayer_three {d : ℕ} (h : OffsetLayer 3 d) :
    d % 27 = 0 ∧ d % 9 = 0 ∧ d % 3 = 0 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp [hm, OffsetLayer] <;> omega

/-- Centre congruence: if the offset `x - c` (with `c ≤ x`) has layer at
    least 3, then `x` and `c` agree mod 27, hence mod 9 and mod 3.  This is
    the exact content of "3-adic distance to centre at most one layer unit
    while twist layer at least 3" at the congruence level. -/
theorem centre_congr_of_layer_three {x c : ℕ} (hc : c ≤ x)
    (h : OffsetLayer 3 (x - c)) :
    x % 27 = c % 27 ∧ x % 9 = c % 9 ∧ x % 3 = c % 3 := by
  obtain ⟨m, hm⟩ := h
  have hx : x = c + 27 * m := by
    norm_num at hm
    omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [hx] <;> omega

/-- Converse at the congruence level: agreement mod 27 gives layer at
    least 3 for the offset. -/
theorem layer_three_of_centre_congr {x c : ℕ} (hc : c ≤ x)
    (h : x % 27 = c % 27) : OffsetLayer 3 (x - c) := by
  refine ⟨(x - c) / 27, ?_⟩
  show x - c = 3 ^ 3 * ((x - c) / 27)
  omega

/-- Separator: layer at least 3 separates from every residue class mod 27
    other than the centre class. -/
theorem separator {x c r : ℕ} (hc : c ≤ x) (h : OffsetLayer 3 (x - c))
    (hr : r < 27) (hne : r ≠ c % 27) : x % 27 ≠ r := by
  have h1 := (centre_congr_of_layer_three hc h).1
  omega

/-- Multiplying an offset by a unit mod 3 preserves layer at least 3 in the
    forward direction needed for twist steps: if `27 ∣ d` then `27 ∣ a * d`
    for every `a`, and if additionally `a % 3 ≠ 0` the converse holds. -/
theorem layer_three_mul {a d : ℕ} (h : OffsetLayer 3 d) :
    OffsetLayer 3 (a * d) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨a * m, by rw [hm]; ring⟩

theorem layer_three_of_mul_of_unit {a d : ℕ} (ha : a % 3 ≠ 0)
    (h : OffsetLayer 3 (a * d)) : OffsetLayer 3 d := by
  obtain ⟨m, hm⟩ := h
  norm_num at hm
  have h27 : (27 : ℕ) ∣ a * d := by omega
  have hcop : Nat.Coprime 27 a := by
    have h3a : Nat.Coprime 3 a :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
    exact Nat.Coprime.pow_left 3 h3a
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop h27

end CollatzConjecture.ValuationSeparator
