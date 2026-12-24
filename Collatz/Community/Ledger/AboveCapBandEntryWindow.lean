import Mathlib

namespace CollatzConjecture.AboveCapBandEntryWindow

/- Abstract above-cap band-entry window arithmetic and the
v3 residue classes mod 3^17.  L is an abstract real with
0.5849 < L < 0.5850 as an explicit hypothesis (the
identification L = log2(3) - 1 is not proved here);
cap := 15 + 16*L.  No alpha_f / mu claim is made or cited.
Consumer: a068 Below tail gap pricing. -/

/-- cap + 1 - 16L = 16 exactly, for cap = 15 + 16L. -/
theorem cap_identity (L : ℝ) : (15 + 16 * L) + 1 - 16 * L = 16 := by
  ring

/-- Master window bound: e ≥ cap, e2 = e + d - L*q, e2 < 16
forces L*q > 16*L + (d - 1). -/
theorem window_master {L e e2 d : ℝ} {q : ℕ}
    (he : 15 + 16 * L ≤ e) (he2 : e2 = e + d - L * q)
    (hlt : e2 < 16) : 16 * L + (d - 1) < L * q := by
  rw [he2] at hlt
  linarith

/-- d = 1: q ≥ 17. -/
theorem q_ge_17 {L e e2 : ℝ} {q : ℕ}
    (hL : 0 < L) (he : 15 + 16 * L ≤ e)
    (he2 : e2 = e + 1 - L * q) (hlt : e2 < 16) : 17 ≤ q := by
  have h := window_master he he2 hlt
  by_contra hq
  push Not at hq
  have hq16 : (q : ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ hq
  have hmul : L * q ≤ L * 16 :=
    mul_le_mul_of_nonneg_left hq16 hL.le
  linarith

/-- d = 2: q ≥ 18, using L < 0.5850. -/
theorem q_ge_18 {L e e2 : ℝ} {q : ℕ}
    (hL : 0 < L) (hL2 : L < 0.5850) (he : 15 + 16 * L ≤ e)
    (he2 : e2 = e + 2 - L * q) (hlt : e2 < 16) : 18 ≤ q := by
  have h := window_master he he2 hlt
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ hq
  have hmul : L * q ≤ L * 17 :=
    mul_le_mul_of_nonneg_left hq' hL.le
  nlinarith [hL, hL2, h, hmul]

/-- d = 3: q ≥ 20, using L < 0.5850. -/
theorem q_ge_20 {L e e2 : ℝ} {q : ℕ}
    (hL : 0 < L) (hL2 : L < 0.5850) (he : 15 + 16 * L ≤ e)
    (he2 : e2 = e + 3 - L * q) (hlt : e2 < 16) : 20 ≤ q := by
  have h := window_master he he2 hlt
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 19 := by exact_mod_cast Nat.le_of_lt_succ hq
  have hmul : L * q ≤ L * 19 :=
    mul_le_mul_of_nonneg_left hq' hL.le
  nlinarith [hL, hL2, h, hmul]

/-- d = 4: q ≥ 22, using L < 0.5850. -/
theorem q_ge_22 {L e e2 : ℝ} {q : ℕ}
    (hL : 0 < L) (hL2 : L < 0.5850) (he : 15 + 16 * L ≤ e)
    (he2 : e2 = e + 4 - L * q) (hlt : e2 < 16) : 22 ≤ q := by
  have h := window_master he he2 hlt
  by_contra hq
  push Not at hq
  have hq' : (q : ℝ) ≤ 21 := by exact_mod_cast Nat.le_of_lt_succ hq
  have hmul : L * q ≤ L * 21 :=
    mul_le_mul_of_nonneg_left hq' hL.le
  nlinarith [hL, hL2, h, hmul]

/-- Boundary: d = 1, q = 16 gives e2 ≥ 16. -/
theorem boundary_q16 {L e : ℝ} (he : 15 + 16 * L ≤ e) :
    16 ≤ e + 1 - L * 16 := by
  linarith

/-- Sliver lower bound, exact form: e2 ≥ cap + d - L*q. -/
theorem sliver {L e d : ℝ} {q : ℕ} (he : 15 + 16 * L ≤ e) :
    15 + 16 * L + d - L * q ≤ e + d - L * q := by
  linarith

/-- d = 1 slivers at printed precision, from L ≤ 0.585:
q = 17 gives e2 ≥ 15.415, q = 18 gives ≥ 14.830,
q = 19 gives ≥ 14.245.  Exact forms are cap + 1 - L*q. -/
theorem sliver17 {L e : ℝ} (hL2 : L ≤ 0.585)
    (he : 15 + 16 * L ≤ e) : 15.415 ≤ e + 1 - L * 17 := by
  linarith

theorem sliver18 {L e : ℝ} (hL2 : L ≤ 0.585)
    (he : 15 + 16 * L ≤ e) : 14.830 ≤ e + 1 - L * 18 := by
  linarith

theorem sliver19 {L e : ℝ} (hL2 : L ≤ 0.585)
    (he : 15 + 16 * L ≤ e) : 14.245 ≤ e + 1 - L * 19 := by
  linarith

/-- General residue-class step: if `a*r - b = m*c` and
`m` is coprime to `a`, then `m ∣ a*V - b` iff `V ≡ r`
modulo `m` (a single residue class). -/
theorem dvd_iff_modEq {m a b r c V : ℤ}
    (hcop : IsCoprime m a) (hr : a * r - b = m * c) :
    m ∣ a * V - b ↔ V ≡ r [ZMOD m] := by
  constructor
  · intro h
    have h1 : m ∣ a * (V - r) := by
      have h2 : a * (V - r) = (a * V - b) - (a * r - b) := by ring
      rw [h2, hr]
      exact dvd_sub h (dvd_mul_right m c)
    have h3 : m ∣ V - r := hcop.dvd_of_dvd_mul_left h1
    rw [Int.modEq_iff_dvd]
    have h4 : r - V = -(V - r) := by ring
    rw [h4]
    exact dvd_neg.mpr h3
  · intro h
    rw [Int.modEq_iff_dvd] at h
    have h1 : m ∣ a * (r - V) := dvd_mul_of_dvd_right h a
    have h2 : a * V - b = (a * r - b) - a * (r - V) := by ring
    rw [h2, hr]
    exact dvd_sub (dvd_mul_right m c) h1

/-- v3(2V-1) ≥ 17, i.e. 3^17 ∣ 2V-1, iff V lies in the
single residue class 64570082 mod 3^17 = 129140163. -/
theorem dvd_two_sub_one_iff (V : ℤ) :
    (129140163 : ℤ) ∣ 2 * V - 1 ↔
      V ≡ 64570082 [ZMOD 129140163] :=
  dvd_iff_modEq (m := 129140163) (a := 2) (b := 1)
    (r := 64570082) (c := 1)
    ⟨-1, 64570082, by norm_num⟩ (by norm_num)

/-- 3^17 ∣ 8V-7 iff V ≡ 48427562 (mod 3^17). -/
theorem dvd_eight_sub_seven_iff (V : ℤ) :
    (129140163 : ℤ) ∣ 8 * V - 7 ↔
      V ≡ 48427562 [ZMOD 129140163] :=
  dvd_iff_modEq (m := 129140163) (a := 8) (b := 7)
    (r := 48427562) (c := 3)
    ⟨-5, 80712602, by norm_num⟩ (by norm_num)

/-- 3^17 ∣ 8V-5 iff V ≡ 16142521 (mod 3^17). -/
theorem dvd_eight_sub_five_iff (V : ℤ) :
    (129140163 : ℤ) ∣ 8 * V - 5 ↔
      V ≡ 16142521 [ZMOD 129140163] :=
  dvd_iff_modEq (m := 129140163) (a := 8) (b := 5)
    (r := 16142521) (c := 1)
    ⟨-5, 80712602, by norm_num⟩ (by norm_num)

/-- 3^17 = 129140163, the modulus above. -/
theorem three_pow_17 : (3 : ℤ) ^ 17 = 129140163 := by norm_num

end CollatzConjecture.AboveCapBandEntryWindow
