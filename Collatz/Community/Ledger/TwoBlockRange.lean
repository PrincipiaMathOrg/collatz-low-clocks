import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.MerleTwoLogBound
import Collatz.Community.Ledger.OnesThenTwos
import Collatz.Community.Ledger.TwoBlockWords

/-!
# Integral roots of `u^a v^b`: an explicit finite range below length `2^334`

Let `u`, `v` be exponent words with `2^(sum u) < 3^|u|`, `E = crossTerm u v ≠ 0`, `a ≥ 1`,
`w = u^a v^b` with positive denominator and integral root, and `|w| < 2^334`.  Then

* `3^(b |v|) < 10^101 * |E|`   and   `2^(a sum u) < 2 * 10^101 * |E|`.

Proof: `TwoBlockWords.dvd_of_integral` gives `D ≤ (Y - X) |E|` and `D ≤ (Z - T) |E|` with
`X = 2^(a sum u)`, `Y = 3^(a |u|)`, `Z = 2^(b sum v)`, `T = 3^(b |v|)`, `D = X Z - Y T`.  Hence
the linear form `L = (sum w) log 2 - |w| log 3 > 0` satisfies `L < |E| / T` and, if `X > |E|`,
`L < |E| / (X - |E|)`; the ledger bound `L ≥ 10^(-101)` (`Logs23.bridge_gap_thm`,
`Logs23.bridge_value_thm`) finishes.

So for a fixed pair of blocks only finitely many `(a, b)` remain, and they can be listed.  Nothing
is claimed for `|w| ≥ 2^334`, and nothing for words that are not of the form `u^a v^b`.
-/

namespace CollatzConjecture
namespace TwoBlockRange

open List TwoBlockWords

/-- The real-number core. -/
theorem core (s k : ℕ) (x y z t e Mr : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (he : 1 ≤ e) (hM : 1 ≤ Mr) (hS : (2 : ℝ) ^ s = x * z) (hK : (3 : ℝ) ^ k = y * t)
    (R2 : x * z - y * t ≤ (y - x) * e) (R3 : x * z - y * t ≤ (z - t) * e)
    (hlow : Mr⁻¹ ≤ (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    t < Mr * e ∧ x < 2 * Mr * e := by
  have hepos : 0 < e := by linarith
  have hMpos : 0 < Mr := by linarith
  have hMinv : Mr⁻¹ * Mr = 1 := inv_mul_cancel₀ hMpos.ne'
  have hxe : 0 < x * e := mul_pos hx hepos
  have hte : 0 < t * e := mul_pos ht hepos
  have hMe : e ≤ Mr * e := le_mul_of_one_le_left hepos.le hM
  constructor
  · have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have hΛ : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < e * t⁻¹ := by
      apply OnesThenTwos.lam_lt_of s k (e * t⁻¹) (mul_pos hepos (inv_pos.mpr ht)).le
      have e1 : (3 : ℝ) ^ k * (1 + e * t⁻¹) = y * t + y * e := by
        rw [hK]; linear_combination (y * e) * htinv
      rw [e1, hS]
      linarith
    have h : Mr⁻¹ < e * t⁻¹ := lt_of_le_of_lt hlow hΛ
    have h' := mul_lt_mul_of_pos_right h (mul_pos hMpos ht)
    have e1 : Mr⁻¹ * (Mr * t) = t := by linear_combination t * hMinv
    have e2 : e * t⁻¹ * (Mr * t) = Mr * e := by linear_combination (Mr * e) * htinv
    rw [e1, e2] at h'
    exact h'
  · rcases le_or_gt x e with hxle | hxgt
    · linarith
    · obtain ⟨g, hg⟩ : ∃ g : ℝ, g = x - e := ⟨_, rfl⟩
      have hgpos : 0 < g := by linarith
      have hginv : g * g⁻¹ = 1 := mul_inv_cancel₀ hgpos.ne'
      have hgz : g * z = x * z - e * z := by rw [hg]; ring
      have h5 : g * z < y * t := by linarith
      have hpos2 : 0 < e * g⁻¹ := mul_pos hepos (inv_pos.mpr hgpos)
      have h6 : g * z * (e * g⁻¹) < y * t * (e * g⁻¹) := mul_lt_mul_of_pos_right h5 hpos2
      have h7 : g * z * (e * g⁻¹) = e * z := by linear_combination (e * z) * hginv
      have hΛ : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < e * g⁻¹ := by
        apply OnesThenTwos.lam_lt_of s k (e * g⁻¹) hpos2.le
        have e8 : (3 : ℝ) ^ k * (1 + e * g⁻¹) = y * t + y * t * (e * g⁻¹) := by
          rw [hK]; ring
        rw [e8, hS]
        linarith
      have h : Mr⁻¹ < e * g⁻¹ := lt_of_le_of_lt hlow hΛ
      have h' := mul_lt_mul_of_pos_right h (mul_pos hMpos hgpos)
      have e1 : Mr⁻¹ * (Mr * g) = g := by linear_combination g * hMinv
      have e2 : e * g⁻¹ * (Mr * g) = Mr * e := by linear_combination (Mr * e) * hginv
      rw [e1, e2] at h'
      linarith

/-- Integral roots of `u^a v^b` below length `2^334` only occur in an explicit finite range. -/
theorem range_of_integral (u v : List ℕ) (a b : ℕ) (ha : 0 < a)
    (hu : 2 ^ u.sum < 3 ^ u.length) (hE : crossTerm u v ≠ 0)
    (hd : 0 < cycleDenominator (blockPow u a ++ blockPow v b))
    (hden : (cycleRoot (blockPow u a ++ blockPow v b)).den = 1)
    (hlen : (blockPow u a ++ blockPow v b).length < 2 ^ 334) :
    ((3 : ℤ) ^ v.length) ^ b < 10 ^ 101 * |crossTerm u v| ∧
      ((2 : ℤ) ^ u.sum) ^ a < 2 * 10 ^ 101 * |crossTerm u v| := by
  obtain ⟨h1, h2⟩ := dvd_of_integral u v a b hd hden
  have hk0 : 0 < (blockPow u a ++ blockPow v b).length := by
    rcases Nat.eq_zero_or_pos (blockPow u a ++ blockPow v b).length with h0 | h0
    · have hnil := List.eq_nil_of_length_eq_zero h0
      rw [hnil] at hd
      simp [cycleDenominator] at hd
    · exact h0
  have hq : 2 ^ 334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
  obtain ⟨s, hs⟩ : ∃ s, s = (blockPow u a ++ blockPow v b).sum := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (blockPow u a ++ blockPow v b).length := ⟨_, rfl⟩
  rw [← hk] at hk0 hlen
  have hg := Logs23.bridge_gap_thm k (s : ℤ) hk0 (lt_of_lt_of_le hlen hq)
  have hv := Logs23.bridge_value_thm
  have hlow : (1 : ℝ) / 10 ^ 101 ≤ |((s : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
    le_trans hv hg
  rw [Int.cast_natCast] at hlow
  -- the literal `10^101` goes behind a variable
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 10 ^ 101 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; norm_num
  have hEM : (10 : ℝ) ^ 101 = (M : ℝ) := by rw [hM]; norm_num
  rw [hEM, one_div] at hlow
  rw [← hM]
  clear hg hv hq hM hEM
  -- the four powers
  have hXY0 : ((2 : ℤ) ^ u.sum) ^ a < (3 ^ u.length) ^ a := by
    have h23 : (2 : ℤ) ^ u.sum < 3 ^ u.length := by exact_mod_cast hu
    exact pow_lt_pow_left₀ h23 (by positivity) ha.ne'
  rw [cycleDenominator_two_blocks] at hd h1 h2
  have hS' : (2 : ℤ) ^ s = (2 ^ u.sum) ^ a * (2 ^ v.sum) ^ b := by
    rw [hs, sum_append, sum_blockPow, sum_blockPow, pow_add, pow_mul' (2 : ℤ) a u.sum,
      pow_mul' (2 : ℤ) b v.sum]
  have hK' : (3 : ℤ) ^ k = (3 ^ u.length) ^ a * (3 ^ v.length) ^ b := by
    rw [hk, length_append, length_blockPow, length_blockPow, pow_add,
      pow_mul' (3 : ℤ) a u.length, pow_mul' (3 : ℤ) b v.length]
  have hXpos0 : (0 : ℤ) < (2 ^ u.sum) ^ a := by positivity
  have hYpos0 : (0 : ℤ) < (3 ^ u.length) ^ a := by positivity
  have hZpos0 : (0 : ℤ) < (2 ^ v.sum) ^ b := by positivity
  have hTpos0 : (0 : ℤ) < (3 ^ v.length) ^ b := by positivity
  generalize ((2 : ℤ) ^ u.sum) ^ a = X at *
  generalize ((3 : ℤ) ^ u.length) ^ a = Y at *
  generalize ((2 : ℤ) ^ v.sum) ^ b = Z at *
  generalize ((3 : ℤ) ^ v.length) ^ b = T at *
  generalize crossTerm u v = E at *
  have hZT : T < Z := by
    by_contra hc
    rw [not_lt] at hc
    have h3 : X * Z ≤ X * T := mul_le_mul_of_nonneg_left hc hXpos0.le
    have h4 : X * T < Y * T := mul_lt_mul_of_pos_right hXY0 hTpos0
    linarith
  have hEabs : (1 : ℤ) ≤ |E| := Int.one_le_abs hE
  have I2 : X * Z - Y * T ≤ (Y - X) * |E| := by
    have hne : (X - Y) * E ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hXY0.ne) hE
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h1)
    rw [abs_mul, abs_of_neg (sub_neg.mpr hXY0)] at hle
    linarith
  have I3 : X * Z - Y * T ≤ (Z - T) * |E| := by
    have hne : (Z - T) * E ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hZT.ne') hE
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h2)
    rw [abs_mul, abs_of_pos (sub_pos.mpr hZT)] at hle
    exact hle
  -- to the reals
  have hS : (2 : ℝ) ^ s = (X : ℝ) * Z := by exact_mod_cast hS'
  have hK : (3 : ℝ) ^ k = (Y : ℝ) * T := by exact_mod_cast hK'
  have R2 : (X : ℝ) * Z - Y * T ≤ (Y - X) * |(E : ℝ)| := by exact_mod_cast I2
  have R3 : (X : ℝ) * Z - Y * T ≤ (Z - T) * |(E : ℝ)| := by exact_mod_cast I3
  have he1 : (1 : ℝ) ≤ |(E : ℝ)| := by exact_mod_cast hEabs
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have r1 : (3 : ℝ) ^ k < 2 ^ s := by
    rw [hS, hK]
    have : Y * T < X * Z := by linarith
    exact_mod_cast this
  have hpos : 0 < (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) r1
    rw [Real.log_pow, Real.log_pow] at h
    linarith
  rw [abs_of_pos hpos] at hlow
  obtain ⟨c1, c2⟩ := core s k X Y Z T |(E : ℝ)| M (by exact_mod_cast hXpos0)
    (by exact_mod_cast hYpos0) (by exact_mod_cast hZpos0) (by exact_mod_cast hTpos0)
    he1 hMr hS hK R2 R3 hlow
  constructor
  · exact_mod_cast c1
  · exact_mod_cast c2

#print axioms core
#print axioms range_of_integral

end TwoBlockRange
end CollatzConjecture
