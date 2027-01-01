import Mathlib

/-!
# Post-crest intercept telescoping and the dyadic depth bound

Part lean-d164697454c2, pieces of kelvinleung's note n-635a4b54fd.

A buyer parity word after the second crest is `w : ℕ → Bool` (`true` = odd step).  The affine
intercept starts at `J 0 = -1` and evolves by `J ↦ J` (even) and `J ↦ 3J + 2^t` (odd step at
depth `t`); `o t` counts odd steps among the first `t`, and `Z t = 2^t / 3^(o t)`.

* `tele_odd` : `J E / 3^(o E) = -1 + (1/3) Σ_{odd step starts t < E} Z t`.
* `tele_Z` : `Z E = 1 + Σ_{even} Z t - (1/3) Σ_{odd} Z t`.
* `tele_even` : `J E / 3^(o E) = -Z E + Σ_{even step starts t < E} Z t`.
* `depth_pos` : `2^a / 3^m < 1` forces `m ≥ 1` (no automatic contact).
* `dyadic_endgame` : with physical first coordinates `f_c = 2^h_c w_c`, `f_B = 2^h_B w_B`,
  `3 ∤ f_B`, `m ≥ 1`, and `|f_c - (2^a/3^m) f_B| < R`, we get `2^min(h_c, h_B+a) < 3^m R`.
* `deep_sites` : with `h_c, h_B ≥ 78`, `0 ≤ A < 1`, `E ≤ 2^30` and the depth bound
  `2^μ < 3^m (1 + (27/320) A E)`, `μ ≥ 78`, we get `m ≥ 33`.

Not here: the price identity for `D = f_c - A f_B`, the affordability argument `A < 1`, the
safe-slope bound `D < 1 + (27/320) A E`, and the `4m(m+1)` class count.
-/

namespace CollatzConjecture.PostCrestIntercept

variable (w : ℕ → Bool)

def o : ℕ → ℕ
  | 0 => 0
  | t+1 => o t + (if w t then 1 else 0)

def J : ℕ → ℚ
  | 0 => -1
  | t+1 => if w t then 3 * J t + 2^t else J t

def Z (t : ℕ) : ℚ := 2^t / 3^(o w t)

def sOdd : ℕ → ℚ
  | 0 => 0
  | t+1 => sOdd t + (if w t then Z w t else 0)

def sEven : ℕ → ℚ
  | 0 => 0
  | t+1 => sEven t + (if w t then 0 else Z w t)

theorem tele_odd : ∀ E, J w E / 3^(o w E) = -1 + sOdd w E / 3 := by
  intro E
  induction E with
  | zero => simp [J, o, sOdd]
  | succ t ih =>
    cases hw : w t with
    | true =>
      have hJ : J w (t+1) = 3 * J w t + 2^t := by simp [J, hw]
      have ho : o w (t+1) = o w t + 1 := by simp [o, hw]
      have hs : sOdd w (t+1) = sOdd w t + Z w t := by simp [sOdd, hw]
      rw [hJ, ho, hs, Z]
      have hs' : sOdd w t = 3 * (J w t / 3^(o w t) + 1) := by linarith
      rw [hs']
      ring
    | false =>
      have hJ : J w (t+1) = J w t := by simp [J, hw]
      have ho : o w (t+1) = o w t := by simp [o, hw]
      have hs : sOdd w (t+1) = sOdd w t := by simp [sOdd, hw]
      rw [hJ, ho, hs]
      exact ih

theorem tele_Z : ∀ E, Z w E = 1 + sEven w E - sOdd w E / 3 := by
  intro E
  induction E with
  | zero => simp [Z, o, sEven, sOdd]
  | succ t ih =>
    have hpos : (0:ℚ) < 3^(o w t) := by positivity
    cases hw : w t with
    | true =>
      have ho : o w (t+1) = o w t + 1 := by simp [o, hw]
      have hz : Z w (t+1) = Z w t * (2/3) := by
        rw [Z, Z, ho, pow_succ, pow_succ]
        ring
      have he : sEven w (t+1) = sEven w t := by simp [sEven, hw]
      have hs : sOdd w (t+1) = sOdd w t + Z w t := by simp [sOdd, hw]
      rw [hz, he, hs]
      linarith
    | false =>
      have ho : o w (t+1) = o w t := by simp [o, hw]
      have hz : Z w (t+1) = Z w t * 2 := by
        rw [Z, Z, ho, pow_succ]
        ring
      have he : sEven w (t+1) = sEven w t + Z w t := by simp [sEven, hw]
      have hs : sOdd w (t+1) = sOdd w t := by simp [sOdd, hw]
      rw [hz, he, hs]
      linarith

theorem tele_even (E : ℕ) : J w E / 3^(o w E) = -Z w E + sEven w E := by
  have h1 := tele_odd w E
  have h2 := tele_Z w E
  linarith

theorem depth_pos (a m : ℕ) (hA : (2:ℚ)^a / 3^m < 1) : 1 ≤ m := by
  by_contra h
  have hm : m = 0 := by omega
  subst hm
  have : (1:ℚ) ≤ 2^a := by exact_mod_cast Nat.one_le_two_pow
  rw [pow_zero, div_one] at hA
  linarith

theorem dyadic_endgame (m a hc hB : ℕ) (wc wB : ℤ) (hm : 1 ≤ m)
    (hunit : ¬ (3:ℤ) ∣ 2^hB * wB) (R : ℚ)
    (hD : |((2:ℚ)^hc * wc) - (2:ℚ)^a / 3^m * ((2:ℚ)^hB * wB)| < R) :
    (2:ℚ)^(min hc (hB + a)) < 3^m * R := by
  set N : ℤ := 3^m * (2^hc * wc) - 2^a * (2^hB * wB) with hN
  have hN0 : N ≠ 0 := by
    intro h0
    have e : (3:ℤ)^m * (2^hc * wc) = 2^a * (2^hB * wB) := by rw [hN] at h0; linarith
    have h3 : (3:ℤ) ∣ 2^a * (2^hB * wB) := by
      rw [← e]
      exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · have := Int.prime_three.dvd_of_dvd_pow h
      norm_num at this
    · exact hunit h
  have hdvd : (2:ℤ)^(min hc (hB + a)) ∣ N := by
    rw [hN]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _) _
    · have : (2:ℤ)^a * (2^hB * wB) = 2^(hB + a) * wB := by ring
      rw [this]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_right _ _)) _
  have hle : (2:ℤ)^(min hc (hB + a)) ≤ |N| :=
    Int.le_of_dvd (abs_pos.mpr hN0) ((dvd_abs _ _).mpr hdvd)
  have hcast : ((N:ℤ):ℚ) = 3^m * (((2:ℚ)^hc * wc) - (2:ℚ)^a / 3^m * ((2:ℚ)^hB * wB)) := by
    rw [hN]
    push_cast
    first | (field_simp; ring) | field_simp
  have hle' : (2:ℚ)^(min hc (hB + a)) ≤ |((N:ℤ):ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hle
  rw [hcast, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 3^m)] at hle'
  have h3 : (0:ℚ) < 3^m := by positivity
  calc (2:ℚ)^(min hc (hB + a)) ≤ 3^m * |((2:ℚ)^hc * wc) - (2:ℚ)^a / 3^m * ((2:ℚ)^hB * wB)| :=
        hle'
    _ < 3^m * R := by gcongr

theorem numeric : (3:ℚ)^32 * (1 + 27/320 * 2^30) < 2^78 := by norm_num

theorem deep_sites (m μ E : ℕ) (A : ℚ) (hμ : 78 ≤ μ) (hA0 : 0 ≤ A) (hA : A < 1)
    (hE : E ≤ 2^30) (hb : (2:ℚ)^μ < 3^m * (1 + 27/320 * A * E)) : 33 ≤ m := by
  by_contra h
  have hm : m ≤ 32 := by omega
  have h3 : (3:ℚ)^m ≤ 3^32 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
  have h2 : (2:ℚ)^78 ≤ 2^μ := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hμ
  have hE' : (E:ℚ) ≤ 2^30 := by exact_mod_cast hE
  have hE0 : (0:ℚ) ≤ E := by positivity
  have hAE : A * E ≤ 2^30 := by nlinarith
  have hX : 1 + 27/320 * A * E ≤ 1 + 27/320 * 2^30 := by nlinarith
  have hAE0 : 0 ≤ A * E := mul_nonneg hA0 hE0
  have hX0 : (0:ℚ) ≤ 1 + 27/320 * A * E := by linarith
  have : (3:ℚ)^m * (1 + 27/320 * A * E) ≤ 3^32 * (1 + 27/320 * 2^30) :=
    mul_le_mul h3 hX hX0 (by positivity)
  have := numeric
  linarith

#print axioms tele_odd
#print axioms tele_even
#print axioms dyadic_endgame
#print axioms deep_sites

end CollatzConjecture.PostCrestIntercept
