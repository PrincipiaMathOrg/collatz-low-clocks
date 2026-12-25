import Mathlib

/- [lean-e] lean-35514376d44f PREP do-not-submit until afa2 chain
slot frees and part taken: sibling opposite closure under
Hpos/Hneg + d<=P (Hopp redundant), nat-abstraction form
(E+3^a=2^t, u=-w; D+2^t=3^a). Abstract only; Step/S bridge
NOT established. Collatz not proved. -/

namespace CollatzConjecture.SiblingOppClosure

def wplus (P : ℕ) : ℕ := (19 * 2 ^ (P - 3) + 229) / 13

def wminus (P : ℕ) : ℕ := (5 * 2 ^ (P - 2) + 55) / 17

theorem two_pow_P_eq_four {P : ℕ} (hP : 8 ≤ P) :
    2 ^ P = 4 * 2 ^ (P - 2) := by
  conv_lhs => rw [show P = (P - 2) + 2 by omega]
  rw [pow_add]; ring

theorem two_pow_P_eq_eight {P : ℕ} (hP : 8 ≤ P) :
    2 ^ P = 8 * 2 ^ (P - 3) := by
  conv_lhs => rw [show P = (P - 3) + 3 by omega]
  rw [pow_add]; ring

theorem wminus_ge {P : ℕ} (hP : 8 ≤ P) : 22 ≤ wminus P := by
  have hpow : 2 ^ 6 ≤ 2 ^ (P - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  unfold wminus
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 17)]
  norm_num at hpow ⊢; omega

theorem wplus_ge {P : ℕ} (hP : 8 ≤ P) : 64 ≤ wplus P := by
  have hpow : 2 ^ 5 ≤ 2 ^ (P - 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  unfold wplus
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 13)]
  norm_num at hpow ⊢; omega

theorem five_two_pow_lt {P u : ℕ} (hP : 8 ≤ P) (hu : wminus P < u) :
    5 * 2 ^ P < 68 * u := by
  have hP2 := two_pow_P_eq_four hP
  unfold wminus at hu
  omega

theorem nineteen_two_pow_lt {P w : ℕ} (hP : 8 ≤ P) (hw : wplus P < w) :
    19 * 2 ^ P < 104 * w := by
  have hP3 := two_pow_P_eq_eight hP
  unfold wplus at hw
  omega

theorem growth (k : ℕ) : 2223 * 2 ^ (k + 6) ≤ 416 * 3 ^ (k + 6) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 6 = (k + 6) + 1 by omega, pow_succ, pow_succ]
    calc 2223 * (2 ^ (k + 6) * 2) = 2 * (2223 * 2 ^ (k + 6)) := by ring
      _ ≤ 2 * (416 * 3 ^ (k + 6)) := Nat.mul_le_mul (le_refl 2) ih
      _ ≤ 3 * (416 * 3 ^ (k + 6)) :=
          Nat.mul_le_mul (by norm_num) (le_refl _)
      _ = 416 * (3 ^ (k + 6) * 3) := by ring

theorem opp_E_impossible {P h d a t E u : ℕ}
    (hP : 8 ≤ P) (ha : a = h + 2 + d) (hdP : d ≤ P)
    (hEpos : 0 < E) (hE : E + 3 ^ a = 2 ^ t)
    (hu : wminus P < u) (hprod : E * u < 2 ^ d)
    (Hpos : ∀ a t : ℕ, a ≠ 3 → a ≠ 5 → 3 ^ a < 2 ^ t →
      416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a) : False := by
  have h2d : 2 ^ d ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hdP
  have h68 := five_two_pow_lt hP hu
  have hE13 : E ≤ 13 := by
    by_contra hgt
    push_neg at hgt
    have h14 : 14 * u ≤ E * u :=
      Nat.mul_le_mul (by omega : 14 ≤ E) (le_refl u)
    omega
  by_cases ha6 : 6 ≤ a
  · have hsub : 2 ^ t - 3 ^ a = E := by omega
    have hH := Hpos a t (by omega) (by omega) (by omega)
    rw [hsub] at hH
    have hbound : 171 * E * 2 ^ a ≤ 2223 * 2 ^ a := by
      calc 171 * E * 2 ^ a ≤ 171 * 13 * 2 ^ a :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_refl 171) hE13) (le_refl _)
        _ = 2223 * 2 ^ a := by ring
    have hg := growth (a - 6)
    rw [Nat.sub_add_cancel ha6] at hg
    omega
  · have hd3 : d ≤ 3 := by omega
    have h2d8 : 2 ^ d ≤ 8 := by
      calc 2 ^ d ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hd3
        _ = 8 := by norm_num
    have hu23 : 23 ≤ u := by
      have := wminus_ge hP; omega
    have hEu : u ≤ E * u := by
      calc u = 1 * u := (one_mul u).symm
        _ ≤ E * u := Nat.mul_le_mul hEpos (le_refl u)
    omega

theorem opp_D_impossible {P h d a t D w : ℕ}
    (hP : 8 ≤ P) (ha : a = h + 2 + d) (hdP : d ≤ P)
    (hDpos : 0 < D) (hD : D + 2 ^ t = 3 ^ a)
    (hw : wplus P < w) (hprod : w * D < 2 ^ d)
    (Hneg : ∀ a t : ℕ, a ≠ 2 → a ≠ 3 → a ≠ 4 → 2 ^ t < 3 ^ a →
      272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a) : False := by
  have h2d : 2 ^ d ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hdP
  have h104 := nineteen_two_pow_lt hP hw
  have hD5 : D ≤ 5 := by
    by_contra hgt
    push_neg at hgt
    have h6 : w * 6 ≤ w * D :=
      Nat.mul_le_mul (le_refl w) (by omega : 6 ≤ D)
    omega
  by_cases hexc : a = 2 ∨ a = 3 ∨ a = 4
  · have hd2 : d ≤ 2 := by omega
    have h2d4 : 2 ^ d ≤ 4 := by
      calc 2 ^ d ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hd2
        _ = 4 := by norm_num
    have hw65 : 65 ≤ w := by
      have := wplus_ge hP; omega
    have hwD : w ≤ w * D := by
      calc w = w * 1 := (mul_one w).symm
        _ ≤ w * D := Nat.mul_le_mul (le_refl w) hDpos
    omega
  · push_neg at hexc
    have hsub : 3 ^ a - 2 ^ t = D := by omega
    have hH := Hneg a t hexc.1 hexc.2.1 hexc.2.2 (by omega)
    rw [hsub] at hH
    have hbound : 45 * D * 2 ^ a ≤ 225 * 3 ^ a := by
      calc 45 * D * 2 ^ a ≤ 45 * 5 * 2 ^ a :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_refl 45) hD5) (le_refl _)
        _ = 225 * 2 ^ a := by ring
        _ ≤ 225 * 3 ^ a :=
            Nat.mul_le_mul (le_refl 225)
              (Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) a)
    omega

end CollatzConjecture.SiblingOppClosure
