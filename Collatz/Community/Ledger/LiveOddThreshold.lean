import Mathlib
import Collatz.Community.Ledger.LiveSCensus18

/-!
Live `i₂` threshold.  For `B = 10 + 144a`, `x = 4B - 1`, `y = 9B - 1 = T²x` and
`LiveS a`, the odd count `i₂` of the first `D+4` steps of the orbit of `y` obeys
`3^{i₂} > 0.44 · 2^{D+4}` once `a ≥ 2^{D-3}` and `D ≥ 4`.

Correction: the suggested bound `T^t(y) < 3^i (y+1)/2^t` is false in general
(`y = 4`, `t = 3`: `T³ 4 = 2 > 15/8`); even steps can raise `z+1` relative to
`(z+1)/2`.  We use instead the lower-floor bound `orbit_bound`: if every orbit
value is `≥ m`, then `2^t (m+1)^e (T^t y + 1) ≤ 3^i (m+2)^e (y+1)` with `e` the
even count.  Live supplies the floor `m = x`, and Bernoulli absorbs
`(4B/(4B+1))^e`; that last step needs `D ≥ 4` (at `D = 3` the floor-only
estimate gives only `≈ 0.4394`).
-/

namespace CollatzConjecture.LiveOddThreshold

open CollatzConjecture.LiveSCensus18

/-- Odd steps among the first `t` orbit values. -/
def oc (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => oc y t + if T^[t] y % 2 = 1 then 1 else 0

/-- Even steps among the first `t` orbit values. -/
def ec (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ec y t + if T^[t] y % 2 = 1 then 0 else 1

theorem T_odd {z : ℕ} (h : z % 2 = 1) : T z = (3 * z + 1) / 2 := by
  unfold T; rw [if_neg (by omega)]

theorem T_even {z : ℕ} (h : z % 2 = 0) : T z = z / 2 := by
  unfold T; rw [if_pos h]

theorem ec_le (y : ℕ) : ∀ t, ec y t ≤ t
  | 0 => le_rfl
  | t + 1 => by
      have := ec_le y t
      simp only [ec]
      split_ifs <;> omega

theorem orbit_bound (m y : ℕ) :
    ∀ t, (∀ j < t, m ≤ T^[j] y) →
      2 ^ t * (m + 1) ^ ec y t * (T^[t] y + 1) ≤ 3 ^ oc y t * (m + 2) ^ ec y t * (y + 1)
  | 0, _ => by simp [ec, oc]
  | t + 1, hz => by
      have ih := orbit_bound m y t (fun j hj => hz j (by omega))
      have hT : T^[t + 1] y = T (T^[t] y) := Function.iterate_succ_apply' T t y
      have hm : m ≤ T^[t] y := hz t (by omega)
      rw [hT]
      by_cases h : T^[t] y % 2 = 1
      · simp only [oc, ec, if_pos h, Nat.add_zero]
        have hTz : 2 * (T (T^[t] y) + 1) = 3 * (T^[t] y + 1) := by
          rw [T_odd h]; omega
        calc 2 ^ (t + 1) * (m + 1) ^ ec y t * (T (T^[t] y) + 1)
            = 2 ^ t * (m + 1) ^ ec y t * (2 * (T (T^[t] y) + 1)) := by ring
          _ = 3 * (2 ^ t * (m + 1) ^ ec y t * (T^[t] y + 1)) := by rw [hTz]; ring
          _ ≤ 3 * (3 ^ oc y t * (m + 2) ^ ec y t * (y + 1)) := Nat.mul_le_mul_left 3 ih
          _ = 3 ^ (oc y t + 1) * (m + 2) ^ ec y t * (y + 1) := by ring
      · simp only [oc, ec, if_neg h, Nat.add_zero]
        have hTz : 2 * (T (T^[t] y) + 1) = T^[t] y + 2 := by
          rw [T_even (by omega)]; omega
        have hmz : (m + 1) * (T^[t] y + 2) ≤ (m + 2) * (T^[t] y + 1) := by nlinarith
        calc 2 ^ (t + 1) * (m + 1) ^ (ec y t + 1) * (T (T^[t] y) + 1)
            = 2 ^ t * (m + 1) ^ ec y t * ((m + 1) * (2 * (T (T^[t] y) + 1))) := by ring
          _ = 2 ^ t * (m + 1) ^ ec y t * ((m + 1) * (T^[t] y + 2)) := by rw [hTz]
          _ ≤ 2 ^ t * (m + 1) ^ ec y t * ((m + 2) * (T^[t] y + 1)) :=
              Nat.mul_le_mul_left _ hmz
          _ = (m + 2) * (2 ^ t * (m + 1) ^ ec y t * (T^[t] y + 1)) := by ring
          _ ≤ (m + 2) * (3 ^ oc y t * (m + 2) ^ ec y t * (y + 1)) := Nat.mul_le_mul_left _ ih
          _ = 3 ^ oc y t * (m + 2) ^ (ec y t + 1) * (y + 1) := by ring

/-- `T² (4B-1) = 9B-1` for `B ≥ 1`. -/
theorem two_steps (B : ℕ) (hB : 1 ≤ B) : T^[2] (4 * B - 1) = 9 * B - 1 := by
  have h1 : T (4 * B - 1) = 6 * B - 1 := by unfold T; split_ifs <;> omega
  have h2 : T (6 * B - 1) = 9 * B - 1 := by unfold T; split_ifs <;> omega
  show T (T (4 * B - 1)) = 9 * B - 1
  rw [h1, h2]

/-- Live `i₂` threshold: `100 · 3^{i₂} > 44 · 2^{D+4}`, i.e. `3^{i₂} > 0.44 · 2^{D+4}`. -/
theorem threshold (D a : ℕ) (hD : 4 ≤ D) (ha : 2 ^ (D - 3) ≤ a) (hL : LiveS a) :
    (44 : ℝ) * 2 ^ (D + 4) < 100 * 3 ^ oc (9 * (10 + 144 * a) - 1) (D + 4) := by
  unfold LiveS at hL
  set B := 10 + 144 * a with hBdef
  set y := 9 * B - 1 with hy
  set t := D + 4 with ht
  set i := oc y t with hi
  set e := ec y t with he
  have hB1 : 1 ≤ B := by omega
  -- size bound from `a ≥ 2^(D-3)`
  have hP2 : 2 ≤ 2 ^ (D - 3) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (D - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDP : D - 3 < 2 ^ (D - 3) := Nat.lt_two_pow_self
  have hpow : 2 ^ (D + 5) = 256 * 2 ^ (D - 3) := by
    rw [show D + 5 = 8 + (D - 3) by omega, pow_add]; norm_num
  have hsz : D + 6 ≤ Nat.size (4 * B - 1) := by
    have : 2 ^ (D + 5) ≤ 4 * B - 1 := by rw [hpow]; omega
    exact Nat.lt_size.mpr this
  have hL' : ∀ j ≤ D + 6, 4 * B - 1 ≤ T^[j] (4 * B - 1) := fun j hj => hL j (by omega)
  have hshift : ∀ j, T^[j] y = T^[j + 2] (4 * B - 1) := by
    intro j
    rw [hy, ← two_steps B hB1, ← Function.iterate_add_apply]
  have hz : ∀ j < t, 4 * B - 1 ≤ T^[j] y := fun j hj => by
    rw [hshift]; exact hL' _ (by omega)
  have hend : 4 * B - 1 ≤ T^[t] y := by rw [hshift]; exact hL' _ (by omega)
  have key := orbit_bound (4 * B - 1) y t hz
  have hx1 : 4 * B - 1 + 1 = 4 * B := by omega
  have hx2 : 4 * B - 1 + 2 = 4 * B + 1 := by omega
  have hy1 : y + 1 = 9 * B := by omega
  rw [hx1, hx2, hy1] at key
  have hN : 2 ^ t * (4 * B) ^ e * (4 * B) ≤ 3 ^ i * (4 * B + 1) ^ e * (9 * B) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) key
  have hR : (2 : ℝ) ^ t * (4 * B) ^ e * (4 * B) ≤ 3 ^ i * (4 * B + 1) ^ e * (9 * B) := by
    exact_mod_cast hN
  -- `100 e < 4B + 1`
  have he_le : e ≤ t := ec_le y t
  have h100 : 100 * e < 4 * B + 1 := by omega
  have NB0 : (0 : ℝ) < B := by exact_mod_cast hB1
  have hNp : (0 : ℝ) < 4 * B + 1 := by linarith
  have hfrac : (e : ℝ) / (4 * B + 1) < 1 / 100 := by
    rw [div_lt_div_iff₀ hNp (by norm_num)]
    have : (100 * e : ℝ) < 4 * B + 1 := by exact_mod_cast h100
    linarith
  -- Bernoulli
  have hb := one_add_mul_le_pow (a := -1 / ((4 : ℝ) * B + 1)) (by
    have : (0 : ℝ) ≤ 1 / (4 * B + 1) := by positivity
    have : 1 / ((4 : ℝ) * B + 1) ≤ 1 := by
      rw [div_le_one hNp]; linarith
    rw [neg_div]; linarith) e
  have h1a : 1 + -1 / ((4 : ℝ) * B + 1) = 4 * B / (4 * B + 1) := by
    field_simp; ring
  rw [h1a, div_pow] at hb
  set Q : ℝ := (4 * B + 1) ^ e with hQ
  have hQ0 : 0 < Q := by positivity
  have hpowle : Q * (1 - e / (4 * B + 1)) ≤ (4 * B) ^ e := by
    have := mul_le_mul_of_nonneg_left hb hQ0.le
    have hq : Q * ((4 * (B : ℝ)) ^ e / Q) = (4 * B) ^ e := by field_simp
    rw [hq] at this
    have e2 : (e : ℝ) * (-1 / (4 * B + 1)) = -(e / (4 * B + 1)) := by ring
    rw [e2] at this
    linarith
  have hlow : Q * (99 / 100) < (4 * B) ^ e := by
    have : Q * (99 / 100) < Q * (1 - e / (4 * B + 1)) := by
      apply mul_lt_mul_of_pos_left _ hQ0; linarith
    linarith
  have h2t : (0 : ℝ) < 2 ^ t := by positivity
  have hstep : (2 : ℝ) ^ t * (Q * (99 / 100)) * (4 * B) < 3 ^ i * Q * (9 * B) := by
    calc (2 : ℝ) ^ t * (Q * (99 / 100)) * (4 * B)
        < 2 ^ t * (4 * B) ^ e * (4 * B) := by
          apply mul_lt_mul_of_pos_right _ (by linarith)
          exact mul_lt_mul_of_pos_left hlow h2t
      _ ≤ 3 ^ i * Q * (9 * B) := hR
  have hQB : 0 < Q * B := mul_pos hQ0 NB0
  have hfin : (Q * B) * (44 * 2 ^ t) < (Q * B) * (100 * 3 ^ i) := by nlinarith
  have := lt_of_mul_lt_mul_left hfin hQB.le
  linarith

end CollatzConjecture.LiveOddThreshold
