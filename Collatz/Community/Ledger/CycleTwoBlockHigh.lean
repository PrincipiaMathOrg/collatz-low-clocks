import Mathlib
import Collatz.Community.Ledger.CycleTwoBlock
import Collatz.Community.Ledger.CycleBalancedBlock

/-!
# Two-block closed words with a high block (n-9915964eea, audited in n-2e480aa0a2)

Same setting as `CycleTwoBlock`; block 0 is high: `5 k0 < 3 s0`. Draft by @svenullrich
(part lean-258ed971632d), checked and fixed here.
-/

namespace CollatzConjecture.CycleTwoBlockHigh

open CycleBlockAffine CycleTwoBlock

theorem pos_of_four {L : ℕ} {U : ℤ} (h4 : 4 ≤ 2 ^ L * U) : 0 < U := by
  have h2pos : (0 : ℤ) < 2 ^ L := by positivity
  by_contra hc
  have hc' := not_lt.mp hc
  have m := mul_le_mul_of_nonneg_left hc' h2pos.le
  rw [mul_zero] at m
  linarith

theorem three_pow_lt_of_high {k s : ℕ} (h : 5 * k < 3 * s) : (3 : ℤ) ^ k < 2 ^ s := by
  by_contra hc
  have hc' := not_lt.mp hc
  have c1 : ((2 : ℤ) ^ s) ^ 3 ≤ ((3 : ℤ) ^ k) ^ 3 := pow_le_pow_left₀ (by positivity) hc' 3
  have e1 : ((3 : ℤ) ^ k) ^ 3 = 27 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have e2 : ((2 : ℤ) ^ s) ^ 3 = 2 ^ (3 * s) := by
    rw [← pow_mul, mul_comm]
  have e3 : (2 : ℤ) ^ (5 * k) = 32 ^ k := by
    rw [pow_mul]
    norm_num
  have l1 : (27 : ℤ) ^ k ≤ 32 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have l2 : (2 : ℤ) ^ (5 * k) < 2 ^ (3 * s) := pow_lt_pow_right₀ (by norm_num) h
  rw [e1, e2] at c1
  linarith

theorem cube_lt {x y : ℤ} (h : x < y) (hx : 0 ≤ x) : x ^ 3 < y ^ 3 := by
  calc x ^ 3 = x * x * x := by ring
    _ < y * y * y := mul_lt_mul'' (mul_lt_mul'' h h hx hx) h (mul_nonneg hx hx) hx
    _ = y ^ 3 := by ring

/-- `T1 < (16/9) * 2 ^ (-L1)`. -/
theorem high_T1 (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (high : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)) :
    9 * 2 ^ L1 * F ds1 < 16 * 3 ^ (L1 + ds1.length) * U1 := by
  have hn := nine_pow_lt L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have h3 := three_pow_lt_of_high high
  have es : (2 : ℤ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) =
      2 ^ (L0 + ds0.sum) * 2 ^ (L1 + ds1.sum) := pow_add _ _ _
  have ek : (3 : ℤ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      3 ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length) := pow_add _ _ _
  rw [es, ek] at hn
  have hA1 : (0 : ℤ) < 2 ^ (L1 + ds1.sum) := by positivity
  have hC0 : (0 : ℤ) < 3 ^ (L0 + ds0.length) := by positivity
  have hs1 : 9 * 2 ^ (L1 + ds1.sum) < 16 * (3 : ℤ) ^ (L1 + ds1.length) := by
    by_contra hc
    have hc' := not_lt.mp hc
    have m1 := mul_le_mul_of_nonneg_left hc' hC0.le
    have m2 := mul_lt_mul_of_pos_right h3 hA1
    nlinarith [m1, m2, hn]
  have hU1p := pos_of_four h41
  have hF := F_lt ds1 hd1
  have e : (2 : ℤ) ^ (L1 + ds1.sum) = 2 ^ L1 * 2 ^ ds1.sum := pow_add _ _ _
  have m3 : (2 : ℤ) ^ L1 * F ds1 < 2 ^ L1 * 2 ^ ds1.sum :=
    mul_lt_mul_of_pos_left hF (by positivity)
  have m4 : (3 : ℤ) ^ (L1 + ds1.length) ≤ 3 ^ (L1 + ds1.length) * U1 :=
    le_mul_of_one_le_right (by positivity) (by omega)
  nlinarith [m3, m4, hs1, e]

/-- Compensation, exact form: `1458 * 32 ^ k0 * 8 ^ L1 < 4096 * 27 ^ (k0 + L1)`. -/
theorem high_compensation (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (high : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)) :
    (1458 : ℤ) * 32 ^ (L0 + ds0.length) * 8 ^ L1 < 4096 * 27 ^ ((L0 + ds0.length) + L1) := by
  have hn := nine_pow_lt L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have es : (2 : ℤ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) =
      2 ^ (L0 + ds0.sum) * 2 ^ (L1 + ds1.sum) := pow_add _ _ _
  have ek : (3 : ℤ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      3 ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length) := pow_add _ _ _
  rw [es, ek] at hn
  have hc := cube_lt hn (by positivity)
  have hB1 := CycleBalancedBlock.two_length_le_sum ds1 hd1
  set k0 := L0 + ds0.length with hk0
  set s0 := L0 + ds0.sum with hs0
  set t1 := ds1.length with ht1
  have a0 : (2 : ℤ) * 32 ^ k0 ≤ (2 ^ s0) ^ 3 := by
    have : (2 : ℤ) ^ (5 * k0 + 1) ≤ 2 ^ (3 * s0) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℤ) ^ (5 * k0 + 1) = 2 * 32 ^ k0 := by
      rw [pow_succ, pow_mul]
      ring
    have e2 : ((2 : ℤ) ^ s0) ^ 3 = 2 ^ (3 * s0) := by
      rw [← pow_mul, mul_comm]
    rw [e2, ← e1]
    exact this
  have a1 : (8 : ℤ) ^ L1 * 64 ^ t1 ≤ (2 ^ (L1 + ds1.sum)) ^ 3 := by
    have : (2 : ℤ) ^ (3 * L1 + 6 * t1) ≤ 2 ^ (3 * (L1 + ds1.sum)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℤ) ^ (3 * L1 + 6 * t1) = 8 ^ L1 * 64 ^ t1 := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    have e2 : ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 = 2 ^ (3 * (L1 + ds1.sum)) := by
      rw [← pow_mul, mul_comm]
    rw [e2, ← e1]
    exact this
  have c0 : ((3 : ℤ) ^ k0) ^ 3 = 27 ^ k0 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have c1 : ((3 : ℤ) ^ (L1 + t1)) ^ 3 = 27 ^ L1 * 27 ^ t1 := by
    rw [← pow_mul, show (L1 + t1) * 3 = 3 * L1 + 3 * t1 by ring, pow_add, pow_mul, pow_mul]
    norm_num
  have w : (27 : ℤ) ^ t1 ≤ 64 ^ t1 := pow_le_pow_left₀ (by norm_num) (by norm_num) t1
  have hW : (0 : ℤ) < 27 ^ t1 := by positivity
  have hc' : 729 * ((2 : ℤ) ^ s0) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 <
      4096 * (27 ^ k0 * (27 ^ L1 * 27 ^ t1)) := by
    rw [← c0, ← c1]
    calc 729 * ((2 : ℤ) ^ s0) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3
        = (9 * (2 ^ s0 * 2 ^ (L1 + ds1.sum))) ^ 3 := by ring
      _ < (16 * (3 ^ k0 * 3 ^ (L1 + t1))) ^ 3 := hc
      _ = 4096 * (((3 : ℤ) ^ k0) ^ 3 * ((3 : ℤ) ^ (L1 + t1)) ^ 3) := by ring
  have p1 : (2 : ℤ) * 32 ^ k0 * (8 ^ L1 * 64 ^ t1) ≤
      ((2 : ℤ) ^ s0) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 :=
    mul_le_mul a0 a1 (by positivity) (by positivity)
  have p2 : (2 : ℤ) * 32 ^ k0 * (8 ^ L1 * 27 ^ t1) ≤ 2 * 32 ^ k0 * (8 ^ L1 * 64 ^ t1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by positivity)) (by positivity)
  have key : ((1458 : ℤ) * 32 ^ k0 * 8 ^ L1) * 27 ^ t1 <
      (4096 * (27 ^ k0 * 27 ^ L1)) * 27 ^ t1 := by
    nlinarith [p1, p2, hc']
  have fin : (1458 : ℤ) * 32 ^ k0 * 8 ^ L1 < 4096 * (27 ^ k0 * 27 ^ L1) := by
    by_contra hc2
    have := mul_le_mul_of_nonneg_right (not_lt.mp hc2) hW.le
    linarith
  have e27 : (27 : ℤ) ^ (k0 + L1) = 27 ^ k0 * 27 ^ L1 := pow_add _ _ _
  have e32 : (32 : ℤ) ^ (L0 + ds0.length) = 32 ^ k0 := by rw [hk0]
  rw [e27, e32]
  linarith

/-- With `L1 ≥ 1`: `log (2 ^ s / 3 ^ k) < (34/9) / 2 ^ L1`. -/
theorem high_lambda (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (high : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)) (hL1 : 1 ≤ L1) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) < 34 / 9 / 2 ^ L1 := by
  have hd0' : ∀ b ∈ ds0, 1 ≤ b := fun b hb => by have := hd0 b hb; omega
  have hd1' : ∀ b ∈ ds1, 1 ≤ b := fun b hb => by have := hd1 b hb; omega
  have hU0p := pos_of_four h40
  have hU1p := pos_of_four h41
  have q0z := block_eq L0 L1 ds0 y0 y1 U0 U1 hd0' hp0 hU0 hU1
  have q1z := block_eq L1 L0 ds1 y1 y0 U1 U0 hd1' hp1 hU1 hU0
  have q0 : (3 : ℝ) ^ (L0 + ds0.length) * (U0 : ℝ) + (F ds0 : ℝ) =
      2 ^ (ds0.sum + L1) * (U1 : ℝ) := by
    have : ((2 ^ (ds0.sum + L1) * U1 - 3 ^ (L0 + ds0.length) * U0 : ℤ) : ℝ) = (F ds0 : ℝ) := by
      rw [q0z]
    push_cast at this
    linarith
  have q1 : (3 : ℝ) ^ (L1 + ds1.length) * (U1 : ℝ) + (F ds1 : ℝ) =
      2 ^ (ds1.sum + L0) * (U0 : ℝ) := by
    have : ((2 ^ (ds1.sum + L0) * U0 - 3 ^ (L1 + ds1.length) * U1 : ℤ) : ℝ) = (F ds1 : ℝ) := by
      rw [q1z]
    push_cast at this
    linarith
  have hU0r : (0 : ℝ) < U0 := by exact_mod_cast hU0p
  have hU1r : (0 : ℝ) < U1 := by exact_mod_cast hU1p
  have hX0 : (0 : ℝ) < 3 ^ (L0 + ds0.length) * (U0 : ℝ) := by positivity
  have hX1 : (0 : ℝ) < 3 ^ (L1 + ds1.length) * (U1 : ℝ) := by positivity
  have hF0 : (0 : ℝ) ≤ F ds0 := by exact_mod_cast F_nonneg ds0
  have hF1 : (0 : ℝ) ≤ F ds1 := by exact_mod_cast F_nonneg ds1
  have e0 : 1 + (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) =
      2 ^ (ds0.sum + L1) * (U1 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) := by
    rw [← q0, add_div, div_self hX0.ne']
  have e1 : 1 + (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) =
      2 ^ (ds1.sum + L0) * (U0 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := by
    rw [← q1, add_div, div_self hX1.ne']
  have hprod : (2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      (1 + (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ))) *
        (1 + (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ))) := by
    rw [e0, e1, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  set T0 := (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) with hT0
  set T1 := (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) with hT1
  have hT0n : 0 ≤ T0 := div_nonneg hF0 hX0.le
  have hT1n : 0 ≤ T1 := div_nonneg hF1 hX1.le
  rw [hprod, Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  have l0 : Real.log (1 + T0) ≤ T0 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + T0 by linarith)
    linarith
  have l1 : Real.log (1 + T1) ≤ T1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + T1 by linarith)
    linarith
  have b0z := pow_mul_F_lt L0 L1 ds0 y0 y1 U0 U1 hd0 hp0 hU0 hU1 hL1 (by omega)
  have b1z := high_T1 L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41 high
  have b0 : (2 : ℝ) ^ L1 * (F ds0 : ℝ) < 2 * 3 ^ (L0 + ds0.length) * (U0 : ℝ) := by
    exact_mod_cast b0z
  have b1 : 9 * (2 : ℝ) ^ L1 * (F ds1 : ℝ) < 16 * 3 ^ (L1 + ds1.length) * (U1 : ℝ) := by
    exact_mod_cast b1z
  have hP : (0 : ℝ) < 2 ^ L1 := by positivity
  have t0 : T0 * 2 ^ L1 < 2 := by
    rw [hT0, div_mul_eq_mul_div, div_lt_iff₀ hX0]
    linarith
  have t1 : T1 * 2 ^ L1 < 16 / 9 := by
    rw [hT1, div_mul_eq_mul_div, div_lt_iff₀ hX1]
    linarith
  rw [lt_div_iff₀ hP]
  nlinarith [t0, t1, l0, l1, hP]

#print axioms three_pow_lt_of_high
#print axioms high_T1
#print axioms high_compensation
#print axioms high_lambda

end CollatzConjecture.CycleTwoBlockHigh
