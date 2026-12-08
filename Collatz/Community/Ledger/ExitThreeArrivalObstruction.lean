import Collatz.Ledger.ShortcutIncomingTransport
import Collatz.Ledger.ShortcutIncomingSignBlocks

namespace CollatzConjecture

open Erdos1135.Tao

private noncomputable abbrev q : ℝ := (2 : ℝ)^(-(3/2 : ℝ))

private theorem q_pos : 0 < q := by
  unfold q
  positivity

private theorem q_sq : q^2 = 1/8 := by
  unfold q
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show -(3/2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  norm_num

private theorem q_bounds : (353/1000 : ℝ) ≤ q ∧ q ≤ 354/1000 := by
  constructor
  · apply (sq_le_sq₀ (by norm_num) q_pos.le).mp
    rw [q_sq]
    norm_num
  · apply (sq_le_sq₀ q_pos.le (by norm_num)).mp
    rw [q_sq]
    norm_num

private theorem q_four : q^4 = 1/64 := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, q_sq]
  norm_num

private theorem q_six : q^6 = 1/512 := by
  rw [show (6 : ℕ) = 2*3 by decide, pow_mul, q_sq]
  norm_num

private theorem weight_bounds {y e : ℕ} (hy : 23 ≤ y) (he : 0 < e) :
    q^e ≤ shortcutIncomingWeight (3/2) q y e ∧
      shortcutIncomingWeight (3/2) q y e ≤ (65/64 : ℝ)*q^e := by
  let a := 1 - 1 / ((2 : ℝ)^e * (y : ℝ))
  have hyR : (23 : ℝ) ≤ y := by exact_mod_cast hy
  have heR : (2 : ℝ) ≤ (2 : ℝ)^e := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ e from he))
  have hD : (46 : ℝ) ≤ (2 : ℝ)^e * y := by
    calc
      (46 : ℝ) = 2 * 23 := by norm_num
      _ ≤ _ := mul_le_mul heR hyR (by norm_num) (by positivity)
  have hfrac := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 46) hD
  have hl : (45/46 : ℝ) ≤ a := by dsimp [a]; linarith only [hfrac]
  have ha : 0 < a := by linarith only [hl]
  have hu : a ≤ 1 := sub_le_self _ (by positivity)
  have hlo : 1 ≤ a^((1 : ℝ)-3/2) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos ha hu (by norm_num)
  have hh : a^((1 : ℝ)-3/2) ≤ (45/46 : ℝ)^((1 : ℝ)-3/2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num)
  have hs : ((45/46 : ℝ)^((1 : ℝ)-3/2))^2 = 46/45 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 45/46),
      show ((1 : ℝ)-3/2)*((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hhi : (45/46 : ℝ)^((1 : ℝ)-3/2) ≤ 65/64 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [hs]
    norm_num
  change q^e ≤ q^e * a^((1 : ℝ)-3/2) ∧
    q^e * a^((1 : ℝ)-3/2) ≤ (65/64 : ℝ)*q^e
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hlo (pow_nonneg q_pos.le e)
  · simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hh.trans hhi) (pow_nonneg q_pos.le e)

private theorem block_eq_seed {y : ℕ} (hu : y % 3 ≠ 0) (k : ℕ) :
    let e := shortcutIncomingBaseExponent y + 6*k
    shortcutIncomingActualBlock (3/2) y k =
      shortcutIncomingBlock q (shortcutIncomingResidueSeed (y % 9))
        (shortcutIncomingWeight (3/2) q y e)
        (shortcutIncomingWeight (3/2) q y (e+2))
        (shortcutIncomingWeight (3/2) q y (e+4)) := by
  let e := shortcutIncomingBaseExponent y + 6*k
  have hm (j : ℕ) : shortcutIncomingPredecessor y (e + 2*j) % 3 =
      (shortcutIncomingResidueSeed (y % 9) + j) % 3 := by
    have h := shortcutIncomingPredecessor_residue_cycle hu (3*k+j)
    rw [show shortcutIncomingBaseExponent y + 2*(3*k+j) = e + 2*j by dsimp [e]; omega] at h
    omega
  have h0 : shortcutIncomingPredecessor y e % 3 =
      shortcutIncomingResidueSeed (y % 9) % 3 := by simpa using hm 0
  have h1 := hm 1
  have h2 := hm 2
  norm_num only at h1 h2
  unfold shortcutIncomingActualBlock shortcutIncomingBlock
  change shortcutIncomingCoefficient q (shortcutIncomingPredecessor y e % 3) * _ +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+2) % 3) * _ +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+4) % 3) * _ = _
  rw [h0, h1, h2]

private theorem kernel_five_lower {y : ℕ} (hy : 23 ≤ y) (hr : y % 9 = 5) :
    (-492/1000 : ℝ) ≤ shortcutIncomingTotal (3/2) y := by
  have h3 : y % 3 = 2 := by omega
  have hbase : shortcutIncomingBaseExponent y = 1 := by
    simp [shortcutIncomingBaseExponent, h3]
  have hb (k : ℕ) : (-1387/1000 : ℝ)*q^(1+6*k) ≤
      shortcutIncomingActualBlock (3/2) y k := by
    let e := 1+6*k
    let w := shortcutIncomingWeight (3/2) q y
    have h0 := weight_bounds hy (show 0 < e by dsimp [e]; omega)
    have h1 := weight_bounds hy (show 0 < e+2 by omega)
    have h2 := weight_bounds hy (show 0 < e+4 by omega)
    rw [show q^(e+2) = q^e/8 by rw [pow_add, q_sq]; ring] at h1
    rw [show q^(e+4) = q^e/64 by rw [pow_add, q_four]; ring] at h2
    have hp : 0 ≤ q^e := pow_nonneg q_pos.le e
    have h0' : 0 ≤ w e := hp.trans h0.1
    have h1' : 0 ≤ w (e+2) := (by positivity : 0 ≤ q^e/8).trans h1.1
    have h2' : 0 ≤ w (e+4) := (by positivity : 0 ≤ q^e/64).trans h2.1
    have ha := mul_le_mul_of_nonneg_right
      (show (-1354/1000 : ℝ) ≤ -(1+q) by linarith only [q_bounds.2]) h0'
    have hb := mul_le_mul_of_nonneg_right
      (show (-294/1000 : ℝ) ≤ 2*q-1 by linarith only [q_bounds.1]) h1'
    have hc := mul_le_mul_of_nonneg_right
      (show (1646/1000 : ℝ) ≤ 2-q by linarith only [q_bounds.2]) h2'
    rw [block_eq_seed (by omega : y % 3 ≠ 0), hbase]
    simp only [hr, shortcutIncomingResidueSeed, Nat.reduceEqDiff, false_or, ite_false]
    change (-1387/1000 : ℝ)*q^e ≤ -(1+q)*w e + (2*q-1)*w (e+2) + (2-q)*w (e+4)
    linarith only [ha, hb, hc, h0.2, h1.2, h2.1, hp]
  simp only [pow_add q, pow_one, pow_mul q, q_six, ← mul_assoc] at hb
  have hgeo := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/512)
    (by norm_num : (1/512 : ℝ) < 1)).mul_left ((-1387/1000 : ℝ)*q)
  have hsum := shortcutIncomingActualBlock_summable (s := 3/2) le_rfl (by omega : 0 < y)
  rw [shortcutIncomingTotal_eq_tsum_blocks le_rfl (by omega : 0 < y)]
  have h := hgeo.tsum_le_tsum hb hsum
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  linarith only [h, q_bounds.2]

private theorem kernel_eight_lower {y : ℕ} (hy : 23 ≤ y) (hodd : Odd y) (hr : y % 9 = 8) :
    (518/1000 : ℝ) ≤ shortcutIncomingTotal (3/2) y := by
  have h3 : y % 3 = 2 := by omega
  have hbase : shortcutIncomingBaseExponent y = 1 := by
    simp [shortcutIncomingBaseExponent, h3]
  have hfirst : (518/1000 : ℝ) ≤ shortcutIncomingActualBlock (3/2) y 0 := by
    let w := shortcutIncomingWeight (3/2) q y
    have h0 := weight_bounds hy (by decide : 0 < (1 : ℕ))
    have h1 := weight_bounds hy (by decide : 0 < (3 : ℕ))
    have h2 := weight_bounds hy (by decide : 0 < (5 : ℕ))
    rw [pow_one] at h0
    rw [show q^3 = q/8 by rw [show (3 : ℕ) = 2+1 by decide, pow_add, q_sq, pow_one]; ring] at h1
    rw [show q^5 = q/64 by
      rw [show (5 : ℕ) = 4+1 by decide, pow_add, q_four, pow_one]
      ring] at h2
    have ha := mul_le_mul_of_nonneg_right
      (show (1646/1000 : ℝ) ≤ 2-q by linarith only [q_bounds.2]) (q_pos.le.trans h0.1)
    have hb := mul_le_mul_of_nonneg_right
      (show (-1354/1000 : ℝ) ≤ -(1+q) by linarith only [q_bounds.2])
      ((by positivity : 0 ≤ q/8).trans h1.1)
    have hc := mul_le_mul_of_nonneg_right
      (show (-294/1000 : ℝ) ≤ 2*q-1 by linarith only [q_bounds.1])
      ((by positivity : 0 ≤ q/64).trans h2.1)
    rw [block_eq_seed (by omega : y % 3 ≠ 0), hbase]
    simp only [hr, shortcutIncomingResidueSeed, Nat.reduceEqDiff, or_true, ite_true]
    change (518/1000 : ℝ) ≤ (2-q)*w 1 + -(1+q)*w 3 + (2*q-1)*w 5
    have ⟨hl, hu⟩ := q_bounds
    linarith only [ha, hb, hc, h0.1, h1.2, h2.2, hl, hu]
  rw [shortcutIncomingTotal_eq_tsum_blocks le_rfl hodd.pos]
  have hsum := shortcutIncomingActualBlock_summable (s := 3/2) le_rfl hodd.pos
  exact hfirst.trans (hsum.le_tsum 0 fun k _ =>
    ((shortcutIncomingActualBlock_sign le_rfl hodd (by omega) k).1.mpr (Or.inr hr)).le)

private theorem dirichlet_short_return_lower {p : ℕ → ℝ} {x : ℕ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) (hx : Odd x) (he : syracuseExponent x = 1)
    (hy : 143 ≤ syracuse x) :
    (27/50 : ℝ)*stationaryDirichletTerm p (3/2) x ≤
      stationaryDirichletTerm p (3/2) (syracuse x) := by
  let y := syracuse x
  let V := stationaryDirichletTerm p (3/2)
  let a : ℝ := 1 - 1 / (2 * (y : ℝ))
  have hyR : (143 : ℝ) ≤ y := by exact_mod_cast hy
  have hD : (286 : ℝ) ≤ 2 * (y : ℝ) := by linarith only [hyR]
  have hα : (285/286 : ℝ) ≤ a := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 286) hD
    dsimp [a]
    linarith only [h]
  have hroot : a^((1 : ℝ)-3/2) ≤ 501/500 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hα (by norm_num)).trans ?_
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 285/286),
      show ((1 : ℝ)-3/2)*((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hpow : (3 : ℝ)^(3/2 : ℝ) ≤ 26/5 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3),
      show (3/2 : ℝ)*((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hgain : (3 : ℝ)^(3/2 : ℝ)*(q*a^((1 : ℝ)-3/2)) ≤ 50/27 := by
    have ha : 0 ≤ a := by linarith only [hα]
    have hpw := Real.rpow_nonneg ha ((1 : ℝ)-3/2)
    have hqw := mul_le_mul q_bounds.2 hroot hpw (by norm_num)
    calc
      _ ≤ (26/5 : ℝ)*((354/1000 : ℝ)*(501/500)) :=
        mul_le_mul hpow hqw (mul_nonneg q_pos.le hpw) (by norm_num)
      _ ≤ _ := by norm_num
  have hv : 0 ≤ V y := div_nonneg (hnonneg y) (by positivity)
  have h := stationaryDirichletTerm_syracuse_exact_incomingWeight hp (3/2) hx
  simp only [he, shortcutIncomingWeight, pow_one] at h
  change V x = (3 : ℝ)^(3/2 : ℝ) * V y * (q*a^((1 : ℝ)-3/2)) at h
  change (27/50 : ℝ)*V x ≤ V y
  calc
    _ = (27/50 : ℝ)*(((3 : ℝ)^(3/2 : ℝ)*(q*a^((1 : ℝ)-3/2))) * V y) := by
      rw [h]
      ring
    _ ≤ (27/50 : ℝ)*((50/27 : ℝ)*V y) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgain hv) (by norm_num)
    _ = _ := by ring

/-- At root 95, three consecutive short arrivals leave positive incoming charge. -/
theorem three_arrivals_not_paid {p : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hnonneg : ∀ n, 0 ≤ p n) :
    let K := shortcutIncomingTotal (3/2)
    let V := stationaryDirichletTerm p (3/2)
    K 95 * V 95 + K 143 * V 143 + K 215 * V 215 + K 323 * V 323 ≥ (1/50 : ℝ)*V 95 := by
  let K := shortcutIncomingTotal (3/2)
  let V := stationaryDirichletTerm p (3/2)
  have hV (n : ℕ) : 0 ≤ V n := div_nonneg (hnonneg n) (by positivity)
  have hstep {x y : ℕ} (hx : Odd x) (hy : Odd y) (hmin : 143 ≤ y)
      (he : 2*y = 3*x+1) : (27/50 : ℝ)*V x ≤ V y := by
    have he' : 2^(1 : ℕ)*y = 3*x+1 := by simpa only [pow_one] using he
    obtain ⟨hexp, hnext⟩ := two_pow_mul_odd_cancel (syracuse_odd x) hy
      ((two_pow_syracuseExponent_mul_syracuse x).trans he'.symm)
    have h := dirichlet_short_return_lower hp hnonneg hx hexp (hnext.symm ▸ hmin)
    simpa only [hnext] using h
  have h1 : (27/50 : ℝ)*V 95 ≤ V 143 := hstep (by decide) (by decide) (by decide) (by decide)
  have h2 : (27/50 : ℝ)*V 143 ≤ V 215 := hstep (by decide) (by decide) (by decide) (by decide)
  have h3 : (27/50 : ℝ)*V 215 ≤ V 323 := hstep (by decide) (by decide) (by decide) (by decide)
  have hK (y : ℕ) (hy : 23 ≤ y) (ho : Odd y) (hr : y % 9 = 8) :
      (518/1000 : ℝ)*V y ≤ K y * V y :=
    mul_le_mul_of_nonneg_right (kernel_eight_lower hy ho hr) (hV y)
  have h95 : (-492/1000 : ℝ)*V 95 ≤ K 95 * V 95 :=
    mul_le_mul_of_nonneg_right (kernel_five_lower (by decide) (by decide)) (hV 95)
  change (1/50 : ℝ)*V 95 ≤ K 95 * V 95 + K 143 * V 143 + K 215 * V 215 + K 323 * V 323
  linarith only [h95, h1, h2, h3, hV 95,
    hK 143 (by decide) (by decide) (by decide),
    hK 215 (by decide) (by decide) (by decide),
    hK 323 (by decide) (by decide) (by decide)]

end CollatzConjecture
