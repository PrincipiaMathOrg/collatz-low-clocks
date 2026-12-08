import Collatz.Ledger.MinimumScorePhaseArithmetic
import Collatz.Ledger.ShortcutStationarySiblings

/-! # Sign blocks for the first odd incoming branch -/

namespace CollatzConjecture

open Erdos1135.Tao Function

/-- The least positive halving exponent that can land at an odd unit. -/
def shortcutIncomingBaseExponent (y : ℕ) : ℕ := if y % 3 = 1 then 2 else 1

def shortcutIncomingPredecessor (y e : ℕ) : ℕ := (2 ^ e * y - 1) / 3

/-- The least-exponent predecessor has this residue modulo three. -/
def shortcutIncomingResidueSeed (r : ℕ) : ℕ :=
  if r = 4 ∨ r = 8 then 2 else if r = 1 ∨ r = 2 then 1 else 0

private theorem shortcutIncoming_base_affine {y : ℕ} (hu : y % 3 ≠ 0) :
    2 ^ shortcutIncomingBaseExponent y * y =
      3 * shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y) + 1 := by
  by_cases h : y % 3 = 1
  · simp only [shortcutIncomingBaseExponent, h, ite_true, shortcutIncomingPredecessor,
      show (2 : ℕ) ^ 2 = 4 from rfl]
    omega
  · simp only [shortcutIncomingBaseExponent, h, ite_false, shortcutIncomingPredecessor, pow_one]
    omega

private theorem shortcutIncoming_base_odd {y : ℕ} (hu : y % 3 ≠ 0) :
    Odd (shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y)) := by
  have hb := shortcutIncoming_base_affine hu
  apply Nat.odd_iff.mpr
  by_cases h : y % 3 = 1
  · simp only [shortcutIncomingBaseExponent, h, ite_true, show (2 : ℕ) ^ 2 = 4 from rfl] at hb ⊢
    omega
  · simp only [shortcutIncomingBaseExponent, h, ite_false, pow_one] at hb ⊢
    omega

private theorem shortcutIncoming_predecessor_progression {y : ℕ} (hu : y % 3 ≠ 0) (k : ℕ) :
    let e₀ := shortcutIncomingBaseExponent y
    let x₀ := shortcutIncomingPredecessor y e₀
    shortcutIncomingPredecessor y (e₀ + 2 * k) = shortcutOddSibling^[k] x₀ ∧
      2 ^ (e₀ + 2 * k) * y = 3 * shortcutIncomingPredecessor y (e₀ + 2 * k) + 1 := by
  let e₀ := shortcutIncomingBaseExponent y
  let x₀ := shortcutIncomingPredecessor y e₀
  let x := shortcutOddSibling^[k] x₀
  have hbase : 2 ^ e₀ * y = 3 * x₀ + 1 := shortcutIncoming_base_affine hu
  have ha : 2 ^ (e₀ + 2 * k) * y = 3 * x + 1 := by
    calc
      _ = 4 ^ k * (2 ^ e₀ * y) := by rw [pow_add, pow_mul]; ring
      _ = 4 ^ k * (3 * x₀ + 1) := by rw [hbase]
      _ = _ := (three_mul_shortcutOddSibling_iterate x₀ k).symm
  have hx : shortcutIncomingPredecessor y (e₀ + 2 * k) = x := by
    unfold shortcutIncomingPredecessor
    rw [ha]
    omega
  exact ⟨hx, hx.symm ▸ ha⟩

/-- These affine predecessors are genuine odd starts, with the stated next
odd label and exact halving exponent. -/
theorem shortcutIncomingPredecessor_odd_hit {y : ℕ} (hy : Odd y) (hu : y % 3 ≠ 0) (k : ℕ) :
    let e := shortcutIncomingBaseExponent y + 2 * k
    let x := shortcutIncomingPredecessor y e
    Odd x ∧ syracuse x = y ∧ syracuseExponent x = e := by
  let e := shortcutIncomingBaseExponent y + 2 * k
  let x := shortcutIncomingPredecessor y e
  obtain ⟨hs, ha⟩ := shortcutIncoming_predecessor_progression hu k
  have hodd : Odd x := by
    change Odd (shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2 * k))
    rw [hs]
    exact odd_shortcutOddSibling_iterate (shortcutIncoming_base_odd hu) k
  obtain ⟨he, hy'⟩ := two_pow_mul_odd_cancel (syracuse_odd x) hy
    ((two_pow_syracuseExponent_mul_syracuse x).trans ha.symm)
  exact ⟨hodd, hy', he⟩

private theorem shortcutIncoming_base_residue {y : ℕ} (hu : y % 3 ≠ 0) :
    shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y) % 3 =
      shortcutIncomingResidueSeed (y % 9) := by
  by_cases h : y % 3 = 1
  · simp only [shortcutIncomingBaseExponent, h, ite_true, shortcutIncomingPredecessor,
      show (2 : ℕ) ^ 2 = 4 from rfl, shortcutIncomingResidueSeed]
    split_ifs <;> omega
  · simp only [shortcutIncomingBaseExponent, h, ite_false, shortcutIncomingPredecessor,
      pow_one, shortcutIncomingResidueSeed]
    split_ifs <;> omega

/-- The six unit classes modulo nine give seeds `1,1,2,0,0,2` in order
`1,2,4,5,7,8`. Advancing the exponent by two advances the residue by one. -/
theorem shortcutIncomingPredecessor_residue_cycle {y : ℕ} (hu : y % 3 ≠ 0) (k : ℕ) :
    shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2 * k) % 3 =
      (shortcutIncomingResidueSeed (y % 9) + k) % 3 := by
  have hbase := shortcutIncoming_base_residue hu
  have hs := (shortcutIncoming_predecessor_progression hu k).1
  rw [hs, shortcutOddSibling_iterate_mod_three]
  omega

/-- Residue coefficients after summing the initial dyadic lifts. -/
noncomputable def shortcutIncomingCoefficient (q : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then -(1 + q) else if r = 1 then 2 * q - 1 else 2 - q

/-- One block of three consecutive legal exponents. -/
noncomputable def shortcutIncomingBlock (q : ℝ) (r : ℕ) (w₀ w₁ w₂ : ℝ) : ℝ :=
  shortcutIncomingCoefficient q (r % 3) * w₀ +
    shortcutIncomingCoefficient q ((r + 1) % 3) * w₁ +
    shortcutIncomingCoefficient q ((r + 2) % 3) * w₂

/-- Legal exponent blocks have positive charge exactly when their first
predecessor is in residue two, under the stated geometric weight controls. -/
theorem shortcutIncomingBlock_sign {q w₀ w₁ w₂ : ℝ} {r : ℕ}
    (hq : 0 < q) (hq' : q ≤ 9 / 25) (hr : r < 3)
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h₁ : w₁ ≤ q^2 * w₀) (h₂ : w₂ ≤ q^4 * w₀) :
    (0 < shortcutIncomingBlock q r w₀ w₁ w₂ ↔ r = 2) ∧
      (shortcutIncomingBlock q r w₀ w₁ w₂ < 0 ↔ r ≠ 2) := by
  have hq₂ : q^2 ≤ (81 / 625 : ℝ) := by
    calc
      _ ≤ (9 / 25 : ℝ)^2 := pow_le_pow_left₀ hq.le hq' 2
      _ = _ := by norm_num
  have hq₄ : q^4 ≤ (6561 / 390625 : ℝ) := by
    calc
      _ ≤ (9 / 25 : ℝ)^4 := pow_le_pow_left₀ hq.le hq' 4
      _ = _ := by norm_num
  have hb₁ := h₁.trans (mul_le_mul_of_nonneg_right hq₂ hw₀.le)
  have hb₂ := h₂.trans (mul_le_mul_of_nonneg_right hq₄ hw₀.le)
  have hc₀ : -(1 + q) ≤ 0 := by linarith only [hq]
  have hc₁ : 2 * q - 1 ≤ 0 := by linarith only [hq']
  have hc₂ : 2 - q ≤ 2 := by linarith only [hq]
  interval_cases r
  · have hn : shortcutIncomingBlock q 0 w₀ w₁ w₂ < 0 := by
      norm_num [shortcutIncomingBlock, shortcutIncomingCoefficient]
      have hA := mul_le_mul_of_nonneg_right (show -(1 + q) ≤ (-1 : ℝ) by linarith only [hq]) hw₀.le
      have hB := mul_nonpos_of_nonpos_of_nonneg hc₁ hw₁
      have hC := mul_le_mul_of_nonneg_right hc₂ hw₂
      linarith only [hA, hB, hC, hb₂, hw₀]
    simp [hn, not_lt_of_ge hn.le]
  · have hn : shortcutIncomingBlock q 1 w₀ w₁ w₂ < 0 := by
      norm_num [shortcutIncomingBlock, shortcutIncomingCoefficient]
      have hA := mul_le_mul_of_nonneg_right
        (show 2 * q - 1 ≤ (-7 / 25 : ℝ) by linarith only [hq']) hw₀.le
      have hB := mul_le_mul_of_nonneg_right hc₂ hw₁
      have hC := mul_nonpos_of_nonpos_of_nonneg hc₀ hw₂
      linarith only [hA, hB, hC, hb₁, hw₀]
    simp [hn, not_lt_of_ge hn.le]
  · have hp : 0 < shortcutIncomingBlock q 2 w₀ w₁ w₂ := by
      norm_num [shortcutIncomingBlock, shortcutIncomingCoefficient]
      have hA := mul_le_mul_of_nonneg_right
        (show (41 / 25 : ℝ) ≤ 2 - q by linarith only [hq']) hw₀.le
      have hB := mul_le_mul_of_nonneg_right (show (-2 : ℝ) ≤ -(1 + q) by linarith only [hq']) hw₁
      have hC := mul_le_mul_of_nonneg_right (show (-1 : ℝ) ≤ 2 * q - 1 by linarith only [hq]) hw₂
      linarith only [hA, hB, hC, hb₁, hb₂, hw₀]
    simp [hp, not_lt_of_ge hp.le]

/-- The positive part of the incoming term after its common prefactor. -/
noncomputable def shortcutIncomingWeight (s q : ℝ) (y e : ℕ) : ℝ :=
  q^e * (1 - 1 / ((2 : ℝ)^e * (y : ℝ)))^(1 - s)

private theorem shortcutIncomingWeight_denom_ge_two {y e : ℕ} (hy : 0 < y) (he : 0 < e) :
    (2 : ℝ) ≤ (2 : ℝ)^e * (y : ℝ) := by
  have he₂ : (2 : ℝ) ≤ (2 : ℝ)^e := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ e from he))
  have hy₁ : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  simpa only [mul_one] using mul_le_mul he₂ hy₁ (by norm_num) (by positivity)

private theorem shortcutIncomingWeight_base_pos {y e : ℕ} (hy : 0 < y) (he : 0 < e) :
    0 < 1 - 1 / ((2 : ℝ)^e * (y : ℝ)) := by
  have hm := shortcutIncomingWeight_denom_ge_two hy he
  have hdenom : (1 : ℝ) < (2 : ℝ)^e * (y : ℝ) := by linarith only [hm]
  have hfrac := (div_lt_one (lt_trans zero_lt_one hdenom)).mpr hdenom
  linarith only [hfrac]

theorem shortcutIncomingWeight_pos {s q : ℝ} {y e : ℕ}
    (hq : 0 < q) (hy : 0 < y) (he : 0 < e) : 0 < shortcutIncomingWeight s q y e :=
  mul_pos (pow_pos hq _) (Real.rpow_pos_of_pos (shortcutIncomingWeight_base_pos hy he) _)

/-- At each legal increment of two, the affine correction only strengthens
the geometric `q²` decrease. -/
theorem shortcutIncomingWeight_add_two_le {s q : ℝ} {y e : ℕ}
    (hs : 1 ≤ s) (hq : 0 < q) (hy : 0 < y) (he : 0 < e) :
    shortcutIncomingWeight s q y (e + 2) ≤ q^2 * shortcutIncomingWeight s q y e := by
  have hyℝ : 0 < (y : ℝ) := by exact_mod_cast hy
  have hD : 0 < (2 : ℝ)^e * (y : ℝ) := by positivity
  have hD' : (2 : ℝ)^e * (y : ℝ) ≤ (2 : ℝ)^(e + 2) * (y : ℝ) := by
    rw [pow_add]
    norm_num
    linarith only [hD]
  have hbase := sub_le_sub_left (one_div_le_one_div_of_le hD hD') (1 : ℝ)
  have hpow := Real.rpow_le_rpow_of_nonpos (shortcutIncomingWeight_base_pos hy he) hbase
    (show 1 - s ≤ 0 by linarith only [hs])
  unfold shortcutIncomingWeight
  rw [pow_add q]
  calc
    _ ≤ (q^e * q^2) * (1 - 1 / ((2 : ℝ)^e * (y : ℝ)))^(1 - s) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

private theorem shortcutIncomingDyadicBase_threeHalves_sq : ((2 : ℝ)^(-(3 / 2 : ℝ)))^2 = 1 / 8 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -(3 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow : (2 : ℝ)^(3 : ℝ) = 8 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    norm_num
  rw [hpow]
  norm_num

/-- The rational threshold for the finite sign estimate covers `s ≥ 3/2`. -/
theorem shortcutIncomingDyadicBase_le {s : ℝ} (hs : (3 / 2 : ℝ) ≤ s) : (2 : ℝ)^(-s) ≤ 9 / 25 := by
  have hmono : (2 : ℝ)^(-s) ≤ (2 : ℝ)^(-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hs)
  refine hmono.trans ((sq_le_sq₀ (by positivity) (by norm_num)).mp ?_)
  rw [shortcutIncomingDyadicBase_threeHalves_sq]
  norm_num

/-- One weighted incoming block, evaluated at its actual odd predecessor
residues. The exponent starts six higher from one block to the next. -/
noncomputable def shortcutIncomingActualBlock (s : ℝ) (y k : ℕ) : ℝ :=
  let q := (2 : ℝ)^(-s)
  let e := shortcutIncomingBaseExponent y + 6 * k
  shortcutIncomingCoefficient q (shortcutIncomingPredecessor y e % 3) * shortcutIncomingWeight s q y e +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+2) % 3) * shortcutIncomingWeight s q y (e+2) +
    shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e+4) % 3) * shortcutIncomingWeight s q y (e+4)

private theorem shortcutIncomingActualBlock_eq_weighted_cycle (s : ℝ) (y k : ℕ) (hu : y % 3 ≠ 0) :
    let q := (2 : ℝ)^(-s)
    let e := shortcutIncomingBaseExponent y + 6 * k
    shortcutIncomingActualBlock s y k = shortcutIncomingBlock q (shortcutIncomingResidueSeed (y % 9))
      (shortcutIncomingWeight s q y e) (shortcutIncomingWeight s q y (e+2))
      (shortcutIncomingWeight s q y (e+4)) := by
  let r := shortcutIncomingResidueSeed (y % 9)
  let e := shortcutIncomingBaseExponent y + 6 * k
  have hm (j : ℕ) : shortcutIncomingPredecessor y (e + 2*j) % 3 = (r+j) % 3 := by
    have h := shortcutIncomingPredecessor_residue_cycle hu (3 * k + j)
    rw [show shortcutIncomingBaseExponent y + 2 * (3 * k + j) = e + 2*j by dsimp [e]; omega] at h
    change shortcutIncomingPredecessor y (e + 2*j) % 3 = (r + (3*k+j)) % 3 at h
    omega
  have hm₀ : shortcutIncomingPredecessor y e % 3 = r % 3 := hm 0
  have hm₁ : shortcutIncomingPredecessor y (e+2) % 3 = (r+1) % 3 := hm 1
  have hm₂ : shortcutIncomingPredecessor y (e+4) % 3 = (r+2) % 3 := hm 2
  unfold shortcutIncomingActualBlock shortcutIncomingBlock
  change shortcutIncomingCoefficient _ (shortcutIncomingPredecessor y e % 3) * _ +
    shortcutIncomingCoefficient _ (shortcutIncomingPredecessor y (e+2) % 3) * _ +
    shortcutIncomingCoefficient _ (shortcutIncomingPredecessor y (e+4) % 3) * _ = _
  rw [hm₀, hm₁, hm₂]

/-- Every complete incoming block has strictly positive charge in target
residues four and eight modulo nine and strictly negative charge otherwise. -/
theorem shortcutIncomingActualBlock_sign {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : Odd y) (hu : y % 3 ≠ 0) (k : ℕ) :
    (0 < shortcutIncomingActualBlock s y k ↔ y % 9 = 4 ∨ y % 9 = 8) ∧
      (shortcutIncomingActualBlock s y k < 0 ↔ ¬ (y % 9 = 4 ∨ y % 9 = 8)) := by
  let r := shortcutIncomingResidueSeed (y % 9)
  let q := (2 : ℝ)^(-s)
  let e := shortcutIncomingBaseExponent y + 6 * k
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 9 / 25 := shortcutIncomingDyadicBase_le hs
  have hr : r < 3 := by dsimp [r, shortcutIncomingResidueSeed]; split_ifs <;> omega
  have hr₂ : r = 2 ↔ y % 9 = 4 ∨ y % 9 = 8 := by
    by_cases h : y % 9 = 4 ∨ y % 9 = 8
    · simp [r, shortcutIncomingResidueSeed, h]
    · by_cases h' : y % 9 = 1 ∨ y % 9 = 2 <;> simp [r, shortcutIncomingResidueSeed, h, h']
  have he : 0 < e := by dsimp [e, shortcutIncomingBaseExponent]; split_ifs <;> omega
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have h₀ := shortcutIncomingWeight_pos (s := s) hq hy.pos he
  have hp₁ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e + 2 by omega)
  have hp₂ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e + 4 by omega)
  have h₁ := shortcutIncomingWeight_add_two_le hs₁ hq hy.pos he
  have h₂ : shortcutIncomingWeight s q y (e+4) ≤ q^4 * shortcutIncomingWeight s q y e := by
    calc
      _ ≤ q^2 * shortcutIncomingWeight s q y (e+2) := by
        exact shortcutIncomingWeight_add_two_le hs₁ hq hy.pos (show 0 < e + 2 by omega)
      _ ≤ q^2 * (q^2 * shortcutIncomingWeight s q y e) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  rw [shortcutIncomingActualBlock_eq_weighted_cycle s y k hu]
  have hsign := shortcutIncomingBlock_sign hq hq' hr h₀ hp₁.le hp₂.le h₁ h₂
  exact ⟨hsign.1.trans hr₂, hsign.2.trans (not_congr hr₂)⟩

/-- The weighted term at the `j`th legal incoming exponent `e₀+2j`. -/
noncomputable def shortcutIncomingTerm (s : ℝ) (y j : ℕ) : ℝ :=
  let q := (2 : ℝ)^(-s)
  let e := shortcutIncomingBaseExponent y + 2 * j
  shortcutIncomingCoefficient q (shortcutIncomingPredecessor y e % 3) * shortcutIncomingWeight s q y e

/-- The entire normalized incoming coefficient, before its common factor. -/
noncomputable def shortcutIncomingTotal (s : ℝ) (y : ℕ) : ℝ :=
  ∑' j : ℕ, shortcutIncomingTerm s y j

private theorem shortcutIncomingBaseExponent_pos (y : ℕ) : 0 < shortcutIncomingBaseExponent y := by
  unfold shortcutIncomingBaseExponent
  split_ifs <;> decide

/-- The geometrically decreasing physical weights give absolute convergence. -/
theorem shortcutIncomingTerm_abs_summable {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : 0 < y) : Summable (fun j => |shortcutIncomingTerm s y j|) := by
  let q := (2 : ℝ)^(-s)
  let e₀ := shortcutIncomingBaseExponent y
  let w := shortcutIncomingWeight s q y
  have he₀ : 0 < e₀ := shortcutIncomingBaseExponent_pos y
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 9 / 25 := shortcutIncomingDyadicBase_le hs
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hq₂ : q^2 < 1 := (pow_le_pow_left₀ hq.le hq' 2).trans_lt (by norm_num)
  have hweight (j : ℕ) : w (e₀ + 2 * j) ≤ (q^2)^j * w e₀ := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = w (e₀ + 2 * j + 2) := by congr 1
        _ ≤ q^2 * w (e₀ + 2 * j) :=
          shortcutIncomingWeight_add_two_le hs₁ hq hy (show 0 < e₀ + 2 * j by omega)
        _ ≤ q^2 * ((q^2)^j * w e₀) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hcoeff (r : ℕ) : |shortcutIncomingCoefficient q r| ≤ 2 := by
    unfold shortcutIncomingCoefficient
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hq, hq']
  have hgeom : Summable (fun j : ℕ => (2 * w e₀) * (q^2)^j) :=
    (summable_geometric_of_lt_one (by positivity) hq₂).mul_left _
  apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _ hgeom
  intro j
  have hw : 0 < w (e₀ + 2 * j) := shortcutIncomingWeight_pos hq hy (by omega)
  change |shortcutIncomingCoefficient q (shortcutIncomingPredecessor y (e₀+2*j) % 3) *
      w (e₀ + 2 * j)| ≤ _
  rw [abs_mul, abs_of_pos hw]
  calc
    _ ≤ 2 * w (e₀ + 2 * j) := mul_le_mul_of_nonneg_right (hcoeff _) hw.le
    _ ≤ 2 * ((q^2)^j * w e₀) := mul_le_mul_of_nonneg_left (hweight j) (by norm_num)
    _ = _ := by ring

private theorem shortcutIncomingTerm_summable {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : 0 < y) : Summable (shortcutIncomingTerm s y) :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using shortcutIncomingTerm_abs_summable hs hy)

theorem shortcutIncomingActualBlock_eq_terms (s : ℝ) (y k : ℕ) :
    shortcutIncomingActualBlock s y k = shortcutIncomingTerm s y (3*k) +
      shortcutIncomingTerm s y (3*k+1) + shortcutIncomingTerm s y (3*k+2) := by
  unfold shortcutIncomingActualBlock shortcutIncomingTerm
  dsimp
  have he₀ : shortcutIncomingBaseExponent y + 2*(3*k) = shortcutIncomingBaseExponent y + 6*k := by omega
  have he₁ : shortcutIncomingBaseExponent y + 2*(3*k+1) = shortcutIncomingBaseExponent y + 6*k+2 := by omega
  have he₂ : shortcutIncomingBaseExponent y + 2*(3*k+2) = shortcutIncomingBaseExponent y + 6*k+4 := by omega
  rw [he₀, he₁, he₂]

theorem shortcutIncomingActualBlock_summable {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : 0 < y) : Summable (shortcutIncomingActualBlock s y) := by
  have hf := shortcutIncomingTerm_summable hs hy
  have hsub (r : ℕ) : Summable (fun k : ℕ => shortcutIncomingTerm s y (3*k+r)) :=
    hf.comp_injective (by
      intro k l h
      change 3 * k + r = 3 * l + r at h
      omega)
  exact (((hsub 0).add (hsub 1)).add (hsub 2)).congr
    (fun k => (shortcutIncomingActualBlock_eq_terms s y k).symm)

/-- The absolutely convergent series is exactly the sum over the blocks. -/
theorem shortcutIncomingTotal_eq_tsum_blocks {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : 0 < y) :
    shortcutIncomingTotal s y = ∑' k : ℕ, shortcutIncomingActualBlock s y k := by
  let f := shortcutIncomingTerm s y
  let e := (Nat.divModEquiv 3).symm
  have hf : Summable f := shortcutIncomingTerm_summable hs hy
  calc
    _ = ∑' q : ℕ × Fin 3, f (e q) := (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' j : Fin 3, f (e (k,j)) := (hf.comp_injective e.injective).tsum_prod
    _ = ∑' k : ℕ, ∑ j : Fin 3, f (k*3+j) := by simp [e, tsum_fintype]
    _ = _ := by
      apply tsum_congr
      intro k
      rw [Fin.sum_univ_three, shortcutIncomingActualBlock_eq_terms]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, Nat.mul_comm k 3, f]

/-- Every odd target coprime to three has strictly positive incoming
coefficient exactly in residue four or eight modulo nine. -/
theorem shortcutIncomingTotal_sign {s : ℝ} {y : ℕ}
    (hs : (3 / 2 : ℝ) ≤ s) (hy : Odd y) (hu : y % 3 ≠ 0) :
    (0 < shortcutIncomingTotal s y ↔ y % 9 = 4 ∨ y % 9 = 8) ∧
      (shortcutIncomingTotal s y < 0 ↔ ¬ (y % 9 = 4 ∨ y % 9 = 8)) := by
  rw [shortcutIncomingTotal_eq_tsum_blocks hs hy.pos]
  have hsum := shortcutIncomingActualBlock_summable hs hy.pos
  by_cases h : y % 9 = 4 ∨ y % 9 = 8
  · have hp (k : ℕ) : 0 < shortcutIncomingActualBlock s y k :=
      (shortcutIncomingActualBlock_sign hs hy hu k).1.mpr h
    have ht := hsum.tsum_pos (fun k => (hp k).le) 0 (hp 0)
    simp [h, ht, not_lt_of_ge ht.le]
  · have hn (k : ℕ) : shortcutIncomingActualBlock s y k < 0 :=
      (shortcutIncomingActualBlock_sign hs hy hu k).2.mpr h
    have ht := hsum.neg.tsum_pos (fun k => neg_nonneg.mpr (hn k).le) 0 (neg_pos.mpr (hn 0))
    rw [tsum_neg] at ht
    have hneg := neg_pos.mp ht
    simp [h, hneg, not_lt_of_ge hneg.le]

private theorem shortcutIncomingWeight_threeHalves_bounds {q : ℝ} {y e : ℕ}
    (hq : 0 < q) (hy : 0 < y) (he : 0 < e) :
    q^e ≤ shortcutIncomingWeight (3/2) q y e ∧
      shortcutIncomingWeight (3/2) q y e ≤ (17/12 : ℝ) * q^e := by
  let a := 1 - 1 / ((2 : ℝ)^e * (y : ℝ))
  have ha : 0 < a := shortcutIncomingWeight_base_pos hy he
  have hdenom := shortcutIncomingWeight_denom_ge_two hy he
  have hl : (1/2 : ℝ) ≤ a := by
    have h := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) hdenom
    dsimp [a]
    linarith only [h]
  have hu : a ≤ 1 := sub_le_self _ (by positivity)
  have hv : 1 ≤ a^((1 : ℝ)-3/2) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos ha hu (by norm_num : (1 : ℝ)-3/2 ≤ 0)
  have hA : a^((1 : ℝ)-3/2) ≤ (1/2 : ℝ)^((1 : ℝ)-3/2) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hl (by norm_num)
  have hsq : ((1/2 : ℝ)^((1 : ℝ)-3/2))^2 = 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2),
      show ((1 : ℝ)-3/2)*((2 : ℕ) : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  have hcap : (1/2 : ℝ)^((1 : ℝ)-3/2) ≤ 17/12 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [hsq]
    norm_num
  change q^e ≤ q^e * a^((1 : ℝ)-3/2) ∧ q^e * a^((1 : ℝ)-3/2) ≤ (17/12 : ℝ) * q^e
  constructor
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (pow_nonneg hq.le e)
  · rw [mul_comm (17/12 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hA.trans hcap) (pow_nonneg hq.le e)

/-- Two uniform quantitative envelopes for the normalized coefficient at
three halves. Seed zero includes residue five, and seed two is residues four
and eight. -/
theorem shortcutIncomingTotal_threeHalves_envelopes {y : ℕ} (hy : Odd y) (hu : y % 3 ≠ 0) :
    let q := (2 : ℝ)^(-(3/2 : ℝ))
    let e₀ := shortcutIncomingBaseExponent y
    (shortcutIncomingResidueSeed (y % 9) = 0 →
      shortcutIncomingTotal (3/2) y ≤ (-(125/96 : ℝ) * q^e₀) / (1-q^6)) ∧
    (shortcutIncomingResidueSeed (y % 9) = 2 →
      shortcutIncomingTotal (3/2) y ≤ ((85/36 : ℝ) * q^e₀) / (1-q^6)) := by
  let s : ℝ := 3/2
  let q := (2 : ℝ)^(-s)
  let e₀ := shortcutIncomingBaseExponent y
  let w := shortcutIncomingWeight s q y
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 9/25 := shortcutIncomingDyadicBase_le (s := s) le_rfl
  have hq₂ : q^2 = 1/8 := shortcutIncomingDyadicBase_threeHalves_sq
  have hqfloor : (1/3 : ℝ) ≤ q := by
    apply (sq_le_sq₀ (by norm_num) hq.le).mp
    rw [hq₂]
    norm_num
  have hq₆ : q^6 < 1 := (pow_le_pow_left₀ hq.le hq' 6).trans_lt (by norm_num)
  have he₀ := shortcutIncomingBaseExponent_pos y
  have hs₁ : 1 ≤ s := by norm_num [s]
  have hneg₀ : -(1+q) ≤ 0 := by linarith only [hq]
  have hneg₁ : 2*q-1 ≤ 0 := by linarith only [hq']
  have hsum (C : ℝ) (h : ∀ k : ℕ, shortcutIncomingActualBlock s y k ≤ C*(q^6)^k) :
      shortcutIncomingTotal s y ≤ C/(1-q^6) := by
    have hf := shortcutIncomingActualBlock_summable (s := s) le_rfl hy.pos
    have hg : Summable (fun k : ℕ => C*(q^6)^k) :=
      (summable_geometric_of_lt_one (by positivity) hq₆).mul_left C
    rw [shortcutIncomingTotal_eq_tsum_blocks (s := s) le_rfl hy.pos]
    calc
      _ ≤ ∑' k : ℕ, C*(q^6)^k := hf.tsum_le_tsum h hg
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq₆]; ring
  change (shortcutIncomingResidueSeed (y % 9) = 0 →
      shortcutIncomingTotal s y ≤ (-(125/96 : ℝ) * q^e₀) / (1-q^6)) ∧
    (shortcutIncomingResidueSeed (y % 9) = 2 →
      shortcutIncomingTotal s y ≤ ((85/36 : ℝ) * q^e₀) / (1-q^6))
  constructor
  · intro hseed
    apply hsum
    intro k
    let e := e₀ + 6*k
    have he : 0 < e := by dsimp [e]; omega
    have hw₀ := shortcutIncomingWeight_pos (s := s) hq hy.pos he
    have hw₁ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e+2 by omega)
    have hw₂ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e+4 by omega)
    have hstep₁ := shortcutIncomingWeight_add_two_le hs₁ hq hy.pos he
    have hstep₂ := shortcutIncomingWeight_add_two_le hs₁ hq hy.pos (show 0 < e+2 by omega)
    have hsmall : w (e+4) ≤ (1/64 : ℝ) * w e := by
      calc
        _ ≤ q^2 * w (e+2) := hstep₂
        _ ≤ q^2 * (q^2 * w e) := mul_le_mul_of_nonneg_left hstep₁ (by positivity)
        _ = _ := by rw [hq₂]; ring
    have hA := mul_le_mul_of_nonneg_right (show -(1+q) ≤ (-4/3 : ℝ) by linarith only [hqfloor]) hw₀.le
    have hB := mul_nonpos_of_nonpos_of_nonneg hneg₁ hw₁.le
    have hC := mul_le_mul_of_nonneg_right (show 2-q ≤ (2 : ℝ) by linarith only [hq]) hw₂.le
    calc
      _ ≤ -(125/96 : ℝ) * w e := by
        rw [shortcutIncomingActualBlock_eq_weighted_cycle s y k hu, hseed]
        norm_num [shortcutIncomingBlock, shortcutIncomingCoefficient]
        linarith only [hA, hB, hC, hsmall]
      _ ≤ -(125/96 : ℝ) * q^e := mul_le_mul_of_nonpos_left
        (shortcutIncomingWeight_threeHalves_bounds hq hy.pos he).1 (by norm_num)
      _ = _ := by dsimp [e]; rw [pow_add, pow_mul]; ring
  · intro hseed
    apply hsum
    intro k
    let e := e₀ + 6*k
    have he : 0 < e := by dsimp [e]; omega
    have hw₀ := shortcutIncomingWeight_pos (s := s) hq hy.pos he
    have hw₁ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e+2 by omega)
    have hw₂ := shortcutIncomingWeight_pos (s := s) hq hy.pos (show 0 < e+4 by omega)
    have hA := mul_le_mul_of_nonneg_right (show 2-q ≤ (5/3 : ℝ) by linarith only [hqfloor]) hw₀.le
    have hB := mul_nonpos_of_nonpos_of_nonneg hneg₀ hw₁.le
    have hC := mul_nonpos_of_nonpos_of_nonneg hneg₁ hw₂.le
    calc
      _ ≤ (5/3 : ℝ) * w e := by
        rw [shortcutIncomingActualBlock_eq_weighted_cycle s y k hu, hseed]
        norm_num [shortcutIncomingBlock, shortcutIncomingCoefficient]
        linarith only [hA, hB, hC]
      _ ≤ (5/3 : ℝ) * ((17/12 : ℝ) * q^e) := mul_le_mul_of_nonneg_left
        (shortcutIncomingWeight_threeHalves_bounds hq hy.pos he).2 (by norm_num)
      _ = _ := by dsimp [e]; rw [pow_add, pow_mul]; ring

#print axioms shortcutIncomingPredecessor_odd_hit
#print axioms shortcutIncomingPredecessor_residue_cycle
#print axioms shortcutIncomingBlock_sign
#print axioms shortcutIncomingWeight_pos
#print axioms shortcutIncomingWeight_add_two_le
#print axioms shortcutIncomingDyadicBase_le
#print axioms shortcutIncomingActualBlock_sign
#print axioms shortcutIncomingTerm_abs_summable
#print axioms shortcutIncomingActualBlock_eq_terms
#print axioms shortcutIncomingActualBlock_summable
#print axioms shortcutIncomingTotal_eq_tsum_blocks
#print axioms shortcutIncomingTotal_sign
#print axioms shortcutIncomingTotal_threeHalves_envelopes

end CollatzConjecture
