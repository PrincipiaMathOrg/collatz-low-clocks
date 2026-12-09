import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CollatzConjecture.TriplingClockTwoDiscountChart
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev alpha : ℚ := 2/3
abbrev beta : ℚ := 2048/2187
def scale (i j : ℤ) : ℚ := alpha^i * beta^j
def Edge (h i j : ℤ) : Prop := scale i j < 1 ∧ 2+i+7*j ≤ h
/-- Arbitrarily many signed-cycle comparisons are available as equivalences
between labels in the same column and row of the two-cycle diagram. -/
def Joins (h : ℤ) : Prop := ∀ L U : ℤ → Prop,
    (∀ i j, Edge h i j → (L j ↔ U i)) → (L 0 ↔ U 0)

private theorem scale_pos (i j : ℤ) : 0 < scale i j :=
  mul_pos (zpow_pos (by norm_num [alpha]) _) (zpow_pos (by norm_num [beta]) _)
private theorem cut {h i j : ℤ} (low : h ≤ 9) (edge : Edge h i j) : j=1 ↔ i=0 := by
  obtain ⟨cost,divis⟩ := edge
  constructor
  · rintro rfl
    have lower : 0 ≤ i := by
      by_contra! neg
      have smaller := zpow_le_zpow_right_of_le_one₀ (by norm_num : (0:ℚ) < alpha)
        (by norm_num : alpha ≤ 1) (show i ≤ -1 by omega)
      have price := mul_le_mul_of_nonneg_right smaller (by norm_num : (0:ℚ) ≤ beta)
      change alpha^i*beta^(1:ℤ) < 1 at cost
      rw [zpow_one] at cost
      norm_num [alpha,beta] at price cost
      linarith
    omega
  · rintro rfl
    have pos : 0 < j := (zpow_lt_one_iff_right_of_lt_one₀ (by norm_num : (0:ℚ) < beta)
      (by norm_num : beta < 1)).mp (by simpa [scale] using cost)
    omega

theorem joins_iff (h : ℤ) : Joins h ↔ 10 ≤ h := by
  constructor
  · intro join
    by_contra! low
    have labels := join (fun j => j=1) (fun i => i=0) (fun _ _ edge => cut (by omega) edge)
    exact (by decide : (0:ℤ)≠1) (labels.mpr rfl)
  · intro high L U edges
    have l := edges 1 0 (by exact ⟨by norm_num [scale,alpha,beta],by omega⟩)
    have m := edges 1 1 (by exact ⟨by norm_num [scale,alpha,beta],by omega⟩)
    have r := edges 0 1 (by exact ⟨by norm_num [scale,alpha,beta],by omega⟩)
    exact l.trans (m.symm.trans r)

private theorem vTwo : padicValRat 3 (2:ℚ)=0 := by
  have h : padicValRat 3 ((2:ℕ):ℚ) = ↑(multiplicity 3 (2:ℕ)) := padicValRat.of_nat
  rw [multiplicity_eq_zero_of_not_dvd (by decide : ¬3∣(2:ℕ))] at h
  exact h
private theorem vThree : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide)
private theorem value_scale (i j : ℤ) : padicValRat 3 (scale i j) = -i-7*j := by
  have va : padicValRat 3 alpha = -1 := by
    rw [alpha,padicValRat.div (by norm_num) (by norm_num),vTwo,vThree];decide
  have vb : padicValRat 3 beta = -7 := by
    rw [show beta=(2:ℚ)^11/3^7 by norm_num [beta],padicValRat.div (by norm_num) (by norm_num)]
    rw [padicValRat.pow,padicValRat.pow,vTwo,vThree];decide
  rw [scale,padicValRat.mul (zpow_ne_zero _ (by norm_num [alpha])) (zpow_ne_zero _ (by norm_num [beta])),
    padicValRat.zpow,padicValRat.zpow,va,vb]
  ring

/-- Every admitted, strictly cheaper actual gate with this affine centre is
an edge of the optimistic chart. This grants even the edges whose full
raised prices or binary phases might prevent using them. -/
theorem necessary {B c : ℕ} {i j : ℤ} (adm : c%9=1) (cheap : c < B)
    (site : scale i j * (B+8:ℕ) = (c+8:ℕ)) :
    Edge (padicValRat 3 ((B+8:ℕ):ℚ)) i j := by
  have a : (0:ℚ) < (B+8:ℕ) := by positivity
  have smaller : ((c+8:ℕ):ℚ) < (B+8:ℕ) := by exact_mod_cast (show c+8 < B+8 by omega)
  have cost : scale i j < 1 := by
    by_contra! large
    have le := mul_le_mul_of_nonneg_right large a.le
    rw [one_mul,site] at le
    exact (not_lt_of_ge le) smaller
  have vsite := congrArg (padicValRat 3) site
  rw [padicValRat.mul (scale_pos i j).ne' a.ne',value_scale] at vsite
  have div : 9 ∣ c+8 := by omega
  obtain ⟨k,eq⟩ := div
  have kpos : (0:ℚ) < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have v9 : padicValRat 3 (9:ℚ)=2 := by rw [show (9:ℚ)=3^2 by norm_num,padicValRat.pow,vThree];decide
  have qeq : ((c+8:ℕ):ℚ)=9*(k:ℚ) := by exact_mod_cast eq
  rw [qeq,padicValRat.mul (by norm_num) kpos.ne',v9] at vsite
  have vk : 0 ≤ padicValRat 3 (k:ℚ) := zero_le_padicValRat_of_nat k
  exact ⟨cost,by omega⟩

#print axioms joins_iff
#print axioms necessary
end CollatzConjecture.TriplingClockTwoDiscountChart
