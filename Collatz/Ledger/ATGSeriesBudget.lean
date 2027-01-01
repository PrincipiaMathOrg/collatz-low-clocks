import Collatz.Ledger.ATGFixedCopy
import Mathlib.Data.Nat.Log

/-!
# Rank budget of the prescribed first-exit series

Date t = i+1 uses the schedule from §2 of the layers construction.
Each projected column is indexed by its low residue and its high block.
The final incomplete block issue is excluded by a divisibility proof.
-/

namespace CollatzConjecture.ATGSeriesBudget
noncomputable section

open Finset

def columns (k : ℕ) : ℕ := 2^(k-5)

def w (k t : ℕ) : ℕ :=
  min (64 * 2^Nat.clog 2 (t*(t+1))) (256 * 2^((k-13-t)/2))

theorem w_pos (k t : ℕ) : 0 < w k t := by
  unfold w
  exact lt_min (by positivity) (by positivity)

theorem w_le (k t : ℕ) : w k t ≤ ATGFirstExitTrim.width k t := by
  refine (min_le_right _ _).trans ?_
  unfold ATGFirstExitTrim.width
  gcongr
  omega

theorem column_eq {k : ℕ} (hk : 14 ≤ k) : 32 * columns k = 2^k := by
  rw [columns, show 32 = (2:ℕ)^5 by decide, ← pow_add, show 5+(k-5)=k by omega]

theorem base_dvd {k : ℕ} (hk : 14 ≤ k) : 32 ∣ columns k := by
  rw [columns, show 32 = (2:ℕ)^5 by decide]
  exact pow_dvd_pow _ (by omega)

theorem period_dvd {k t : ℕ} (hk : 14 ≤ k) (ht : t ≤ k-13) :
    2^t*w k t ∣ columns k := by
  unfold w columns
  rcases le_total (64 * (2:ℕ)^Nat.clog 2 (t*(t+1))) (256 * 2^((k-13-t)/2)) with ha | hb
  · rw [min_eq_left ha, show 64 = (2:ℕ)^6 by decide, ← pow_add, ← pow_add]
    rw [show 64 = (2:ℕ)^6 by decide, show 256 = (2:ℕ)^8 by decide,
        ← pow_add, ← pow_add, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at ha
    exact pow_dvd_pow _ (by omega)
  · rw [min_eq_right hb, show 256 = (2:ℕ)^8 by decide, ← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by omega)

def early (i : ℕ) : ℝ := 1 / (((i:ℝ)+1)*((i:ℝ)+2))
def late (i : ℕ) : ℝ := 1 / (2:ℝ)^(i/2)

theorem early_sum (d : ℕ) :
    ∑ i ∈ range d, early i = 1 - 1/((d:ℝ)+1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ, ih, early, Nat.cast_succ, add_assoc (d:ℝ) 1 1,
      show (1:ℝ)+1=2 by norm_num]
    field_simp
    ring

theorem late_sum (d : ℕ) :
    ∑ i ∈ range d, late i ≤ 4 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · norm_num
    · norm_num [late]
    · rw [sum_range_succ', sum_range_succ']
      have step (i : ℕ) : late (i+1+1) = late i / 2 := by
        rw [late, late, show (i+1+1)/2 = i/2+1 by omega, pow_succ]
        ring
      simp_rw [step]
      rw [← sum_div]
      norm_num [show late 1=1 by norm_num [late], show late 0=1 by norm_num [late]]
      linarith [ih d (by omega)]

theorem late_reverse (d : ℕ) :
    ∑ i ∈ range d, late (d-(i+1)) = ∑ i ∈ range d, late i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', sum_range_succ _ d, ← ih]
    simp [Nat.succ_sub_succ_eq_sub]

theorem price (k i : ℕ) :
    1 / (w k (i+1) : ℝ) ≤ early i / 64 + late (k-13-(i+1)) / 256 := by
  have h₁ : 1 / ((64 * 2^Nat.clog 2 ((i+1)*(i+1+1)) : ℕ) : ℝ) ≤ early i / 64 := by
    have hl := Nat.le_pow_clog (by decide : 1 < 2) ((i+1)*(i+1+1))
    have hl' : ((i:ℝ)+1)*((i:ℝ)+2) ≤ (2:ℝ)^Nat.clog 2 ((i+1)*(i+1+1)) := by
      rw [show (i:ℝ)+2 = i+1+1 by ring]
      exact_mod_cast hl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, early, div_div]
    rw [mul_comm (64:ℝ)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hl' (by norm_num))
  have h₂ : 1 / ((256 * 2^((k-13-(i+1))/2) : ℕ) : ℝ) = late (k-13-(i+1)) / 256 := by
    simp only [late, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  unfold w
  rcases le_total (64 * (2:ℕ)^Nat.clog 2 ((i+1)*(i+1+1))) (256 * 2^((k-13-(i+1))/2)) with a | b
  · rw [min_eq_left a]
    exact h₁.trans (le_add_of_nonneg_right (by unfold late; positivity))
  · rw [min_eq_right b, h₂]
    exact le_add_of_nonneg_left (by unfold early; positivity)

theorem price_sum (k : ℕ) :
    ∑ i ∈ range (k-13), 1 / (w k (i+1) : ℝ) ≤ 1/32 := by
  apply (sum_le_sum (fun i _ => price k i)).trans
  rw [sum_add_distrib, ← sum_div, ← sum_div, early_sum, late_reverse]
  have hp : 0 ≤ 1/(((k-13 : ℕ):ℝ)+1) := by positivity
  linarith [late_sum (k-13)]

abbrev Block (N t a : ℕ) := Fin (2^t) × Fin (N/(2^t*a))
abbrev Base (k : ℕ) := Fin (columns k / 32)
abbrev Corrections (k : ℕ) :=
  (i : Fin (k-13)) × Block (columns k) (i.val+1) (w k (i.val+1))

theorem block_size (N t a : ℕ) (ha : 0 < a) :
    (Fintype.card (Block N t a) : ℝ) ≤ (N:ℝ)*(1/(a:ℝ)) := by
  rw [one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (a:ℝ))]
  have h : Fintype.card (Block N t a) * a ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (2^t), mul_assoc]
    exact Nat.div_mul_le_self _ _
  exact_mod_cast h

theorem corrections_size (k : ℕ) :
    (Fintype.card (Corrections k) : ℝ) ≤ (columns k:ℝ)*(1/32) := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  have h := mul_le_mul_of_nonneg_left (price_sum k) (by positivity : (0:ℝ) ≤ columns k)
  apply le_trans _ h
  rw [← Fin.sum_univ_eq_sum_range, mul_sum]
  exact sum_le_sum (fun i _ => block_size _ _ _ (w_pos k (i.val+1)))

theorem budget (k : ℕ) :
    16 * (Fintype.card (Base k) + Fintype.card (Corrections k)) ≤ columns k := by
  have h : (Fintype.card (Base k) : ℝ) * 32 ≤ columns k := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.div_mul_le_self (columns k) 32
  have hall : 16*((Fintype.card (Base k):ℝ)+Fintype.card (Corrections k)) ≤ columns k := by
    linarith [corrections_size k]
  exact_mod_cast hall

variable {k N t a : ℕ}

/-- Low bits below bit t and high bits after the cleared block. -/
def project (ha : 0 < a) (hd : 2^t*a ∣ N) (j : Fin N) : Block N t a :=
  (⟨j.val%2^t, Nat.mod_lt _ (by positivity)⟩, ⟨j.val/(2^t*a), by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^t*a), Nat.div_mul_cancel hd]
    exact j.isLt⟩)

/-- First column in a projected group. -/
def col (ha : 0 < a) (u : Block N t a) : Fin N :=
  ⟨u.1.val + (2^t*a)*u.2.val, by
    have hi : (2^t*a)*(u.2.val+1) ≤ N := by
      apply (Nat.mul_le_mul_left _ u.2.isLt).trans
      exact Nat.mul_div_le _ _
    have h : 2^t ≤ 2^t*a := Nat.le_mul_of_pos_right _ ha
    have lo := u.1.isLt
    rw [Nat.mul_succ] at hi
    omega⟩

theorem offset (ha : 0 < a) (hd : 2^t*a ∣ N) (j : Fin N) :
    j.val = (col ha (project ha hd j)).val + 2^t*((j.val/2^t)%a) := by
  simp only [col, project, ← Nat.div_div_eq_div_mul]
  calc
    _ = j.val%2^t + 2^t*(j.val/2^t) := (Nat.mod_add_div _ _).symm
    _ = j.val%2^t + 2^t*((j.val/2^t)%a + a*(j.val/2^t/a)) := by
      rw [Nat.mod_add_div (j.val/2^t) a]
    _ = _ := by ring

def clear (t a j : ℕ) : ℕ := j - 2^t*((j/2^t)%a)

theorem col_project (ha : 0 < a) (hd : 2^t*a ∣ N) (j : Fin N) :
    (col ha (project ha hd j)).val = clear t a j.val := by
  unfold clear
  have := offset ha hd j
  omega

def base (hk : 14 ≤ k) (j : Fin (columns k)) : Base k :=
  ⟨j.val/32, by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 32), Nat.div_mul_cancel (base_dvd hk)]
    exact j.isLt⟩

theorem base_clear (hk : 14 ≤ k) (j : Fin (columns k)) :
    32*(base hk j).val = clear 0 32 j.val := by
  simp only [base, clear, pow_zero, Nat.div_one, one_mul]
  have := Nat.mod_add_div j.val 32
  omega

def index (hk : 14 ≤ k) (i : Fin (k-13)) (j : Fin (columns k)) :=
  project (w_pos k (i.val+1)) (period_dvd hk (show i.val+1 ≤ k-13 from i.isLt)) j

def groups (hk : 14 ≤ k) : ATGFirstExitTrim.Groups k (columns k) (Base k) (Corrections k) where
  base := base hk
  member c j := c.2 = index hk c.1 j
  date c := c.1.val+1
  col c := col (w_pos k (c.1.val+1)) c.2
  bound c := c.1.isLt
  unique := by
    rintro ⟨i, u⟩ ⟨r, v⟩ j hu hv he
    have hir : i = r := Fin.ext (Nat.succ.inj he)
    subst r
    exact congrArg (Sigma.mk i) (hu.trans hv.symm)
  offset := by
    rintro ⟨i, u⟩ j hu
    change u = index hk i j at hu
    subst u
    refine ⟨(j.val/2^(i.val+1))%w k (i.val+1),
      (Nat.mod_lt _ (w_pos _ _)).le.trans (w_le k _), ?_⟩
    exact offset (w_pos k (i.val+1)) (period_dvd hk i.isLt) j

end
end CollatzConjecture.ATGSeriesBudget

#print axioms CollatzConjecture.ATGSeriesBudget.w_pos
#print axioms CollatzConjecture.ATGSeriesBudget.w_le
#print axioms CollatzConjecture.ATGSeriesBudget.column_eq
#print axioms CollatzConjecture.ATGSeriesBudget.base_dvd
#print axioms CollatzConjecture.ATGSeriesBudget.period_dvd
#print axioms CollatzConjecture.ATGSeriesBudget.early_sum
#print axioms CollatzConjecture.ATGSeriesBudget.late_sum
#print axioms CollatzConjecture.ATGSeriesBudget.late_reverse
#print axioms CollatzConjecture.ATGSeriesBudget.price
#print axioms CollatzConjecture.ATGSeriesBudget.price_sum
#print axioms CollatzConjecture.ATGSeriesBudget.block_size
#print axioms CollatzConjecture.ATGSeriesBudget.corrections_size
#print axioms CollatzConjecture.ATGSeriesBudget.budget
#print axioms CollatzConjecture.ATGSeriesBudget.offset
#print axioms CollatzConjecture.ATGSeriesBudget.col_project
#print axioms CollatzConjecture.ATGSeriesBudget.base_clear
