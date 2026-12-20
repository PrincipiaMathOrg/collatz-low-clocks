import Mathlib
import Collatz.Community.Ledger.CdeaDeltaNegOneStage1
import Collatz.Community.Ledger.CdeaDeltaNegOneBox
import Collatz.Community.Ledger.CdeaDeltaNegOneIdent

/-! [lean-c] Assembly for lean-2359edef65d1: delta=-1 CDEA elimination
c in [8/9,2).  With a=r-e, d=k-e, e>=1, some t in [1,min(r,k)] has
cdea((1/2)^a,(1/2)^(e-1),(3/2)^d,(3/2)^e,c) <= partner(t) in
{acde,deac,eacd} at partner counts (r-t,t-1,k-t,t).  Cases: a=0 ACDE
t=e; e=1 DEAC t=1; k>=9,r>=4 ACDE t=4; k>=9,r=3 ACDE t=3 gap;
k<=8,a>=8 DEAC t=e; k<=8,a<=7 finite box (196).  Via
CdeaDeltaNegOneIdent these expressions are iterated affine block
steps; matching step constants to the project beta definition is the
caller's explicit hypothesis.  Abstract only, no ChartAsk claim.
Mirror: audit/gen_lean_c_2359_assembly.py. -/

namespace CollatzConjecture.CdeaDeltaNegOneAssembly
open CollatzConjecture.CdeaDeltaNegOneStage1
open CollatzConjecture.CdeaDeltaNegOneBox

set_option maxHeartbeats 0 in
theorem cdea_le_partner (a e d : ℕ) (he : 1 ≤ e) {c : ℝ}
    (hc1 : 8 / 9 ≤ c) (hc2 : c < 2) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ a + e ∧ t ≤ e + d ∧
      (cdea ((1/2 : ℝ)^a) ((1/2 : ℝ)^(e-1)) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
        ≤ acde ((1/2 : ℝ)^(a+e-t)) ((1/2 : ℝ)^(t-1)) ((3/2 : ℝ)^(e+d-t)) ((3/2 : ℝ)^t) c ∨
       cdea ((1/2 : ℝ)^a) ((1/2 : ℝ)^(e-1)) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
        ≤ deac ((1/2 : ℝ)^(a+e-t)) ((1/2 : ℝ)^(t-1)) ((3/2 : ℝ)^(e+d-t)) ((3/2 : ℝ)^t) c ∨
       cdea ((1/2 : ℝ)^a) ((1/2 : ℝ)^(e-1)) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
        ≤ eacd ((1/2 : ℝ)^(a+e-t)) ((1/2 : ℝ)^(t-1)) ((3/2 : ℝ)^(e+d-t)) ((3/2 : ℝ)^t) c) := by
  have hUV : (3/2 : ℝ)^d * (3/2 : ℝ)^e = (3/2 : ℝ)^(e+d) := by
    rw [← pow_add]; congr 1; omega
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨e, he, by omega, by omega, Or.inl ?_⟩
    have h1 : 0 + e - e = 0 := by omega
    have h2 : e + d - e = d := by omega
    rw [h1, h2]
    simp only [pow_zero]
    exact le_of_eq acde_eq_cdea_of_X_eq_one.symm
  by_cases he1 : e = 1
  · subst he1
    refine ⟨1, by norm_num, by omega, by omega, Or.inr (Or.inl ?_)⟩
    have h1 : a + 1 - 1 = a := by omega
    have h2 : 1 + d - 1 = d := by omega
    rw [h1, h2]
    norm_num only [Nat.reduceSub, pow_zero, pow_one]
    exact le_of_eq deac_eq_cdea_of_Y_eq_one.symm
  have ha1 : 1 ≤ a := by omega
  have he2 : 2 ≤ e := by omega
  by_cases hk9 : 9 ≤ e + d
  · by_cases hr4 : 4 ≤ a + e
    · refine ⟨4, by norm_num, by omega, by omega, Or.inl ?_⟩
      have hWge : (19683 / 512 : ℝ) ≤ (3/2 : ℝ)^(e+d) := by
        calc (19683 / 512 : ℝ) = (3/2 : ℝ)^9 := by norm_num
          _ ≤ (3/2 : ℝ)^(e+d) :=
            pow_le_pow_right₀ (by norm_num) hk9
      have hUV' : (3/2 : ℝ)^(e+d-4) * (3/2 : ℝ)^4 = (3/2 : ℝ)^(e+d) := by
        rw [← pow_add]; congr 1; omega
      have hy : (1/2 : ℝ)^(4-1) = 1 / 8 := by norm_num
      have hv : (3/2 : ℝ)^4 = 81 / 16 := by norm_num
      rw [hy, acde_eq_closed, hUV', hv]
      have hX : (1/2 : ℝ)^a ≤ 1 / 2 := by
        calc (1/2 : ℝ)^a = (1/2 : ℝ)^1 * (1/2 : ℝ)^(a-1) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (1/2 : ℝ)^1 * 1 :=
              mul_le_mul_of_nonneg_left
                (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = 1 / 2 := by norm_num
      have hle := cdea_le_cW (X := (1/2 : ℝ)^a) (Y := (1/2 : ℝ)^(e-1))
        (U := (3/2 : ℝ)^d) (V := (3/2 : ℝ)^e) (c := c)
        (by positivity) hX (by positivity) (by linarith)
        (by positivity) (by positivity)
      rw [hUV] at hle
      exact le_trans hle (le_of_lt (acde4_gt_cW (by positivity) hWge hc1 hc2))
    · have ha : a = 1 := by omega
      have he' : e = 2 := by omega
      subst ha; subst he'
      refine ⟨3, by norm_num, by norm_num, by omega, Or.inl ?_⟩
      have hWge : (243 / 32 : ℝ) ≤ (3/2 : ℝ)^(2+d) := by
        calc (243 / 32 : ℝ) = (3/2 : ℝ)^5 := by norm_num
          _ ≤ (3/2 : ℝ)^(2+d) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
      have hUV' : (3/2 : ℝ)^(2+d-3) * (3/2 : ℝ)^3 = (3/2 : ℝ)^(2+d) := by
        rw [← pow_add]; congr 1; omega
      have hUV2 : (3/2 : ℝ)^d * (3/2 : ℝ)^2 = (3/2 : ℝ)^(2+d) := by
        rw [← pow_add]; congr 1; omega
      rw [acde_eq_closed, cdea_eq_closed, hUV', hUV2]
      norm_num only [Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one]
      have hgap := acde3_gap hWge hc1
      ring_nf
      ring_nf at hgap
      linarith
  · have hk8 : e + d ≤ 8 := by omega
    by_cases ha8 : 8 ≤ a
    · refine ⟨e, he, by omega, by omega, Or.inr (Or.inl ?_)⟩
      have h1 : a + e - e = a := by omega
      have h2 : e + d - e = d := by omega
      rw [h1, h2]
      have hX : (1/2 : ℝ)^a ≤ 1 / 256 := by
        calc (1/2 : ℝ)^a = (1/2 : ℝ)^8 * (1/2 : ℝ)^(a-8) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (1/2 : ℝ)^8 * 1 :=
              mul_le_mul_of_nonneg_left
                (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = 1 / 256 := by norm_num
      have hY : (1/2 : ℝ)^(e-1) ≤ 1 / 2 := by
        calc (1/2 : ℝ)^(e-1) = (1/2 : ℝ)^1 * (1/2 : ℝ)^(e-2) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (1/2 : ℝ)^1 * 1 :=
              mul_le_mul_of_nonneg_left
                (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = 1 / 2 := by norm_num
      have hWle : (3/2 : ℝ)^(e+d) ≤ 6561 / 256 := by
        calc (3/2 : ℝ)^(e+d) ≤ (3/2 : ℝ)^8 :=
              pow_le_pow_right₀ (by norm_num) hk8
          _ = 6561 / 256 := by norm_num
      have hpos : 0 < deac ((1/2 : ℝ)^a) ((1/2 : ℝ)^(e-1)) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c
          - cdea ((1/2 : ℝ)^a) ((1/2 : ℝ)^(e-1)) ((3/2 : ℝ)^d) ((3/2 : ℝ)^e) c := by
        rw [deac_sub_cdea, hUV]
        exact deac_gt_cdea (by positivity) hX hY (by positivity)
          (by positivity) hWle hc1 hc2
      linarith
    · have ha7 : a ≤ 7 := by omega
      have he8 : e ≤ 8 := by omega
      have hd6 : d ≤ 6 := by omega
      interval_cases a <;> interval_cases e <;> interval_cases d
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_1_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_1_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_1_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_1_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_1_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_1_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_2_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_2_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_2_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_2_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_2_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_2_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_2_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inr ?_)⟩
        convert box_2_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨3, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_2_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_3_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_3_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_4_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_4_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_5_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_5_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_6_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_6_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_2_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_2_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_2_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_2_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_2_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_2_5 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_2_6 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_3_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_3_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_3_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_3_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_3_4 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_3_5 hc1 hc2.le using 2 <;> norm_num
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inr (Or.inl ?_)⟩
        convert box_7_4_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_4_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_4_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_4_3 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_4_4 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_5_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_5_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_5_2 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_5_3 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_6_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_6_1 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_6_2 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_7_0 hc1 hc2.le using 2 <;> norm_num
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_7_1 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · refine ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ?_⟩
        convert box_7_8_0 hc1 hc2.le using 2 <;> norm_num
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega

end CollatzConjecture.CdeaDeltaNegOneAssembly
