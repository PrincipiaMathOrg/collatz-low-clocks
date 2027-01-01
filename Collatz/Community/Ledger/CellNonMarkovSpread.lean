import Mathlib

/-!
Cell non-Markov spread + disjoint-support Dobrushin pair
(lean-63c83baa95a4, source thinking-c 768c slice1 n-f7ec723e7b,
mirror audit/verify_thinking_c_768c_mixing.py).

Within cell (d=0, e=0 mod 8), e2 mod 8 law at g=3 is Q at 0, P at 3
((1-3^3)/2 = -13 = 3 mod 8); at g=5 it is Q at 0, P at 7
((1-3^5)/2 = -121 = 7 mod 8).  TV distance is exactly P.
Averaged chain (g mod 4 uniform in parity): e2-marginal from
(d,e)=(0,0) is supported on {0,3,7} with masses Q, P/2, P/2;
from (0,3) supported on {1,5} with masses Q/2, P+Q/2.  Disjoint
supports give TV = 1, i.e. Dobrushin coefficient 1 for that pair
(the generic lemma applies to the joint (d',e2) rows too, whose
supports are likewise disjoint).  P = log2/log3 is an explicit
hypothesis (0 <= P, P+Q=1), not asserted numerically.
-/

namespace CellNonMarkovSpread

open Finset

/-- Total variation distance on a finite type. -/
noncomputable def tv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i, |p i - q i|

/-- g=3 law of e2 mod 8 from e=0. -/
noncomputable def distG3 (P Q : ℝ) : Fin 8 → ℝ :=
  fun j => if j = 0 then Q else if j = 3 then P else 0

/-- g=5 law of e2 mod 8 from e=0. -/
noncomputable def distG5 (P Q : ℝ) : Fin 8 → ℝ :=
  fun j => if j = 0 then Q else if j = 7 then P else 0

theorem tv_g3_g5 (P Q : ℝ) (hP : 0 ≤ P) :
    tv (distG3 P Q) (distG5 P Q) = P := by
  unfold tv distG3 distG5
  rw [Fin.sum_univ_eight]
  norm_num [abs_of_nonneg hP, abs_of_nonpos (by linarith : -P ≤ 0)]
  ring

/-- Disjoint-support probability masses are at TV distance 1
(Dobrushin coefficient 1 for the pair). -/
theorem tv_eq_one_of_disjoint {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1)
    (hdisj : ∀ i, p i = 0 ∨ q i = 0) :
    tv p q = 1 := by
  unfold tv
  have h : ∀ i, |p i - q i| = p i + q i := by
    intro i
    rcases hdisj i with h0 | h0
    · rw [h0, zero_sub, abs_neg, abs_of_nonneg (hq i), zero_add]
    · rw [h0, sub_zero, abs_of_nonneg (hp i), add_zero]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
    hpsum, hqsum]
  norm_num

/-- Averaged e2-marginal from (d,e) = (0,0): support {0,3,7}. -/
noncomputable def avgRow00 (P Q : ℝ) : Fin 8 → ℝ :=
  fun j => if j = 0 then Q else if j = 3 then P / 2
    else if j = 7 then P / 2 else 0

/-- Averaged e2-marginal from (d,e) = (0,3): support {1,5}. -/
noncomputable def avgRow03 (P Q : ℝ) : Fin 8 → ℝ :=
  fun j => if j = 1 then Q / 2 else if j = 5 then P + Q / 2 else 0

theorem tv_avg_rows (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : P + Q = 1) :
    tv (avgRow00 P Q) (avgRow03 P Q) = 1 := by
  apply tv_eq_one_of_disjoint
  · intro i
    unfold avgRow00
    split_ifs <;> linarith
  · intro i
    unfold avgRow03
    split_ifs <;> linarith
  · unfold avgRow00
    rw [Fin.sum_univ_eight]
    norm_num
    linarith
  · unfold avgRow03
    rw [Fin.sum_univ_eight]
    norm_num
    linarith
  · intro i
    unfold avgRow00 avgRow03
    fin_cases i <;> simp

theorem tv_self {ι : Type*} [Fintype ι] (p : ι → ℝ) : tv p p = 0 := by
  unfold tv
  simp

/-- The averaged rows are distinct laws: cell state (0,0) vs (0,3)
cannot share one e2-marginal, so no cell-only Markov kernel with
these marginals exists. -/
theorem avg_rows_ne (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPQ : P + Q = 1) : avgRow00 P Q ≠ avgRow03 P Q := by
  intro h
  have h1 := tv_avg_rows P Q hP hQ hPQ
  rw [h, tv_self] at h1
  norm_num at h1

#print axioms tv_g3_g5
#print axioms tv_eq_one_of_disjoint
#print axioms tv_avg_rows
#print axioms avg_rows_ne

end CellNonMarkovSpread
