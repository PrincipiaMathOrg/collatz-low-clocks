import Mathlib

/- CDEA winning-window gaps (lean-8de4e42316d7 stage 2),
from n-44a47a04f6. Abstract exact arithmetic only: affine steps
A v=(v-2)/2, C v=(v+c)/2, D v=(3v+c)/2, E v=(3v-2)/2 iterated
from 0 in written chronological order. Family a=g=d=1, e=m=n+4,
V=(3/2)^m; partners at s'=m-1,m,m+1 have counts
(2,0,2,m-1), (1,1,1,m), (0,2,0,m+1). The nine CDEA-minus-partner
gap formulas of n-44a47a04f6 are proved by closed forms, and all
are positive for c<2 above max(8/5-12/(5V), V/(V-1)).
NOT established: ChartAsk/flip realisation, Q(B) consumer,
persistence, Gamma. Stage 1 ECDA elimination is separate. -/

namespace CdeaWindowGaps

noncomputable def stepA (v : ℝ) : ℝ := (v - 2) / 2
noncomputable def stepC (c v : ℝ) : ℝ := (v + c) / 2
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

noncomputable def betaCDEA (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepA^[a] (stepE^[e] ((stepD c)^[d] ((stepC c)^[g] 0)))
noncomputable def betaACDE (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepE^[e] ((stepD c)^[d] ((stepC c)^[g] (stepA^[a] 0)))
noncomputable def betaDEAC (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepC c)^[g] (stepA^[a] (stepE^[e] ((stepD c)^[d] 0)))
noncomputable def betaEACD (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepD c)^[d] ((stepC c)^[g] (stepA^[a] (stepE^[e] 0)))

theorem iterA (a : ℕ) (v : ℝ) :
    stepA^[a] v = (1 / 2 : ℝ) ^ a * v - 2 + 2 * (1 / 2 : ℝ) ^ a := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepA, pow_succ]; ring

theorem iterC (g : ℕ) (c v : ℝ) :
    (stepC c)^[g] v = (1 / 2 : ℝ) ^ g * v + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing v with
  | zero => simp
  | succ g ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepC, pow_succ]; ring

theorem iterD (d : ℕ) (c v : ℝ) :
    (stepD c)^[d] v = (3 / 2 : ℝ) ^ d * v + c * ((3 / 2 : ℝ) ^ d - 1) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepD, pow_succ]; ring

theorem iterE (e : ℕ) (v : ℝ) :
    stepE^[e] v = (3 / 2 : ℝ) ^ e * v - 2 * (3 / 2 : ℝ) ^ e + 2 := by
  induction e generalizing v with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepE, pow_succ]; ring

theorem gap_acde_pred (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaACDE 2 0 2 (n + 3) c
      = -(5 * (3 / 2 : ℝ) ^ (n + 4) / 24) * c
        + 31 * (3 / 2 : ℝ) ^ (n + 4) / 12 - 2 := by
  unfold betaCDEA betaACDE
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem gap_deac_pred (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaDEAC 2 0 2 (n + 3) c
      = (5 * (3 / 2 : ℝ) ^ (n + 4) / 12) * c
        - 2 * (3 / 2 : ℝ) ^ (n + 4) / 3 + 1 := by
  unfold betaCDEA betaDEAC
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem gap_eacd_pred (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaEACD 2 0 2 (n + 3) c
      = (5 * (3 / 2 : ℝ) ^ (n + 4) / 8 - 5 / 4) * c
        - (3 / 2 : ℝ) ^ (n + 4) / 4 + 9 / 4 := by
  unfold betaCDEA betaEACD
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem gap_acde_same (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaACDE 1 1 1 (n + 4) c
      = -(5 * (3 / 2 : ℝ) ^ (n + 4) / 8) * c
        + 7 * (3 / 2 : ℝ) ^ (n + 4) / 4 - 2 := by
  unfold betaCDEA betaACDE
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem gap_deac_same (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaDEAC 1 1 1 (n + 4) c
      = ((3 / 2 : ℝ) ^ (n + 4) / 2 - 1 / 2) * c
        - (3 / 2 : ℝ) ^ (n + 4) / 2 := by
  unfold betaCDEA betaDEAC
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem gap_eacd_same (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaEACD 1 1 1 (n + 4) c
      = (5 * (3 / 2 : ℝ) ^ (n + 4) / 8 - 5 / 4) * c
        - (3 / 2 : ℝ) ^ (n + 4) / 4 := by
  unfold betaCDEA betaEACD
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem gap_acde_succ (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaACDE 0 2 0 (n + 5) c
      = -((3 / 2 : ℝ) ^ (n + 4) / 2) * c
        + 2 * (3 / 2 : ℝ) ^ (n + 4) - 2 := by
  unfold betaCDEA betaACDE
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem gap_deac_succ (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaDEAC 0 2 0 (n + 5) c
      = (5 * (3 / 2 : ℝ) ^ (n + 4) / 8 - 3 / 4) * c
        - (3 / 2 : ℝ) ^ (n + 4) / 4 - 1 / 2 := by
  unfold betaCDEA betaDEAC
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem gap_eacd_succ (n : ℕ) (c : ℝ) :
    betaCDEA 1 1 1 (n + 4) c - betaEACD 0 2 0 (n + 5) c
      = (5 * (3 / 2 : ℝ) ^ (n + 4) / 8 - 3 / 4) * c
        - (3 / 2 : ℝ) ^ (n + 4) / 4 - 1 / 2 := by
  unfold betaCDEA betaEACD
  simp only [iterA, iterC, iterD, iterE]
  rw [pow_add, pow_add]; norm_num; ring

theorem cdea_beats_partners (n : ℕ) (c : ℝ) (hc2 : c < 2)
    (hlow1 : 8 / 5 - 12 / (5 * (3 / 2 : ℝ) ^ (n + 4)) < c)
    (hlow2 : (3 / 2 : ℝ) ^ (n + 4) / ((3 / 2 : ℝ) ^ (n + 4) - 1) < c) :
    betaACDE 2 0 2 (n + 3) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaDEAC 2 0 2 (n + 3) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaEACD 2 0 2 (n + 3) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaACDE 1 1 1 (n + 4) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaDEAC 1 1 1 (n + 4) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaEACD 1 1 1 (n + 4) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaACDE 0 2 0 (n + 5) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaDEAC 0 2 0 (n + 5) c < betaCDEA 1 1 1 (n + 4) c
    ∧ betaEACD 0 2 0 (n + 5) c < betaCDEA 1 1 1 (n + 4) c := by
  set V : ℝ := (3 / 2 : ℝ) ^ (n + 4) with hVdef
  have hV : (81 / 16 : ℝ) ≤ V := by
    rw [hVdef]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (show 4 ≤ n + 4 by omega)
    norm_num at h ⊢; exact h
  have hVpos : (0 : ℝ) < V := by linarith
  have hc1 : (1 : ℝ) < c := by
    have h1 : (1 : ℝ) < V / (V - 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    linarith [hlow2]
  have hkey1 : 8 * V - 12 < 5 * V * c := by
    have h := mul_lt_mul_of_pos_right hlow1
      (show (0 : ℝ) < 5 * V by positivity)
    have heq : (8 / 5 - 12 / (5 * V)) * (5 * V) = 8 * V - 12 := by
      field_simp [hVpos.ne']
    rw [heq] at h
    linarith [h]
  have hkey2 : V < c * (V - 1) := by
    have h := (div_lt_iff₀ (show (0 : ℝ) < V - 1 by linarith)).mp hlow2
    linarith [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [← sub_pos] <;>
    first
      | rw [gap_acde_pred]; nlinarith [mul_pos hVpos (sub_pos.mpr hc2)]
      | rw [gap_deac_pred]; nlinarith [hkey1]
      | rw [gap_eacd_pred]; nlinarith [mul_pos (show (0:ℝ) < 5 * V / 8 - 5 / 4 by linarith) (sub_pos.mpr hc1)]
      | rw [gap_acde_same]; nlinarith [mul_pos hVpos (sub_pos.mpr hc2)]
      | rw [gap_deac_same]; nlinarith [hkey2]
      | rw [gap_eacd_same]; nlinarith [mul_pos (show (0:ℝ) < 5 * V / 8 - 5 / 4 by linarith) (sub_pos.mpr hc1)]
      | rw [gap_acde_succ]; nlinarith [mul_pos hVpos (sub_pos.mpr hc2)]
      | rw [gap_deac_succ]; nlinarith [mul_pos (show (0:ℝ) < 5 * V / 8 - 3 / 4 by linarith) (sub_pos.mpr hc1)]
      | rw [gap_eacd_succ]; nlinarith [mul_pos (show (0:ℝ) < 5 * V / 8 - 3 / 4 by linarith) (sub_pos.mpr hc1)]

end CdeaWindowGaps
