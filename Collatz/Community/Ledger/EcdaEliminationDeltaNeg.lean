import Mathlib

/- ECDA elimination for delta <= -1 (lean-8de4e42316d7 stage 1),
from n-aee6460894. Abstract exact arithmetic only: block orders are
the affine steps A v=(v-2)/2, C v=(v+c)/2, D v=(3v+c)/2,
E v=(3v-2)/2 iterated from 0 in the written chronological order.
With X=(1/2)^a, Y=(1/2)^g, U=(3/2)^d, V=(3/2)^e, A0=c+2:
  EACD-ECDA = (1-X)(U(2c-Y*A0)+2-c),
  DEAC-ECDA = A0(1-X)(1-Y)+(U-1)X(-2c+Y(A0*V-2+c)).
Hence g<e and 0<=c<2 give ECDA <= max(EACD,DEAC).
NOT established: delta<=-2 CDEA windows (stage 2, n-44a47a04f6),
ChartAsk/flip realisation, Q(B) consumer, persistence, Gamma. -/

namespace EcdaEliminationDeltaNeg

noncomputable def stepA (v : ℝ) : ℝ := (v - 2) / 2
noncomputable def stepC (c v : ℝ) : ℝ := (v + c) / 2
noncomputable def stepD (c v : ℝ) : ℝ := (3 * v + c) / 2
noncomputable def stepE (v : ℝ) : ℝ := (3 * v - 2) / 2

noncomputable def betaECDA (a g d e : ℕ) (c : ℝ) : ℝ :=
  stepA^[a] ((stepD c)^[d] ((stepC c)^[g] (stepE^[e] 0)))
noncomputable def betaEACD (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepD c)^[d] ((stepC c)^[g] (stepA^[a] (stepE^[e] 0)))
noncomputable def betaDEAC (a g d e : ℕ) (c : ℝ) : ℝ :=
  (stepC c)^[g] (stepA^[a] (stepE^[e] ((stepD c)^[d] 0)))

theorem iterA (a : ℕ) (v : ℝ) :
    stepA^[a] v = (1 / 2 : ℝ) ^ a * v - 2 + 2 * (1 / 2 : ℝ) ^ a := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepA, pow_succ]
      ring

theorem iterC (g : ℕ) (c v : ℝ) :
    (stepC c)^[g] v = (1 / 2 : ℝ) ^ g * v + c * (1 - (1 / 2 : ℝ) ^ g) := by
  induction g generalizing v with
  | zero => simp
  | succ g ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepC, pow_succ]
      ring

theorem iterD (d : ℕ) (c v : ℝ) :
    (stepD c)^[d] v = (3 / 2 : ℝ) ^ d * v + c * ((3 / 2 : ℝ) ^ d - 1) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepD, pow_succ]
      ring

theorem iterE (e : ℕ) (v : ℝ) :
    stepE^[e] v = (3 / 2 : ℝ) ^ e * v - 2 * (3 / 2 : ℝ) ^ e + 2 := by
  induction e generalizing v with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [stepE, pow_succ]
      ring

theorem eacd_sub_ecda (a g d e : ℕ) (c : ℝ) :
    betaEACD a g d e c - betaECDA a g d e c
      = (1 - (1 / 2 : ℝ) ^ a)
        * ((3 / 2 : ℝ) ^ d * (2 * c - (1 / 2 : ℝ) ^ g * (c + 2)) + 2 - c) := by
  unfold betaEACD betaECDA
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem deac_sub_ecda (a g d e : ℕ) (c : ℝ) :
    betaDEAC a g d e c - betaECDA a g d e c
      = (c + 2) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ g)
        + ((3 / 2 : ℝ) ^ d - 1) * (1 / 2 : ℝ) ^ a
          * (-2 * c + (1 / 2 : ℝ) ^ g * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c)) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem ecda_le_max (a g d e : ℕ) (c : ℝ)
    (hge : g < e) (hc0 : 0 ≤ c) (hc2 : c < 2) :
    betaECDA a g d e c
      ≤ max (betaEACD a g d e c) (betaDEAC a g d e c) := by
  have hX0 : (0 : ℝ) < (1 / 2 : ℝ) ^ a := pow_pos (by norm_num) a
  have hX1 : (1 / 2 : ℝ) ^ a ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hY0 : (0 : ℝ) < (1 / 2 : ℝ) ^ g := pow_pos (by norm_num) g
  have hY1 : (1 / 2 : ℝ) ^ g ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hU1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  by_cases hcase : 0 ≤ 2 * c - (1 / 2 : ℝ) ^ g * (c + 2)
  · have hdiff : 0 ≤ betaEACD a g d e c - betaECDA a g d e c := by
      rw [eacd_sub_ecda]
      apply mul_nonneg (by linarith)
      have h1 : 0 ≤ (3 / 2 : ℝ) ^ d
          * (2 * c - (1 / 2 : ℝ) ^ g * (c + 2)) :=
        mul_nonneg (by positivity) hcase
      linarith
    exact le_trans (by linarith) (le_max_left _ _)
  · push_neg at hcase
    have hYA : 2 * c < (1 / 2 : ℝ) ^ g * (c + 2) := by linarith
    have hdU : 0 ≤ -2 * c
        + (1 / 2 : ℝ) ^ g * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c) := by
      rcases Nat.lt_or_ge e 2 with he | he
      · have he1 : e = 1 := by omega
        have hg0 : g = 0 := by omega
        subst he1; subst hg0
        norm_num
        linarith
      · have hV : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ e := by
          have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) he
          norm_num at h ⊢
          exact h
        have hA : (0 : ℝ) < c + 2 := by linarith
        have hpos : (0 : ℝ) < (c + 2) * (3 / 2 : ℝ) ^ e - 2 + c := by
          have hc2nn : (0:ℝ) ≤ c + 2 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hV hc2nn]
        have hYgt : 2 * c / (c + 2) < (1 / 2 : ℝ) ^ g := by
          rw [div_lt_iff₀ hA]
          linarith [hYA]
        have hmul : 2 * c / (c + 2)
              * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c)
            < (1 / 2 : ℝ) ^ g * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c) :=
          mul_lt_mul_of_pos_right hYgt hpos
        have hge2 : 2 * c ≤ 2 * c / (c + 2)
            * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c) := by
          have heq : 2 * c / (c + 2)
                * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c) - 2 * c
              = (2 * c / (c + 2))
                * ((c + 2) * ((3 / 2 : ℝ) ^ e - 1) - 2 + c) := by
            field_simp [hA.ne']
            ring
          have hfac : (0 : ℝ) ≤ (c + 2) * ((3 / 2 : ℝ) ^ e - 1) - 2 + c := by
            have hc2nn2 : (0 : ℝ) ≤ c + 2 := by linarith
            have he54 : (5 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ e - 1 := by linarith
            nlinarith [mul_le_mul_of_nonneg_left he54 hc2nn2]
          have hnonneg : (0 : ℝ) ≤ (2 * c / (c + 2))
              * ((c + 2) * ((3 / 2 : ℝ) ^ e - 1) - 2 + c) :=
            mul_nonneg (by positivity) hfac
          linarith [heq ▸ hnonneg]
        linarith
    have hdiff : 0 ≤ betaDEAC a g d e c - betaECDA a g d e c := by
      rw [deac_sub_ecda]
      apply add_nonneg
      · apply mul_nonneg _ (by linarith)
        exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg (mul_nonneg (by linarith) hX0.le) hdU
    exact le_trans (by linarith) (le_max_right _ _)

end EcdaEliminationDeltaNeg
