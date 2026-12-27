import Mathlib

/- ECDA elimination for delta >= 2 (lean-fafe15e0e595 stage 1),
from n-f5a30c28f6. Abstract exact arithmetic only: block orders are
the affine steps A v=(v-2)/2, C v=(v+c)/2, D v=(3v+c)/2,
E v=(3v-2)/2 iterated from 0 in the written chronological order.
With X=(1/2)^a, Y=(1/2)^g, U=(3/2)^d, V=(3/2)^e:
  EACD-ECDA = (1-X)(U(c(2-Y)-2Y)+2-c).
Established here: that identity, the DEAC-ECDA identity, edge cases
a=0 (equality) and d=0, case (1) c(2-Y)>=2Y giving ECDA<=EACD(s),
and case (2) s>=2, g>=s+2, c(2-Y)<2Y giving ECDA(s)<=DEAC(s+1)
via the affine-in-U partner gap identity.
NOT established: case (3) s=0,1 partner s+min(a,d), the full
max-over-sprime statement, ChartAsk/flip realisation, Q(B)
consumer, persistence, Gamma. -/

namespace EcdaDeltaGe2Stage1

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
        * ((3 / 2 : ℝ) ^ d * (c * (2 - (1 / 2 : ℝ) ^ g)
            - 2 * (1 / 2 : ℝ) ^ g) + 2 - c) := by
  unfold betaEACD betaECDA
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem deac_sub_ecda (a g d e : ℕ) (c : ℝ) :
    betaDEAC a g d e c - betaECDA a g d e c
      = (c + 2) * (1 - (1 / 2 : ℝ) ^ a) * (1 - (1 / 2 : ℝ) ^ g)
        + ((3 / 2 : ℝ) ^ d - 1) * (1 / 2 : ℝ) ^ a
          * (-2 * c + (1 / 2 : ℝ) ^ g
            * ((c + 2) * (3 / 2 : ℝ) ^ e - 2 + c)) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE]
  ring

theorem ecda_eq_eacd_of_a_zero (g d e : ℕ) (c : ℝ) :
    betaECDA 0 g d e c = betaEACD 0 g d e c := by
  have h := eacd_sub_ecda 0 g d e c
  simp at h
  linarith

theorem ecda_le_eacd_of_d_zero (a g e : ℕ) (c : ℝ) (hc : -2 ≤ c) :
    betaECDA a g 0 e c ≤ betaEACD a g 0 e c := by
  have hX1 : (1 / 2 : ℝ) ^ a ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hY1 : (1 / 2 : ℝ) ^ g ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hgap : 0 ≤ betaEACD a g 0 e c - betaECDA a g 0 e c := by
    rw [eacd_sub_ecda]
    have heq : (3 / 2 : ℝ) ^ (0 : ℕ)
          * (c * (2 - (1 / 2 : ℝ) ^ g) - 2 * (1 / 2 : ℝ) ^ g) + 2 - c
        = (1 - (1 / 2 : ℝ) ^ g) * (c + 2) := by
      simp
      ring
    rw [heq]
    exact mul_nonneg (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  linarith

theorem ecda_le_eacd_of_threshold (a g d e : ℕ) (c : ℝ)
    (hc2 : c < 2)
    (hthr : 2 * (1 / 2 : ℝ) ^ g ≤ c * (2 - (1 / 2 : ℝ) ^ g)) :
    betaECDA a g d e c ≤ betaEACD a g d e c := by
  have hX1 : (1 / 2 : ℝ) ^ a ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hU0 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d := by positivity
  have hgap : 0 ≤ betaEACD a g d e c - betaECDA a g d e c := by
    rw [eacd_sub_ecda]
    apply mul_nonneg (by linarith)
    have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ d
        * (c * (2 - (1 / 2 : ℝ) ^ g) - 2 * (1 / 2 : ℝ) ^ g) :=
      mul_nonneg hU0 (by linarith)
    linarith
  linarith

/-- Partner gap DEAC(s+1) - ECDA(s), affine in U = (3/2)^(d'+1),
with X = (1/2)^(a'+1), Y = (1/2)^g, V = (3/2)^s. -/
theorem deac_succ_sub_ecda (a' g d' s : ℕ) (c : ℝ) :
    betaDEAC a' (g + 1) d' (s + 1) c
        - betaECDA (a' + 1) g (d' + 1) s c
      = (1 / 2 : ℝ) ^ (a' + 1)
          * (c * ((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ g
                + (1 / 2 : ℝ) ^ g - 2)
              + 2 * (1 / 2 : ℝ) ^ g * ((3 / 2 : ℝ) ^ s - 1))
          * (3 / 2 : ℝ) ^ (d' + 1)
        + (-(3 / 2) * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (a' + 1)
              * (1 / 2 : ℝ) ^ g * c
            - 3 * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (a' + 1)
              * (1 / 2 : ℝ) ^ g
            + 4 * (1 / 2 : ℝ) ^ (a' + 1) * (1 / 2 : ℝ) ^ g
            + (1 / 2 : ℝ) ^ (a' + 1) * c
            - 2 * (1 / 2 : ℝ) ^ (a' + 1)
            - (1 / 2 : ℝ) ^ g * c / 2 - (1 / 2 : ℝ) ^ g + c + 2) := by
  unfold betaDEAC betaECDA
  simp only [iterA, iterC, iterD, iterE]
  simp only [pow_succ]
  ring

theorem ecda_le_deac_succ_of_s_ge_two (a' g d' s : ℕ) (c : ℝ)
    (hs : 2 ≤ s) (hg : s + 2 ≤ g)
    (hc0 : 0 ≤ c) (hc2 : c < 2)
    (hthr : c * (2 - (1 / 2 : ℝ) ^ g) < 2 * (1 / 2 : ℝ) ^ g) :
    betaECDA (a' + 1) g (d' + 1) s c
      ≤ betaDEAC a' (g + 1) d' (s + 1) c := by
  set X : ℝ := (1 / 2 : ℝ) ^ (a' + 1) with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ g with hYdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  set U : ℝ := (3 / 2 : ℝ) ^ (d' + 1) with hUdef
  have hX0 : 0 < X := pow_pos (by norm_num) _
  have hXhalf : X ≤ 1 / 2 := by
    rw [hXdef, pow_succ]
    have h1 : (1 / 2 : ℝ) ^ a' ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hY0 : 0 < Y := pow_pos (by norm_num) _
  have hY1 : Y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hV0 : 0 < V := pow_pos (by norm_num) _
  have hVge : (9 / 4 : ℝ) ≤ V := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hs
    rw [hVdef]
    norm_num at h ⊢
    exact h
  have hUge : (3 / 2 : ℝ) ≤ U := by
    rw [hUdef, pow_succ]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d' := one_le_pow₀ (by norm_num)
    nlinarith
  -- slope bracket B > 0
  have hB : 0 < c * (V * Y + Y - 2) + 2 * Y * (V - 1) := by
    have hVY : (0 : ℝ) ≤ c * (V * Y) :=
      mul_nonneg hc0 (mul_nonneg hV0.le hY0.le)
    have hYV : 2 * Y * (V - 1) ≥ 2 * Y * (5 / 4) := by
      have h := mul_le_mul_of_nonneg_left
        (show (5 / 4 : ℝ) ≤ V - 1 by linarith)
        (show (0 : ℝ) ≤ 2 * Y by linarith)
      linarith
    nlinarith [hthr, hVY, hYV, hY0]
  have hslope : 0 ≤ X * (c * (V * Y + Y - 2) + 2 * Y * (V - 1)) :=
    mul_nonneg hX0.le hB.le
  -- gap >= value at U = 3/2, which is N/2 > 0
  have hbase : (0 : ℝ) < (3 * X * Y * c + 2 * X * Y - 4 * X * c
      - 4 * X - Y * c - 2 * Y + 2 * c + 4) / 2 := by
    have hdecomp : 3 * X * Y * c + 2 * X * Y - 4 * X * c
          - 4 * X - Y * c - 2 * Y + 2 * c + 4
        = 2 * (1 - X) * (2 - Y)
          + c * ((1 - 2 * X) * (2 - 3 * Y / 2) + Y / 2) := by ring
    have hterm1 : (0 : ℝ) < 2 * (1 - X) * (2 - Y) := by
      apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    have hterm2 : (0 : ℝ) ≤ c * ((1 - 2 * X) * (2 - 3 * Y / 2) + Y / 2) := by
      apply mul_nonneg hc0
      have h := mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * X by linarith)
        (show (0 : ℝ) ≤ 2 - 3 * Y / 2 by linarith)
      linarith
    have hpos : (0 : ℝ) < 3 * X * Y * c + 2 * X * Y - 4 * X * c
        - 4 * X - Y * c - 2 * Y + 2 * c + 4 := by
      rw [hdecomp]
      linarith
    linarith
  have hgap : 0 ≤ betaDEAC a' (g + 1) d' (s + 1) c
      - betaECDA (a' + 1) g (d' + 1) s c := by
    rw [deac_succ_sub_ecda]
    have hmono : X * (c * (V * Y + Y - 2) + 2 * Y * (V - 1)) * (3 / 2)
        ≤ X * (c * (V * Y + Y - 2) + 2 * Y * (V - 1)) * U :=
      mul_le_mul_of_nonneg_left hUge hslope
    have hident : X * (c * (V * Y + Y - 2) + 2 * Y * (V - 1)) * (3 / 2)
          + (-(3 / 2) * V * X * Y * c - 3 * V * X * Y + 4 * X * Y
            + X * c - 2 * X - Y * c / 2 - Y + c + 2)
        = (3 * X * Y * c + 2 * X * Y - 4 * X * c
            - 4 * X - Y * c - 2 * Y + 2 * c + 4) / 2 := by ring
    rw [← hXdef, ← hYdef, ← hVdef, ← hUdef]
    linarith [hmono, hbase, hident]
  linarith

end EcdaDeltaGe2Stage1
