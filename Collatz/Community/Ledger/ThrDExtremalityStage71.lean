import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage70

/-! Stage 71 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): instantiate the lattice relations in part-goal
parameters.  With zstar = (3/2)^(3+t) / 2^(D+2) (equivalently
(9/4)(3/2)^(1+t)2^-(D+2), in (2,3]), the (2,1) quantity
zp = ((3/2)^2 (3/2)^d)(1/2)^(2+D) equals (3/2)^(d-1-t) zstar,
discharging the stage 69 lattice hypothesis, and the (3,1)
quantity z3 = ((3/2)^3 (3/2)^d)(1/2)^(3+D) equals
(3/4)(3/2)^(d-1-t) zstar.  From z3 > 2 and zstar in (2,3] the
stage 70 (3,1) case split follows: zstar > 8/3 forces the lattice
exponent >= 0 and z3 >= 3 zstar/4, while zstar <= 8/3 forces
exponent >= 1 and z3 >= 9 zstar/8.  Wrappers give the (2,1)
sandwich at thr <= c and the (3,1) sandwich with z = zstar, both
with the lattice/case hypotheses discharged.  Remaining: the
general (s,a) case at thr <= c, assembling all cases in
part-goal parameters (delta >= D, a = r-s etc.), and extremality,
which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage71

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage69
open CollatzConjecture.ThrDExtremalityStage70

theorem zp_s2_lattice (D d t : ℕ) {zstar : ℝ}
    (hz : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2)) :
    ∃ k : ℤ, ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + D)
      = (3 / 2) ^ k * zstar := by
  refine ⟨(d : ℤ) - 1 - t, ?_⟩
  have hpow : (3 / 2 : ℝ) ^ ((d : ℤ) - 1 - t) * (3 / 2) ^ (3 + t)
      = (3 / 2) ^ (d + 2) := by
    rw [← zpow_natCast (3 / 2 : ℝ) (3 + t),
      ← zpow_add₀ (by norm_num : (3 / 2 : ℝ) ≠ 0),
      ← zpow_natCast (3 / 2 : ℝ) (d + 2)]
    congr 1
    push_cast
    ring
  have hL : ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + D)
      = (3 / 2) ^ (d + 2) / 2 ^ (D + 2) := by
    rw [← pow_add, show 2 + d = d + 2 by omega,
      show (1 / 2 : ℝ) ^ (2 + D) = 1 / 2 ^ (D + 2) by
        rw [div_pow, one_pow, show 2 + D = D + 2 by omega]]
    ring
  rw [hz, hL, ← mul_div_assoc, hpow]

theorem z3_lattice (D d t : ℕ) {zstar : ℝ}
    (hz : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2)) :
    ∃ k : ℤ, ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + D)
      = (3 / 4) * (3 / 2) ^ k * zstar := by
  refine ⟨(d : ℤ) - 1 - t, ?_⟩
  have hpow : (3 / 2 : ℝ) ^ ((d : ℤ) - 1 - t) * (3 / 2) ^ (3 + t)
      = (3 / 2) ^ (d + 2) := by
    rw [← zpow_natCast (3 / 2 : ℝ) (3 + t),
      ← zpow_add₀ (by norm_num : (3 / 2 : ℝ) ≠ 0),
      ← zpow_natCast (3 / 2 : ℝ) (d + 2)]
    congr 1
    push_cast
    ring
  have hL : ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + D)
      = (3 / 2) ^ (d + 3) / 2 ^ (D + 3) := by
    rw [← pow_add, show 3 + d = d + 3 by omega,
      show (1 / 2 : ℝ) ^ (3 + D) = 1 / 2 ^ (D + 3) by
        rw [div_pow, one_pow, show 3 + D = D + 3 by omega]]
    ring
  rw [hz, hL]
  have h1 : (3 / 4 : ℝ) * (3 / 2) ^ ((d : ℤ) - 1 - t)
        * ((3 / 2) ^ (3 + t) / 2 ^ (D + 2))
      = (3 / 4) * ((3 / 2) ^ (d + 2) / 2 ^ (D + 2)) := by
    rw [mul_assoc, ← mul_div_assoc, hpow]
  rw [h1, show d + 3 = (d + 2) + 1 by omega, pow_succ,
    show D + 3 = (D + 2) + 1 by omega, pow_succ]
  field_simp
  ring

theorem z3_case {z3 zstar : ℝ} (hzstar : 2 < zstar)
    (hzstar3 : zstar ≤ 3) (hz3 : 2 < z3)
    (h : ∃ k : ℤ, z3 = (3 / 4) * (3 / 2) ^ k * zstar) :
    (8 / 3 < zstar ∧ zstar ≤ 3 ∧ 3 * zstar / 4 ≤ z3)
      ∨ (2 < zstar ∧ zstar ≤ 8 / 3 ∧ 9 * zstar / 8 ≤ z3) := by
  rcases h with ⟨k, hk⟩
  have hzpos : (0 : ℝ) < zstar := by linarith
  by_cases hz : 8 / 3 < zstar
  · left
    refine ⟨hz, hzstar3, ?_⟩
    by_cases hk0 : 0 ≤ k
    · have hge : (1 : ℝ) ≤ (3 / 2) ^ k :=
        one_le_zpow₀ (by norm_num) hk0
      have hle : (3 / 4 : ℝ) * 1 * zstar
          ≤ (3 / 4) * (3 / 2) ^ k * zstar :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (by norm_num)) hzpos.le
      rw [hk]
      linarith
    · have hle : (3 / 2 : ℝ) ^ k ≤ 2 / 3 := by
        calc (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 2 / 3 := by norm_num
      have hle2 : (3 / 4 : ℝ) * (3 / 2) ^ k * zstar
          ≤ (3 / 4) * (2 / 3) * zstar :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by norm_num)) hzpos.le
      rw [hk] at hz3
      linarith
  · right
    have hzle : zstar ≤ 8 / 3 := by linarith
    refine ⟨hzstar, hzle, ?_⟩
    by_cases hk1 : 1 ≤ k
    · have hge : (3 / 2 : ℝ) ≤ (3 / 2) ^ k := by
        calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ (1 : ℤ) := by norm_num
          _ ≤ (3 / 2) ^ k :=
              zpow_le_zpow_right₀ (by norm_num) hk1
      have hle : (3 / 4 : ℝ) * (3 / 2) * zstar
          ≤ (3 / 4) * (3 / 2) ^ k * zstar :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (by norm_num)) hzpos.le
      rw [hk]
      linarith
    · have hle : (3 / 2 : ℝ) ^ k ≤ 1 := by
        calc (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) ^ (0 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 := by norm_num
      have hle2 : (3 / 4 : ℝ) * (3 / 2) ^ k * zstar
          ≤ (3 / 4) * 1 * zstar :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by norm_num)) hzpos.le
      rw [hk] at hz3
      linarith

theorem cdea_le_max_sandwich_counts_stage71_s2 (delta d t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) < ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
    betaA 1 (betaE 2 (betaD d c (betaC (2 + delta) c 0)))
      ≤ max (betaE 2 (betaD d c (betaC (2 + delta) c (betaA 1 0))))
          (max (betaC (2 + delta) c (betaA 1 (betaE 2 (betaD d c 0))))
            (betaE (2 + 1) (betaD (d - 1) c
              (betaC (2 + delta + 1) c (betaA 0 0)))))
      ∧ zstar ≤ ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d) * (1 / 2) ^ (2 + delta)
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta))
          + 2 * (3 / 2) ^ 2 - 4)
        / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d)
          - (3 / 2) ^ 2 * (3 / 2) ^ d * (1 / 2) ^ (2 + delta) - (3 / 2) ^ 2))
          ((2 * (3 / 2 : ℝ) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 2 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 2 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) ≤ c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
 := by
  subst hdelta
  exact cdea_le_max_sandwich_counts_stage69_s2 delta d c had hD rfl hzp hWs
    hzstar hzstar3 (zp_s2_lattice delta d t hzdef) hc

theorem cdea_le_max_sandwich_counts_stage71_s3 (delta d t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : 1 ≤ d) (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : delta = D)
    (hzp : (2 : ℝ) ^ 1
      < ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hc : (80 / 247) / 2 ^ D ≤ c) :
    betaA 1 (betaE 3 (betaD d c (betaC (3 + delta) c 0)))
      ≤ max (betaE 3 (betaD d c (betaC (3 + delta) c (betaA 1 0))))
          (max (betaC (3 + delta) c (betaA 1 (betaE 3 (betaD d c 0))))
            (betaE (3 + 1) (betaD (d - 1) c
              (betaC (3 + delta + 1) c (betaA 0 0)))))
      ∧ min ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) ((2 * (3 / 2 : ℝ) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1)
            - 4 * (1 - (1 / 2) ^ 1))
          / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d) * (1 - (1 / 2) ^ 1)
            - (3 / 2) ^ 3 * ((3 / 2 : ℝ) ^ 1 - (1 / 2) ^ 1))) < c ∧ ((2 * ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta))
          + 2 * (3 / 2) ^ 3 - 4)
        / (2 * ((3 / 2) ^ 3 * (3 / 2) ^ d)
          - (3 / 2) ^ 3 * (3 / 2) ^ d * (1 / 2) ^ (3 + delta) - (3 / 2) ^ 3)) < c
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D 
 := by
  subst hdelta
  have hz3 : (2 : ℝ)
      < ((3 / 2 : ℝ) ^ 3 * (3 / 2) ^ d) * (1 / 2) ^ (3 + delta) := by
    simpa using hzp
  exact cdea_le_max_sandwich_counts_stage70_s3 delta d c had hd2 hD rfl hzp
    hWs hWs hzstar hzstar3 hzstar hzstar3 ⟨0, by simp⟩ hc
    (z3_case hzstar hzstar3 hz3 (z3_lattice delta d t hzdef))

#print axioms zp_s2_lattice
#print axioms z3_lattice
#print axioms z3_case
#print axioms cdea_le_max_sandwich_counts_stage71_s2
#print axioms cdea_le_max_sandwich_counts_stage71_s3
end CollatzConjecture.ThrDExtremalityStage71
