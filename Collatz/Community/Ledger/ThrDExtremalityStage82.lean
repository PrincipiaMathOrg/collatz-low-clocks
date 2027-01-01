import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage81

/-! Stage 82 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): goal-form zstar and r,k assembly.  The part goal
writes zstar = (9/4) * (3/2)^(1+t) / 2^(D+2); since
(9/4) * (3/2) = (3/2)^3 this equals the stage 79/81 lattice form
(3/2)^(3+t) / 2^(D+2).  Existence in (2,3] follows from stage 79,
uniqueness because distinct exponents differ by a factor at
least 3/2, which cannot keep both values in (2,3].  Stage 81 is
then restated with counts a = r - s, d = k - s.  Remaining:
discharging hzp / r <= k / s + 2 <= k in goal parameters and
full beta-order assembly; extremality is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage82

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage79
open CollatzConjecture.ThrDExtremalityStage81

theorem zstar_goal_eq (t D : ℕ) :
    (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)
      = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2) := by
  rw [pow_add]
  field_simp
  ring

theorem exists_zstar_goal (D : ℕ) :
    ∃ t : ℕ, 2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)
      ∧ (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2) ≤ 3 := by
  obtain ⟨t, h2, h3⟩ := exists_zstar D
  exact ⟨t, by rwa [zstar_goal_eq], by rwa [zstar_goal_eq]⟩

theorem zstar_goal_unique {t₁ t₂ D : ℕ}
    (h₁2 : 2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t₁) / 2 ^ (D + 2))
    (h₁3 : (9 / 4 : ℝ) * (3 / 2) ^ (1 + t₁) / 2 ^ (D + 2) ≤ 3)
    (h₂2 : 2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t₂) / 2 ^ (D + 2))
    (h₂3 : (9 / 4 : ℝ) * (3 / 2) ^ (1 + t₂) / 2 ^ (D + 2) ≤ 3) :
    t₁ = t₂ := by
  rw [zstar_goal_eq] at h₁2 h₁3 h₂2 h₂3
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂ with H
  · exact H h₂2 h₂3 h₁2 h₁3 (Ne.symm hne)
      (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have hsplit : (3 / 2 : ℝ) ^ (3 + t₂) / 2 ^ (D + 2)
      = ((3 / 2 : ℝ) ^ (3 + t₁) / 2 ^ (D + 2)) * (3 / 2) ^ (t₂ - t₁) := by
    have hexp : 3 + t₂ = (3 + t₁) + (t₂ - t₁) := by omega
    rw [hexp, pow_add]
    ring
  have hfac : (3 / 2 : ℝ) ≤ (3 / 2) ^ (t₂ - t₁) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (show 1 ≤ t₂ - t₁ by omega)
    simpa using h
  have hpos : (0 : ℝ) < (3 / 2) ^ (t₂ - t₁) := by positivity
  have hgt : (3 : ℝ) < ((3 / 2 : ℝ) ^ (3 + t₁) / 2 ^ (D + 2))
      * (3 / 2) ^ (t₂ - t₁) := by
    have h1 := mul_lt_mul_of_pos_right h₁2 hpos
    have h2 : (3 : ℝ) ≤ 2 * (3 / 2) ^ (t₂ - t₁) := by linarith
    linarith
  rw [hsplit] at h₂3
  linarith

theorem cdea_le_max_sandwich_counts_stage82 (r k s delta t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (hsr : s ≤ r) (_hsk : s ≤ k) (hrk : r ≤ k) (hk2 : s + 2 ≤ k)
    (hD : 3 ≤ D) (hdelta : D ≤ delta)
    (hzp : (2 : ℝ) ^ (r - s)
      < ((3 / 2) ^ s * (3 / 2) ^ (k - s)) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) (_hc2 : c < 2) :
    betaA (r - s) (betaE s (betaD (k - s) c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD (k - s) c (betaC (s + delta) c (betaA (r - s) 0))))
          (max (betaC (s + delta) c (betaA (r - s) (betaE s (betaD (k - s) c 0))))
            (betaE (s + (r - s)) (betaD ((k - s) - (r - s)) c
              (betaC (s + delta + (r - s)) c (betaA 0 0)))))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  have hzdef' : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2) := by
    rw [hzdef, zstar_goal_eq]
  exact cdea_le_max_sandwich_counts_stage81 s delta (k - s) (r - s) t c
    (by omega) (by omega) hD hdelta hzp hWs hzstar hzstar3 hzdef' hc

#print axioms zstar_goal_eq
#print axioms exists_zstar_goal
#print axioms zstar_goal_unique
#print axioms cdea_le_max_sandwich_counts_stage82
end CollatzConjecture.ThrDExtremalityStage82
