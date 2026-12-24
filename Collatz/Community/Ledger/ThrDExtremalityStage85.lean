import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage84
import Collatz.Community.Ledger.ThrDExtremalityStage82

/-! Stage 85 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): beta-order assembly.  Named word values for the
CDEA block and its ACDE / DEAC partners, plus the endpoint
CDEA block at s' = r, and the stage-84 sandwich restated with
the threshold data (unique t, zstar in (2,3]) supplied
existentially from stage 82, so no t / zstar / Wstar hypotheses
remain.  Extremality in the full part-goal form (max over all
sprime orders) is NOT established; this is the assembled
three-partner sandwich. -/

namespace CollatzConjecture.ThrDExtremalityStage85

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage84
open CollatzConjecture.ThrDExtremalityStage82

/-- Beta value of the word C^g D^d E^e A^a from v0 = 0. -/
noncomputable def betaCDEA (g d e a : ℕ) (c : ℝ) : ℝ :=
  betaA a (betaE e (betaD d c (betaC g c 0)))

/-- Beta value of the word A^a C^g D^d E^e from v0 = 0. -/
noncomputable def betaACDE (g d e a : ℕ) (c : ℝ) : ℝ :=
  betaE e (betaD d c (betaC g c (betaA a 0)))

/-- Beta value of the word D^d E^e A^a C^g from v0 = 0. -/
noncomputable def betaDEAC (g d e a : ℕ) (c : ℝ) : ℝ :=
  betaC g c (betaA a (betaE e (betaD d c 0)))

theorem betaCDEA_eq (g d e a : ℕ) (c : ℝ) :
    betaCDEA g d e a c
      = betaA a (betaE e (betaD d c (betaC g c 0))) := rfl

theorem betaACDE_eq (g d e a : ℕ) (c : ℝ) :
    betaACDE g d e a c
      = betaE e (betaD d c (betaC g c (betaA a 0))) := rfl

theorem betaDEAC_eq (g d e a : ℕ) (c : ℝ) :
    betaDEAC g d e a c
      = betaC g c (betaA a (betaE e (betaD d c 0))) := rfl

/-- Assembled sandwich: for every D ≥ 3 there is a unique t
with zstar = (9/4)(3/2)^(1+t)/2^(D+2) in (2,3], and for every
delta ≥ D, s ≤ r, s ≤ k and c with thr_D ≤ c < 2, the CDEA
block with counts a = r - s, g = s + delta, d = k - s, e = s
is dominated by the max of its ACDE partner, its DEAC
partner, and the endpoint CDEA block at s' = r.  The
threshold also satisfies the stage-65 bounds. -/
theorem exists_thr_sandwich (D : ℕ) (hD : 3 ≤ D) :
    ∃ t : ℕ,
      2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)
      ∧ (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2) ≤ 3
      ∧ (∀ t' : ℕ,
          2 < (9 / 4 : ℝ) * (3 / 2) ^ (1 + t') / 2 ^ (D + 2) →
          (9 / 4 : ℝ) * (3 / 2) ^ (1 + t') / 2 ^ (D + 2) ≤ 3 →
          t' = t)
      ∧ (5 / 24) / 2 ^ D
          < min ((2 * ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) + 1 / 2)
              / (2 * (((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2))
                - ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) - 9 / 4))
            ((5 / 2)
              / ((((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2)) - 9 / 4))
      ∧ min ((2 * ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) + 1 / 2)
            / (2 * (((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                * 2 ^ (D + 2))
              - ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) - 9 / 4))
          ((5 / 2)
            / ((((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                * 2 ^ (D + 2)) - 9 / 4))
        ≤ (16 / 55) / 2 ^ D
      ∧ ∀ (r k s delta : ℕ) (c : ℝ), s ≤ r → s ≤ k → D ≤ delta →
          min ((2 * ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) + 1 / 2)
              / (2 * (((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2))
                - ((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2)) - 9 / 4))
            ((5 / 2)
              / ((((9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2))
                  * 2 ^ (D + 2)) - 9 / 4))
          ≤ c → c < 2 →
          betaCDEA (s + delta) (k - s) s (r - s) c
            ≤ max (betaACDE (s + delta) (k - s) s (r - s) c)
                (max (betaDEAC (s + delta) (k - s) s (r - s) c)
                  (betaCDEA (s + delta + (r - s)) ((k - s) - (r - s))
                    (s + (r - s)) 0 c)) := by
  obtain ⟨t, hz2, hz3⟩ := exists_zstar_goal D
  set zstar : ℝ := (9 / 4 : ℝ) * (3 / 2) ^ (1 + t) / 2 ^ (D + 2) with hzdef
  have hmain := fun (r k s delta : ℕ) (c : ℝ) (hsr : s ≤ r)
      (hsk : s ≤ k) (hdelta : D ≤ delta)
      (hc : min ((2 * zstar + 1 / 2)
              / (2 * (zstar * 2 ^ (D + 2)) - zstar - 9 / 4))
            ((5 / 2) / ((zstar * 2 ^ (D + 2)) - 9 / 4)) ≤ c)
      (hc2 : c < 2) =>
    cdea_le_max_sandwich_counts_stage84 r k s delta t c hsr hsk hD hdelta
      rfl hz2 hz3 hzdef hc hc2
  have hthr := (hmain 0 0 0 D 1 (by omega) (by omega) (by omega)
    (by
      have h := CollatzConjecture.ThrDExtremalityStage65.thr_bounds
        D zstar (zstar * 2 ^ (D + 2)) hD rfl hz2 hz3
      have hpos : (0 : ℝ) < (16 / 55) / 2 ^ D := by positivity
      have hle : (16 / 55 : ℝ) / 2 ^ D ≤ 16 / 55 := by
        apply div_le_self (by norm_num)
        have : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
        linarith
      linarith) (by norm_num))
  refine ⟨t, hz2, hz3, fun t' h1 h2 => zstar_goal_unique h1 h2 hz2 hz3,
    hthr.2.1, hthr.2.2.1, fun r k s delta c hsr hsk hdelta hc hc2 => ?_⟩
  have h := (hmain r k s delta c hsr hsk hdelta hc hc2).1
  rw [betaCDEA_eq, betaACDE_eq, betaDEAC_eq, betaCDEA_eq]
  exact h

#print axioms betaCDEA_eq
#print axioms betaACDE_eq
#print axioms betaDEAC_eq
#print axioms exists_thr_sandwich
end CollatzConjecture.ThrDExtremalityStage85
