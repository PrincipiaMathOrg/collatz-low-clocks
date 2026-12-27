import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityMax
import Collatz.Community.Ledger.ThrDFinalStrict

/-! [lean-c] Stage 52 DRAFT do-not-submit seq-gated after stages
50-51 for lean-18a4a177c455: extremality consumer assembly.
Stage 47 final_strict (cases (i)-(iv) at z, antitone to zstar)
gives min cA cM < thr_D(zstar,Wstar); under the EXPLICIT
identification hypotheses hcAid/hcMid (cA, cM equal the stage-25
dispatch2 root fractions) this feeds the left branch of
dispatch2's hcase, and stage 50 then gives beta(CDEA) at most
the max of the ACDE / DEAC / ACDE(m=r) partners, provided
thr_D(zstar,Wstar) <= c.  Proving hcAid/hcMid from the part-goal
parameters (a=r-s, g=s+delta, d=k-s, e=s, z=z*(D)) is NOT
claimed here; extremality in part-goal parameters NOT
established. -/

namespace CollatzConjecture.ThrDExtremalityConsumer

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityMax
open CollatzConjecture.ThrDFinalStrict

theorem cdea_le_max_of_case_star (g d e a : ℕ) (c : ℝ)
    {cA cM AN A0 eps corr z z3 zstar W Wstar : ℝ} {D : ℕ}
    (had : a ≤ d)
    (hX : (1 / 2 : ℝ) ^ a < 1) (hY : (1 / 2 : ℝ) ^ g < 1)
    (hdenA : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d)
      - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)
    (hdenM : 0 < 2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
      - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))
    (hdenL : 0 < 2 * (3 / 2 : ℝ) ^ e * (1 / 2) ^ a * (3 / 2) ^ d
      - (3 / 2) ^ e * (1 / 2) ^ a - 1)
    (hW : W = z * 2 ^ (D + 2)) (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hcA : cA = AN / 2 ^ D) (hD : 3 ≤ D)
    (hz1 : 2 < z) (hz2 : z ≤ 3) (hzstar : 2 < zstar) (hzle : zstar ≤ z)
    (hthrc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4)) ((5 / 2) / (Wstar - 9 / 4)) ≤ c)
    (hcAid : cA = ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
          + 2 * (3 / 2) ^ e - 4)
        / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
          - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)))
    (hcMid : cM = ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a))))
    (hcase :
      (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ (1 / 2) * (9 / 32)
        ∧ eps ≤ 17 / 1024 ∧ 2 < z ∧ z ≤ 3)
      ∨ (AN ≤ A0 / (1 - eps) ∧ 0 ≤ A0 ∧ A0 ≤ 43 / 256
        ∧ eps ≤ 17 / 512 ∧ 2 < z ∧ z ≤ 3)
      ∨ (8 / 3 < z ∧ z ≤ 3 ∧ 3 * z / 4 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 1 / 144)
      ∨ (2 < z ∧ z ≤ 8 / 3 ∧ 9 * z / 8 ≤ z3
        ∧ AN ≤ 1 / 8 + 11 / (64 * z3) + corr ∧ corr ≤ 5 / 96)) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      ≤ max (betaE e (betaD d c (betaC g c (betaA a 0))))
          (max (betaC g c (betaA a (betaE e (betaD d c 0))))
            (betaE (e + a) (betaD (d - a) c
              (betaC (g + a) c (betaA 0 0)))))
      ∧ min cA cM < c ∧ cA < c := by
  obtain ⟨hgt, hminlt, hcAlt, hlt20, hAN⟩ :=
    final_strict (cM := cM) hW hWs hcA hD hz1 hz2 hzstar hzle hcase
  have hfeed : min ((2 * ((3 / 2 : ℝ) ^ e * (3 / 2) ^ d * (1 / 2) ^ g)
          + 2 * (3 / 2) ^ e - 4)
        / (2 * ((3 / 2) ^ e * (3 / 2) ^ d)
          - (3 / 2) ^ e * (3 / 2) ^ d * (1 / 2) ^ g - (3 / 2) ^ e)) ((2 * (3 / 2 : ℝ) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)
            - 4 * (1 - (1 / 2) ^ a))
          / (2 * ((3 / 2) ^ e * (3 / 2) ^ d) * (1 - (1 / 2) ^ a)
            - (3 / 2) ^ e * ((3 / 2 : ℝ) ^ a - (1 / 2) ^ a)))
      ≤ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4)) ((5 / 2) / (Wstar - 9 / 4)) := by
    rw [← hcAid, ← hcMid]; exact le_of_lt hminlt
  exact ⟨cdea_le_max_of_dispatch2 g d e a c _ had hX hY hdenA hdenM
      hdenL hthrc (Or.inl hfeed),
    lt_of_lt_of_le hminlt hthrc, lt_of_lt_of_le hcAlt hthrc⟩

end CollatzConjecture.ThrDExtremalityConsumer
