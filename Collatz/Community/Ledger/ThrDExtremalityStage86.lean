import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage85

/-! Stage 86 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): sprime partner assembly.  Adds the EACD word
value and restates the stage-85 sandwich in the part-goal
partner form: for c in [thr_D, 2) there is an s' equal to s or
to r such that the CDEA block at s is dominated by
max (ACDE(s'), DEAC(s'), EACD(s')), where the partner counts at
s' are g = s' + delta, d = k - s', e = s', a = r - s'.  The
endpoint term of stage 85 is identified with ACDE(r).  This is
the existential-sprime form of the goal; sharpness and the
limsup/liminf asymptotics are NOT established here. -/

namespace CollatzConjecture.ThrDExtremalityStage86

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage85

/-- Beta value of the word E^e A^a C^g D^d from v0 = 0. -/
noncomputable def betaEACD (g d e a : ℕ) (c : ℝ) : ℝ :=
  betaD d c (betaC g c (betaA a (betaE e 0)))

theorem betaEACD_eq (g d e a : ℕ) (c : ℝ) :
    betaEACD g d e a c
      = betaD d c (betaC g c (betaA a (betaE e 0))) := rfl

/-- The stage-85 endpoint CDEA block (counts at s' = r, a' = 0)
is exactly the ACDE partner at s' = r. -/
theorem endpoint_eq_acde_r (r k s delta : ℕ) (c : ℝ) (hsr : s ≤ r) :
    betaCDEA (s + delta + (r - s)) ((k - s) - (r - s)) (s + (r - s)) 0 c
      = betaACDE (r + delta) (k - r) r (r - r) c := by
  have e1 : s + delta + (r - s) = r + delta := by omega
  have e2 : (k - s) - (r - s) = k - r := by omega
  have e3 : s + (r - s) = r := by omega
  have hA : ∀ v : ℝ, betaA 0 v = v := fun v => rfl
  rw [betaCDEA_eq, betaACDE_eq, e1, e2, e3, Nat.sub_self, hA, hA]

/-- Existential-sprime partner form: for every D ≥ 3 there is a
unique t with zstar = (9/4)(3/2)^(1+t)/2^(D+2) in (2,3], the
threshold thr_D satisfies the stage-65 bounds, and for every
delta ≥ D, s ≤ r, s ≤ k and c with thr_D ≤ c < 2, there exists
s' ∈ {s, r} such that the CDEA block at s is dominated by the
max of the ACDE, DEAC and EACD partners at s'. -/
theorem exists_thr_sprime_partner (D : ℕ) (hD : 3 ≤ D) :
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
          ∃ s' : ℕ, (s' = s ∨ s' = r) ∧
            betaCDEA (s + delta) (k - s) s (r - s) c
              ≤ max (betaACDE (s' + delta) (k - s') s' (r - s') c)
                  (max (betaDEAC (s' + delta) (k - s') s' (r - s') c)
                    (betaEACD (s' + delta) (k - s') s' (r - s') c)) := by
  obtain ⟨t, hz2, hz3, huniq, hthrlo, hthrhi, hsand⟩ :=
    exists_thr_sandwich D hD
  refine ⟨t, hz2, hz3, huniq, hthrlo, hthrhi,
    fun r k s delta c hsr hsk hdelta hc hc2 => ?_⟩
  have h := hsand r k s delta c hsr hsk hdelta hc hc2
  rcases le_max_iff.mp h with h1 | h1
  · exact ⟨s, Or.inl rfl, le_trans h1 (le_max_left _ _)⟩
  · rcases le_max_iff.mp h1 with h2 | h2
    · exact ⟨s, Or.inl rfl,
        le_trans h2 (le_max_of_le_right (le_max_left _ _))⟩
    · refine ⟨r, Or.inr rfl, le_trans ?_ (le_max_left _ _)⟩
      rwa [endpoint_eq_acde_r r k s delta c hsr] at h2

#print axioms betaEACD_eq
#print axioms endpoint_eq_acde_r
#print axioms exists_thr_sprime_partner
end CollatzConjecture.ThrDExtremalityStage86
