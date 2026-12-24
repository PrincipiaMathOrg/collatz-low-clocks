import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage86

/-! Chain statement for lean-18a4a177c455, answering the
2026-12-23 moved-back steer ("write the chain or say there is
none").

The chain that exists, in Lean: stage 86
(`exists_thr_sprime_partner`) gives, for every D >= 3, a
threshold thr_D with (5/24)/2^D < thr_D <= (16/55)/2^D such
that for delta >= D, s <= r, s <= k and thr_D <= c < 2, the
CDEA block at s is dominated by max (ACDE, DEAC, EACD) at
some s' in {s, r}.  The source note n-e59015c04f states that
with ECDA eliminated (n-f5a30c28f6) the 3-order formula then
holds; below that ECDA link is kept as an explicit hypothesis
and the resulting 4-order max is shown to equal the 3-order
max.  No ECDA elimination is proved here.

What does NOT exist: no note states a chain from the
threshold limit (limsup 9/32, liminf 5/24; stages 90-96) to
Q(B), ChartAsk, or any open step, and the part goal itself
calls sharpness/limsup-liminf "optional separate".  The limit
is not used below.  The remaining missing links are the ECDA
elimination in this form, the pointwise Q(B) instantiation of
the beta-order bound, and a ChartAsk consumer; none is
established here. -/

namespace CollatzConjecture.ThrDChain

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage85
open CollatzConjecture.ThrDExtremalityStage86

/-- Beta value of the word E^e C^g D^d A^a from v0 = 0. -/
noncomputable def betaECDA (g d e a : ℕ) (c : ℝ) : ℝ :=
  betaA a (betaD d c (betaC g c (betaE e 0)))

theorem betaECDA_eq (g d e a : ℕ) (c : ℝ) :
    betaECDA g d e a c
      = betaA a (betaD d c (betaC g c (betaE e 0))) := rfl

/-- If the fourth order is dominated by the 3-order max, the
4-order max equals the 3-order max. -/
theorem four_order_max_eq_three_of_ecda_le {x y z w : ℝ}
    (h : w ≤ max x (max y z)) :
    max (max x (max y z)) w = max x (max y z) :=
  max_eq_left h

/-- The thr_D chain in one statement: a threshold in the
stage-65 window above which CDEA is dominated by the 3-order
partner max at s' in {s, r}, and under the explicit ECDA
hypothesis at that s' the 4-order max collapses to the
3-order max.  The threshold limit plays no role. -/
theorem exists_thr_three_order_chain (D : ℕ) (hD : 3 ≤ D) :
    ∃ thr : ℝ, (5 / 24) / 2 ^ D < thr ∧ thr ≤ (16 / 55) / 2 ^ D ∧
      ∀ (r k s delta : ℕ) (c : ℝ), s ≤ r → s ≤ k → D ≤ delta →
        thr ≤ c → c < 2 →
        ∃ s' : ℕ, (s' = s ∨ s' = r) ∧
          betaCDEA (s + delta) (k - s) s (r - s) c
            ≤ max (betaACDE (s' + delta) (k - s') s' (r - s') c)
                (max (betaDEAC (s' + delta) (k - s') s' (r - s') c)
                  (betaEACD (s' + delta) (k - s') s' (r - s') c)) ∧
          (betaECDA (s' + delta) (k - s') s' (r - s') c
              ≤ max (betaACDE (s' + delta) (k - s') s' (r - s') c)
                  (max (betaDEAC (s' + delta) (k - s') s' (r - s') c)
                    (betaEACD (s' + delta) (k - s') s' (r - s') c)) →
            max (max (betaACDE (s' + delta) (k - s') s' (r - s') c)
                  (max (betaDEAC (s' + delta) (k - s') s' (r - s') c)
                    (betaEACD (s' + delta) (k - s') s' (r - s') c)))
                (betaECDA (s' + delta) (k - s') s' (r - s') c)
              = max (betaACDE (s' + delta) (k - s') s' (r - s') c)
                  (max (betaDEAC (s' + delta) (k - s') s' (r - s') c)
                    (betaEACD (s' + delta) (k - s') s' (r - s') c))) := by
  obtain ⟨t, _hz2, _hz3, _huniq, hthrlo, hthrhi, hsand⟩ :=
    exists_thr_sprime_partner D hD
  refine ⟨_, hthrlo, hthrhi,
    fun r k s delta c hsr hsk hdelta hc hc2 => ?_⟩
  obtain ⟨s', hs', hle⟩ := hsand r k s delta c hsr hsk hdelta hc hc2
  exact ⟨s', hs', hle, fun hecda =>
    four_order_max_eq_three_of_ecda_le hecda⟩

#print axioms betaECDA_eq
#print axioms four_order_max_eq_three_of_ecda_le
#print axioms exists_thr_three_order_chain
end CollatzConjecture.ThrDChain
