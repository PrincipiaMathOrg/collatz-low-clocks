import Collatz.Community.Ledger.UniformNetSourceTruncation

/- A precise central-divergence task: signed-net cancellation permits an
arbitrary diverging ORIGINAL-source cutoff, including logarithmic cutoffs. -/
noncomputable section
namespace CollatzConjecture.Routes.UniformNetSourceTruncation
open Filter
open scoped Topology

def netFlux (p phi : ℕ → ℝ) (R : ℕ) : ℝ :=
  shortcutDualOutwardFlux p phi R - shortcutDualInwardFlux p phi R

def SmallCutoffFlux (Q : ℕ → ℕ) : Prop :=
  ∀ p : ℕ → ℝ, CanonicalPruningFlux.Profile p → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ b : ℕ in atTop,
      netFlux p (CanonicalPruningFlux.potential (some (Q b))) (2 ^ b) ≤ ε

structure Package : Prop where
  source_tail : ∀ p : ℕ → ℝ, CanonicalPruningFlux.Profile p →
    ∀ R Q : ℕ, 1 ≤ Q →
      |netFlux p (CanonicalPruningFlux.potential none) R -
        netFlux p (CanonicalPruningFlux.potential (some Q)) R| ≤
          3 * (Q : ℝ) ^ (-1 / 2 : ℝ)
  arbitrary_cutoff : ∀ Q : ℕ → ℕ, Tendsto Q atTop atTop →
    (NoDivergentOrbit ↔ SmallCutoffFlux Q)
  logarithmic_cutoff : NoDivergentOrbit ↔ SmallCutoffFlux (fun b => b + 1)

/-- Full uniform signed-net source truncation and its exact central consumers. -/
theorem uniform_net_source_truncation : Package where
  source_tail := fun _p hp R Q hQ => CollatzConjecture.UniformNetSourceTruncation.source_tail hp R Q hQ
  arbitrary_cutoff := CollatzConjecture.UniformNetSourceTruncation.arbitrary_cutoff
  logarithmic_cutoff := CollatzConjecture.UniformNetSourceTruncation.logarithmic_cutoff

end CollatzConjecture.Routes.UniformNetSourceTruncation
