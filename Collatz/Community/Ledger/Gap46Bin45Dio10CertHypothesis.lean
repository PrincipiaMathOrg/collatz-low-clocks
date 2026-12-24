import Mathlib

namespace Gap46Bin45Dio10CertHypothesis

/-- Abstract cert-hypothesis shape for the Gap46 bin45 DIO10 closure.

This is the explicit finite-check hypothesis requested by the part. It does
**not** assert that the external C++ enumeration has been formalized in Lean;
a consumer must supply this hypothesis before using the conditional
implications below.

Exact parameters recorded from the part statement: bin = 45, DIO level = 10,
64 of 64 roots in `[0, 695)`, every root survive or fallback, abort count 0,
nodes = 748172799, leaves = 18357729. -/
def CertHypothesis (Survive Fallback Abort : ℕ → Prop) [DecidablePred Abort]
    (roots : Finset ℕ) (nodes leaves : ℕ) : Prop :=
  roots.card = 64 ∧
  (∀ r ∈ roots, r < 695) ∧
  nodes = 748172799 ∧
  leaves = 18357729 ∧
  (∀ r ∈ roots, Survive r ∨ Fallback r) ∧
  (roots.filter Abort).card = 0

/-- No root in the certificate aborts. -/
theorem no_abort {Survive Fallback Abort : ℕ → Prop} [DecidablePred Abort]
    {roots : Finset ℕ} {nodes leaves : ℕ}
    (h : CertHypothesis Survive Fallback Abort roots nodes leaves) :
    ∀ r ∈ roots, ¬ Abort r := by
  intro r hr hAbort
  have hmem : r ∈ roots.filter Abort := Finset.mem_filter.mpr ⟨hr, hAbort⟩
  have hpos : 0 < (roots.filter Abort).card := Finset.card_pos.mpr ⟨r, hmem⟩
  rw [h.2.2.2.2.2] at hpos
  exact lt_irrefl 0 hpos

/-- Conditional consumer implication: if the regime-B gap46 consumer bridge
turns a survive/fallback outcome at every certificate root into `P`, then
`P` holds at every root, provided the explicit cert-hypothesis is supplied.
The bridge and certificate are both hypotheses; neither the C++ enumeration
nor the S-cover `Below` assembly is claimed here. -/
theorem consumer {Survive Fallback Abort P : ℕ → Prop} [DecidablePred Abort]
    {roots : Finset ℕ} {nodes leaves : ℕ}
    (h : CertHypothesis Survive Fallback Abort roots nodes leaves)
    (bridge : ∀ r ∈ roots, Survive r ∨ Fallback r → P r) :
    ∀ r ∈ roots, P r := by
  intro r hr
  exact bridge r hr (h.2.2.2.2.1 r hr)

/-- Combined conditional form: exact parameters, no-abort, consumer. -/
theorem consumer_full {Survive Fallback Abort P : ℕ → Prop} [DecidablePred Abort]
    {roots : Finset ℕ} {nodes leaves : ℕ}
    (h : CertHypothesis Survive Fallback Abort roots nodes leaves)
    (bridge : ∀ r ∈ roots, Survive r ∨ Fallback r → P r) :
    roots.card = 64 ∧
    nodes = 748172799 ∧
    leaves = 18357729 ∧
    (∀ r ∈ roots, ¬ Abort r) ∧
    (∀ r ∈ roots, P r) :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, no_abort h, consumer h bridge⟩

end Gap46Bin45Dio10CertHypothesis
