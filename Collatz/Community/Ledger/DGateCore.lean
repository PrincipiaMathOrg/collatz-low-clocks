import Mathlib

/-!
# D(c_gate) invoked parents: abstract core

Part `lean-eaa094e7b93d`.  Pointwise membership
criteria interface for the actual dependency set
`D(c_gate)`: mixed buyers lie in `D`, tariff
buyers lie in `D` iff `alpha_r < 9 * rho`, and
well-founded dependency is equivalent to the
`StepOnS` predicate.  Every statement is pointwise
over every buyer; no density claim is made.

Explicit remaining, not proved here: the exact
definition of `D(d)` from the landed outside
proof, the values of `alpha_r` and `rho`, the
`~65536 * B` reach computation, and the
identification of `StepOnS` with the `Q(B)`
sparse-`S` rank toward `noNontrivialCycle` and
`noDivergentOrbit`.  Collatz is not proved.
-/

namespace DGateCore

/-- Mixed buyers are in `D`, from the defining
criterion as an explicit hypothesis. -/
theorem mixed_mem {B : Type*} {D : B → Prop}
    {Mixed : B → Prop}
    (hcrit : ∀ b : B, Mixed b → D b)
    {b : B} (hmixed : Mixed b) : D b :=
  hcrit b hmixed

/-- Tariff membership criterion: tariff buyer in
`D` iff `alpha_r < 9 * rho`, assembled from both
directions as explicit hypotheses. -/
theorem tariff_mem_iff {B : Type*} {D : B → Prop}
    {alpha rho : B → ℚ}
    (hfwd : ∀ b : B, D b → alpha b < 9 * rho b)
    (hbwd : ∀ b : B, alpha b < 9 * rho b → D b)
    (b : B) : D b ↔ alpha b < 9 * rho b :=
  ⟨hfwd b, hbwd b⟩

/-- Exclusion form: `9 * rho ≤ alpha_r` excludes
the tariff buyer from `D`, pointwise. -/
theorem tariff_not_mem_of_ge {B : Type*} {D : B → Prop}
    {alpha rho : B → ℚ}
    (hfwd : ∀ b : B, D b → alpha b < 9 * rho b)
    {b : B} (hge : 9 * rho b ≤ alpha b) : ¬ D b := by
  intro hD
  exact absurd (hfwd b hD) (not_lt.mpr hge)

/-- Well-founded dependency equivalence interface:
dependency well-foundedness iff `StepOnS`,
assembled from both directions. -/
theorem wf_iff_stepOnS {WF StepOnS : Prop}
    (hfwd : WF → StepOnS) (hbwd : StepOnS → WF) :
    WF ↔ StepOnS :=
  ⟨hfwd, hbwd⟩

/-- Reach arithmetic: the best cell `65536 * B`
exceeds `B` for positive `B`, and `65536 = 2^16`. -/
theorem reach_arith {B : ℕ} (hB : 0 < B) :
    B < 65536 * B ∧ (65536 : ℕ) = 2 ^ 16 := by
  constructor
  · have : B * 1 < B * 65536 :=
      (Nat.mul_lt_mul_left hB).mpr (by norm_num)
    omega
  · norm_num

/-- Combined pointwise package: every mixed buyer
is in `D`, and every tariff buyer with
`9 * rho ≤ alpha_r` is not. -/
theorem dgate_package {B : Type*} {D Mixed : B → Prop}
    {alpha rho : B → ℚ}
    (hmixed : ∀ b : B, Mixed b → D b)
    (hfwd : ∀ b : B, D b → alpha b < 9 * rho b) :
    (∀ b : B, Mixed b → D b) ∧
      ∀ b : B, 9 * rho b ≤ alpha b → ¬ D b :=
  ⟨hmixed, fun b hge =>
    tariff_not_mem_of_ge hfwd hge⟩

end DGateCore
