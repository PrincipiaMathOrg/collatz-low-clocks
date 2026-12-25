import Mathlib.Tactic

-- Node 1156 two marked siblings, staged core (lean-300f1835038f).
-- Exact phase/mask arithmetic from the part statement and the
-- abstract sibling-transfer / strict-budget forms.
-- NOT established: closing phase z=147 mod 1024 and the 20-bit
-- accepts mask for the actual B, common live source O with
-- original Foot, D and F marked via Lower16Sibling* modules,
-- final actual-current-rank comparator assembly.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.Node1156SiblingsCore

/-- Phase form `z = 147 + 1024 * t`. -/
def phaseForm (t : ℕ) : ℕ := 147 + 1024 * t

theorem phaseForm_mod (t : ℕ) : phaseForm t % 1024 = 147 := by
  unfold phaseForm
  rw [Nat.add_mul_mod_self_left]

theorem phase_odd (t : ℕ) : phaseForm t % 2 = 1 := by
  unfold phaseForm; omega

/-- 20-bit accepts mask range. -/
theorem mask_range (mask : ℕ) (h : mask < 2 ^ 20) :
    mask < 1048576 ∧ mask % 1048576 = mask := by
  constructor
  · simpa using h
  · exact Nat.mod_eq_of_lt (by simpa using h)

/-- Abstract sibling transfer: if both sibling terminals are
    unshielded and smaller than the marked node, and marking
    transfers along smaller unshielded terminals, both are
    marked. -/
theorem siblings_marked {Node : Type*} (marked unshielded : Node → Prop)
    (size : Node → ℕ) (B D F : Node)
    (hB : marked B)
    (hD : unshielded D) (hF : unshielded F)
    (hDlt : size D < size B) (hFlt : size F < size B)
    (transfer : ∀ X Y, marked X → unshielded Y →
      size Y < size X → marked Y) :
    marked D ∧ marked F :=
  ⟨transfer B D hB hD hDlt, transfer B F hB hF hFlt⟩

/-- Strict integer budget form: a purchase strictly below the
    integer budget leaves a positive remainder. -/
theorem strict_budget_remainder {price budget : ℕ}
    (h : price < budget) : 0 < budget - price := by omega

/-- Common source form: one source serving all three terminals
    gives each terminal the source property. -/
theorem common_source {Node Src : Type*} (serves : Src → Node → Prop)
    (O : Src) (B D F : Node)
    (hB : serves O B) (hD : serves O D) (hF : serves O F) :
    serves O B ∧ serves O D ∧ serves O F := ⟨hB, hD, hF⟩

/-- Node/clock constants from the part statement. -/
theorem constants : 1156 = 4 * 289 ∧ 2 ^ 20 = 1048576 ∧ 147 < 1024 := by
  norm_num

end CollatzConjecture.Node1156SiblingsCore
