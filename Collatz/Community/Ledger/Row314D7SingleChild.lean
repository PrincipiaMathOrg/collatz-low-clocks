import Collatz.Community.Ledger.Row314D7Kernel

namespace CollatzConjecture.Row314D7SingleChild
open ThreeHeightSixGateCertificates (Form value)
open Row314FootInterior (Receipt)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314D7Kernel (Eligible Safe Splus safe_eligible safe_closed safe_iff)
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000

private def passes (f : Form) (r : Receipt) : Bool := decide
  (r.gate.form.slope%576=0 ∧
   (r.gate.form.constant%576=82 →
     f.constant%128=18 ∧ f.slope%128=0 ∧ r.gate.form.constant%128=82 ∧
     r.gate.form.slope%128=0 ∧ 9*f.constant=16*r.gate.form.constant+2 ∧
     9*f.slope=16*r.gate.form.slope))

private theorem all_pass {f : Form} {rs : List Receipt} (reg : Registered f rs) :
    rs.all (passes f) = true := by
  cases reg <;> decide +kernel

private theorem value_mod (f : Form) (t m : ℕ) (flat : f.slope % m = 0) :
    value f t % m = f.constant % m := by
  simp [value, Nat.add_mod, Nat.mul_mod, flat]

private theorem transition_shape {b c : ℕ} (step : Transition b c) :
    b%128=18 ∧ c%128=82 ∧ 9*b=16*c+2 := by
  obtain ⟨own,f,rs,reg,r,mem,t,rfl,rfl⟩ := step
  have ck := of_decide_eq_true (List.all_eq_true.mp (all_pass reg) r mem)
  have hit := (value_mod r.gate.form t 576 ck.1).symm.trans own
  obtain ⟨src,sflat,dst,dflat,constant,slope⟩ := ck.2 hit
  refine ⟨(value_mod f t 128 sflat).trans src, (value_mod r.gate.form t 128 dflat).trans dst, ?_⟩
  simp only [value, Nat.mul_add, ← Nat.mul_assoc, constant, slope]
  omega

/-- No two registered Interior transitions can occur consecutively. -/
theorem no_composition {x y z : ℕ} (first : Transition x y) (second : Transition y z) : False := by
  have fromFirst := (transition_shape first).2.1
  have fromSecond := (transition_shape second).1
  omega

private theorem at_child {x y : ℕ} (incoming : Transition x y) :
    Splus y ↔ Shield y ∨ Eligible y := by
  constructor
  · rintro (old|hit)
    · exact Or.inl old
    · exact Or.inr (safe_eligible hit)
  · rintro (old|eligible)
    · exact Or.inl old
    · apply Or.inr
      apply safe_iff.mpr
      refine ⟨eligible,?_⟩
      intro z outgoing
      exact (no_composition incoming outgoing).elim

private theorem unique_child {x y : ℕ} (step : Transition x y) : y=(9*x-2)/16 := by
  have eq := (transition_shape step).2.2
  omega

/-- Membership in the greatest admissible discount tests the only possible
child. A point with no registered transition has no child obligation. -/
theorem safe_iff_child (x : ℕ) :
    Safe x ↔ Eligible x ∧ (Transition x ((9*x-2)/16) →
      Shield ((9*x-2)/16) ∨ Eligible ((9*x-2)/16)) := by
  rw [safe_iff]
  constructor
  · rintro ⟨eligible,next⟩
    exact ⟨eligible, fun step => (at_child step).mp (next _ step)⟩
  · rintro ⟨eligible,next⟩
    refine ⟨eligible,?_⟩
    intro y step
    have eq := unique_child step
    apply (at_child step).mpr
    rw [eq] at step ⊢
    exact next step

/-- The effective Shield used by the joint rank has the same one-child test,
with the original Shield also allowed at the starting point. -/
theorem splus_iff_child (x : ℕ) :
    Splus x ↔ (Shield x ∨ Eligible x) ∧ (Transition x ((9*x-2)/16) →
      Shield ((9*x-2)/16) ∨ Eligible ((9*x-2)/16)) := by
  constructor
  · intro hit
    refine ⟨hit.imp_right safe_eligible,?_⟩
    intro step
    exact (at_child step).mp (safe_closed _ _ hit step)
  · rintro ⟨old|eligible,next⟩
    · exact Or.inl old
    · exact Or.inr ((safe_iff_child x).mpr ⟨eligible,next⟩)

#print axioms no_composition
#print axioms safe_iff_child
#print axioms splus_iff_child
end CollatzConjecture.Row314D7SingleChild
