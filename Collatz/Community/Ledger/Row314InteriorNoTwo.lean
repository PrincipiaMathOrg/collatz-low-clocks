import Collatz.Community.Ledger.Row314ConditionalInteriorCore

namespace CollatzConjecture.Row314InteriorNoTwo
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private def entry (f : Form) (r : Receipt) : Bool :=
  let g := r.gate.form
  decide ((g.constant%576 ≠ 82 ∧ g.slope%576=0) ∨
    ((7*f.constant+2)%2048=1024 ∧ f.slope%2048=0 ∧
     (7*g.constant+2)%128=64 ∧ g.slope%128=0 ∧
     16*g.constant+2=9*f.constant ∧ 16*g.slope=9*f.slope))

/-- Every original catalogue row, including its dead and inapplicable gates. -/
theorem census {f : Form} {rs : List Receipt} (reg : Registered f rs) :
    rs.all (entry f) = true := by
  cases reg <;> decide +kernel

theorem classify {b c : ℕ} (h : Transition b c) :
    16*c+2=9*b ∧ (7*b+2)%2048=1024 ∧ (7*c+2)%128=64 := by
  obtain ⟨phase,f,rs,reg,r,hr,t,rfl,rfl⟩ := h
  have reading := List.all_eq_true.mp (census reg) r hr
  unfold entry at reading
  obtain bad | ⟨p,step,q,dstep,num,slope⟩ := of_decide_eq_true reading
  · have residual : value r.gate.form t %576 = r.gate.form.constant %576 := by
      simp [value,Nat.add_mod,Nat.mul_mod,bad.2]
    exact False.elim (bad.1 (residual.symm.trans phase))
  · constructor
    · unfold value
      have rate := congrArg (fun z : ℕ => z*t) slope
      simp only [Nat.mul_assoc] at rate
      simp only [Nat.mul_add,Nat.mul_assoc]
      omega
    · constructor
      · change (7*(f.constant+f.slope*t)+2)%2048=1024
        have hz : (7*f.slope*t)%2048=0 := by simp [Nat.mul_mod,step]
        have sum : 7*(f.constant+f.slope*t)+2=(7*f.constant+2)+7*f.slope*t := by ring
        rw [sum,Nat.add_mod,hz,p]
      · change (7*(r.gate.form.constant+r.gate.form.slope*t)+2)%128=64
        have hz : (7*r.gate.form.slope*t)%128=0 := by simp [Nat.mul_mod,dstep]
        have sum : 7*(r.gate.form.constant+r.gate.form.slope*t)+2=
          (7*r.gate.form.constant+2)+7*r.gate.form.slope*t := by ring
        rw [sum,Nat.add_mod,hz,q]

theorem no_two {a b c : ℕ} (first : Transition a b) (second : Transition b c) : False := by
  have fin := (classify first).2.2
  have start := (classify second).2.1
  omega

#print axioms census
#print axioms classify
#print axioms no_two
end CollatzConjecture.Row314InteriorNoTwo
