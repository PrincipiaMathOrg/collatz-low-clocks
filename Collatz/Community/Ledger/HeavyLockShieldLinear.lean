import Collatz.Community.Ledger.HeavyLockOwnerAtlas
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.HeavyLockShieldLinear
open ThreeHeightSixGateCertificates (Form value)
open HeavyLockOwnerCover (apart apart_sound)
open Row314ConditionalInterior (Transition Registered)
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def correct (f g : Form) := apart g.constant g.slope 82 576 || decide
  (f.constant%9216=5266 ∧ f.slope%9216=0 ∧ g.constant%2304=1234 ∧ g.slope%2304=0 ∧
   16*g.constant+2=9*f.constant ∧ 16*g.slope=9*f.slope)
def book (f : Form) (rs : List Row314FootInterior.Receipt) := rs.all (fun r=>correct f r.gate.form)
theorem linear {b c : ℕ} (step : Transition b c) :
    16*c+2=9*b ∧ b%9216=5266 ∧ c%2304=1234 := by
  obtain ⟨child,f,rs,reg,r,mem,t,rfl,rfl⟩:=step
  have all : book f rs=true := by cases reg <;> decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all r mem) with away|real
  · have h : value r.gate.form t%r.gate.form.slope=r.gate.form.constant%r.gate.form.slope := by simp [value,Nat.add_mod]
    have hc : value r.gate.form t%576=82%576 := child
    rw [apart_sound h hc] at away
    contradiction
  · obtain ⟨fb,fs,gb,gs,ab,cd⟩:=of_decide_eq_true real
    refine ⟨?_,?_,?_⟩
    · unfold value
      linear_combination ab+t*cd
    · simp [value,Nat.add_mod,Nat.mul_mod,fb,fs]
    · simp [value,Nat.add_mod,Nat.mul_mod,gb,gs]
theorem no_pair {a b c : ℕ} (first : Transition a b) : ¬Transition b c := by
  intro next
  have before:=(linear first).2.2
  have after:=(linear next).2.1
  omega
def Seed (R : ℕ→Prop) (b : ℕ) : Prop := Row314RebookedFootprints.Shield b ∧
  (Row314RepriceLower.DirectImages b ∨ ∃ a, R a ∧ Row314CarrySix.Edge a b)
theorem one_transfer {R : ℕ→Prop} {b : ℕ} :
    Row314CarrySixShield.Shield R b ↔ Seed R b ∨ ∃ a, Seed R a ∧ Transition a b := by
  constructor
  · intro hit
    cases hit with
    | seed old use => exact Or.inl ⟨old,use⟩
    | next prev step =>
      cases prev with
      | seed old use => exact Or.inr ⟨_,⟨old,use⟩,step⟩
      | next _ step₀ => exact False.elim (no_pair step₀ step)
  · rintro (⟨old,use⟩|⟨a,⟨old,use⟩,step⟩)
    · exact .seed old use
    · exact .next (.seed old use) step
theorem indices {a b : ℕ} (s : Transition a b) :
    16*(b/576)+1=9*(a/576) ∧ (a/576)%16=9 ∧ (b/576)%4=2 := by
  obtain ⟨eqn,h₁,h₂⟩:=linear s
  omega
#print axioms linear
#print axioms indices
#print axioms no_pair
#print axioms one_transfer
end CollatzConjecture.HeavyLockShieldLinear
