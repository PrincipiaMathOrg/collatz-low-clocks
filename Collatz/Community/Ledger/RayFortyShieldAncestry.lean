import Collatz.Community.Ledger.DirectFortyReceipts
import Collatz.Community.Ledger.Row314ConditionalInteriorCore

namespace CollatzConjecture.RayFortyShieldAncestry
open ThreeHeightSixGateCertificates (Form value)
open Row314FootInterior (Receipt)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open DirectFortyReceipts (helper)

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

abbrev predecessor (u : ℕ) : ℕ := 5706322528402+57127475625984*u
private def childForm : Form := ⟨1201418607250,2008387814976⟩
private def parentForm : Form := ⟨5706322528402,57127475625984⟩
private def wantedSource : Form := ⟨11552914,3981312⟩
private def wantedTarget : Form := ⟨6498514,2239488⟩

private def overlaps (f g : Form) : Prop :=
  let d := Nat.gcd f.slope g.slope
  f.constant%d=g.constant%d

private instance (f g : Form) : Decidable (overlaps f g) := by
  unfold overlaps
  infer_instance

private theorem overlaps_of_eq {f g : Form} {i j : ℕ} (eq : value f i=value g j) : overlaps f g := by
  let d := Nat.gcd f.slope g.slope
  have residue (a : Form) (t : ℕ) (divides : d∣a.slope) : value a t ≡ a.constant [MOD d] := by
    unfold value
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left divides t)
  change f.constant ≡ g.constant [MOD d]
  exact (residue f i (Nat.gcd_dvd_left _ _)).symm.trans
    (eq ▸ residue g j (Nat.gcd_dvd_right _ _))

private def Check (f : Form) (rs : List Receipt) : Prop :=
  rs.all (fun r => decide ((overlaps childForm r.gate.form →
    f=wantedSource ∧ r.gate.form=wantedTarget) ∧ ¬overlaps parentForm r.gate.form))=true

private instance (f : Form) (rs : List Receipt) : Decidable (Check f rs) := by
  unfold Check
  infer_instance

private theorem certified {f : Form} {rs : List Receipt} (reg : Registered f rs) : Check f rs := by
  cases reg <;> decide +kernel

private theorem child_chart {v : ℕ} (row : helper v%576=82) :
    helper v=value childForm (v/64) := by
  have phase : v%64=38 := by unfold helper at row; omega
  change 8938342108+31381059609*v=1201418607250+2008387814976*(v/64)
  omega

/-- Exactly one registered transition can end at this helper. -/
theorem transition_exact (b v : ℕ) : Transition b (helper v) ↔
    ∃ u : ℕ, v=102+1024*u ∧ b=predecessor u := by
  constructor
  · rintro ⟨row,f,rs,reg,r,mem,j,source,target⟩
    have checked := List.all_eq_true.mp (certified reg) r mem
    have common := overlaps_of_eq ((child_chart row).symm.trans target)
    obtain ⟨sf,tf⟩ := (of_decide_eq_true checked).1 common
    rw [sf] at source
    rw [tf] at target
    change b=11552914+3981312*j at source
    change 8938342108+31381059609*v=6498514+2239488*j at target
    have phase : v%1024=102 := by omega
    have coord : v=102+1024*(v/1024) := by omega
    exact ⟨v/1024,coord,by unfold predecessor; omega⟩
  · rintro ⟨u,rfl,rfl⟩
    let rs := Row314JointInterior.b13824_12466
    let r := rs[0]'(by decide +kernel)
    let j := 1433274+14348907*u
    have row : helper (102+1024*u)%576=82 := by unfold helper; omega
    refine ⟨row,wantedSource,rs,.p13824_12466,r,List.getElem_mem (by decide +kernel),j,?_,?_⟩
    · change 5706322528402+57127475625984*u=11552914+3981312*(1433274+14348907*u)
      omega
    · change 8938342108+31381059609*(102+1024*u)=6498514+2239488*(1433274+14348907*u)
      omega

/-- No registered transition can end at the unique predecessor. -/
theorem predecessor_has_no_transition (b u : ℕ) : ¬Transition b (predecessor u) := by
  rintro ⟨_,f,rs,reg,r,mem,j,_,target⟩
  have checked := List.all_eq_true.mp (certified reg) r mem
  change value parentForm u=value r.gate.form j at target
  exact (of_decide_eq_true checked).2 (overlaps_of_eq target)

abbrev Seed (c : ℕ) : Prop := Row314RebookedFootprints.Shield c ∧
    (Row314RepriceLower.DirectImages c ∨ ∃ b, CheapSix b ∧ Row314CarrySix.Edge b c)

theorem predecessor_shield_iff (u : ℕ) : Shield (predecessor u) ↔ Seed (predecessor u) := by
  constructor
  · intro hit
    cases hit with
    | seed old seed => exact ⟨old,seed⟩
    | next _ edge => exact (predecessor_has_no_transition _ u edge).elim
  · rintro ⟨old,seed⟩
    exact .seed old seed

/-- The registered ancestry of the 33-clock helper has depth at most one. -/
theorem shield_iff (v : ℕ) : Shield (helper v) ↔ Seed (helper v) ∨
    ∃ u : ℕ, v=102+1024*u ∧ Seed (predecessor u) := by
  constructor
  · intro hit
    cases hit with
    | seed old seed => exact Or.inl ⟨old,seed⟩
    | next parent edge =>
      obtain ⟨u,coord,rfl⟩ := (transition_exact _ _).mp edge
      exact Or.inr ⟨u,coord,(predecessor_shield_iff u).mp parent⟩
  · rintro (⟨old,seed⟩ | ⟨u,coord,seed⟩)
    · exact .seed old seed
    · exact .next ((predecessor_shield_iff u).mpr seed) ((transition_exact _ _).mpr ⟨u,coord,rfl⟩)

#print axioms transition_exact
#print axioms predecessor_has_no_transition
#print axioms predecessor_shield_iff
#print axioms shield_iff
end CollatzConjecture.RayFortyShieldAncestry
