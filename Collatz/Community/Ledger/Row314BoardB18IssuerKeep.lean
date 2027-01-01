import Collatz.Community.Ledger.Row314BoardB18IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314BoardB18IssuerKeep

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (Port comp apart miss)
open Row314BoardB18IssuerTest (ports)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

/-- A compatible original catalogue entry can be used only at header 2143 or 2526. -/
private def clear (g : Form) : Bool :=
  ports.all (fun p => decide (p.index=2143 ∨ p.index=2526) || apart (comp p.source p.phase) g)

private theorem index_of_entry {p : Port} (mp : p∈ports) {g : Form} (ok : clear g=true)
    (w : ℕ) (hit : Nat.ModEq g.slope (value (comp p.source p.phase) w) g.constant) :
    p.index=2143 ∨ p.index=2526 := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok p mp) with yes | away
  · exact of_decide_eq_true yes
  exfalso
  let f := comp p.source p.phase
  have excluded := of_decide_eq_true away
  have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*w) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have lhs : Nat.ModEq (Nat.gcd f.slope g.slope) (value f w) f.constant := by
    change Nat.ModEq _ (f.constant+f.slope*w) f.constant
    simpa only [Nat.add_zero] using zero.add_left f.constant
  exact excluded (lhs.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

set_option maxRecDepth 90000
set_option maxHeartbeats 100000000

private theorem foot {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => clear g.form)=true := by cases book <;> decide +kernel

private theorem cheap {gs : List Gate} (book : Known gs) :
    gs.all (fun g => clear g.form)=true := by cases book <;> decide +kernel

private theorem interior {rs : List Receipt} (book : PathData rs) :
    rs.all (fun r => clear r.gate.form)=true := by cases book <;> decide +kernel

private theorem images :
    ports.all (fun p => apart (comp p.source p.phase) ⟨36658,82944⟩)=true ∧
    ports.all (fun p => apart (comp p.source p.phase) ⟨290098,497664⟩)=true := by decide +kernel

theorem index {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    p.index=2143 ∨ p.index=2526 := by
  rcases keep with ((h | (low | empty)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact index_of_entry mp (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact index_of_entry mp (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact index_of_entry mp (List.all_eq_true.mp (interior book) r mem) w addr
  · exact empty.elim
  · obtain ⟨t,eqn,_linkedFoot⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp images.1 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(127+288*t) at eqn
    change value (comp p.source p.phase) w = 36658+82944*t
    omega
  · obtain ⟨t,eqn,_linkedImage⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp images.2 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(1007+1728*t) at eqn
    change value (comp p.source p.phase) w = 290098+497664*t
    omega

/-- Both arms of each chart use one physical cofactor of the original source. -/
def Hull (s b : ℕ) : Prop :=
  ∃ t : ℕ, (s=541234+1119744*t ∧ b=189174935314+391378894848*t) ∨
           (s=21597490+35831808*t ∧ b=1791382286098+2972033482752*t)

theorem output {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    Hull (value (comp p.source p.phase) w) (value p.gate (value p.phase w)) := by
  have hi := index mp w keep
  have items : ports.all (fun q => decide (
      (q.index=2143 → comp q.source q.phase=⟨541234,1119744⟩ ∧ comp q.gate q.phase=⟨189174935314,391378894848⟩) ∧
      (q.index=2526 → comp q.source q.phase=⟨21597490,35831808⟩ ∧ comp q.gate q.phase=⟨1791382286098,2972033482752⟩)))=true := by
    decide +kernel
  obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp items p mp)
  rw [← Row314BoardB16IssuerTest.comp_value p.gate p.phase w]
  refine ⟨w, ?_⟩
  rcases hi with i | i
  · obtain ⟨s,g⟩ := a i
    exact Or.inl ⟨by rw [s] <;> rfl, by rw [g] <;> rfl⟩
  · obtain ⟨s,g⟩ := b i
    exact Or.inr ⟨by rw [s] <;> rfl, by rw [g] <;> rfl⟩

#print axioms output
end CollatzConjecture.Row314BoardB18IssuerKeep
