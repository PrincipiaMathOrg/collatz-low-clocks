import Collatz.Community.Ledger.Row314BoardB19IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314BoardB19IssuerKeep

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (Port comp apart miss)
open Row314BoardB19IssuerTest (ports)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

/-- A compatible original catalogue entry can be used only at header 2526. -/
private def clear (g : Form) : Bool :=
  ports.all (fun p => decide (p.index=2526) || apart (comp p.source p.phase) g)

private theorem index_of_entry {p : Port} (mp : p∈ports) {g : Form} (ok : clear g=true)
    (w : ℕ) (hit : Nat.ModEq g.slope (value (comp p.source p.phase) w) g.constant) :
    p.index=2526 := by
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
    p.index=2526 := by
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

/-- Both identities use the same source and the same natural cofactor. -/
theorem output {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    ∃ z, value (comp p.source p.phase) w=11570+32768*z ∧
         value p.gate (value p.phase w)=82944*value (comp p.source p.phase) w+75538 := by
  have hi := index mp w keep
  have items : ports.all (fun q => decide (q.index≠2526 ∨
      (q.source=⟨3681586,8957952⟩ ∧ q.phase=⟨0,8⟩ ∧ q.gate=⟨305365544722,743008370688⟩)))=true := by
    decide +kernel
  obtain bad | ⟨hs,hp,hb⟩ := of_decide_eq_true (List.all_eq_true.mp items p mp)
  · exact (bad hi).elim
  refine ⟨112+2187*w, ?_, ?_⟩
  · rw [hs,hp]
    change 3681586+71663616*w=11570+32768*(112+2187*w)
    omega
  · rw [hs,hp,hb]
    change 305365544722+743008370688*(0+8*w)=82944*(3681586+71663616*w)+75538
    omega

#print axioms output
end CollatzConjecture.Row314BoardB19IssuerKeep
