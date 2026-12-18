import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314BoardB16IssuerKeep
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (Port ports comp apart miss)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

def live (p : Port) : Bool := p.index != 143 && p.index != 837 && p.index != 3207

private def clear (g : Form) : Bool :=
  ports.all (fun p => !live p || apart (comp p.source p.phase) g)

private theorem excludes {p : Port} (mem : p∈ports) (active : live p=true) {g : Form}
    (ok : clear g=true) (j : ℕ) :
    ¬Nat.ModEq g.slope (value (comp p.source p.phase) j) g.constant := by
  let f := comp p.source p.phase
  have yes := List.all_eq_true.mp ok p mem
  simp only [active,Bool.not_true,Bool.false_or] at yes
  have apart := of_decide_eq_true yes
  intro hit
  have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*j) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have lhs : Nat.ModEq (Nat.gcd f.slope g.slope) (value f j) f.constant := by
    change Nat.ModEq _ (f.constant+f.slope*j) f.constant
    simpa only [Nat.add_zero] using zero.add_left f.constant
  exact apart (lhs.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

set_option maxRecDepth 90000
set_option maxHeartbeats 100000000

private theorem foot {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem cheap {gs : List Gate} (book : Known gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem interior {rs : List Receipt} (book : PathData rs) :
    rs.all (fun r=>clear r.gate.form)=true := by cases book <;> decide +kernel

private theorem lower_images :
    clear ⟨36658,82944⟩=true ∧ clear ⟨290098,497664⟩=true := by decide +kernel

/-- The seven selectable source forms are outside the original Keep, before any selector filtering. -/
theorem no_keep {p : Port} (mp : p∈ports) (active : live p=true) (w : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w) := by
  rintro ((h | (low | vacant)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact excludes mp active (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact excludes mp active (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact excludes mp active (List.all_eq_true.mp (interior book) r mem) w addr
  · exact vacant
  · obtain ⟨t,h,_⟩ := image
    apply miss (by simpa only [active,Bool.not_true,Bool.false_or] using List.all_eq_true.mp lower_images.1 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(127+288*t) at h
    change value (comp p.source p.phase) w = 36658+82944*t
    omega
  · obtain ⟨t,h,_⟩ := image
    apply miss (by simpa only [active,Bool.not_true,Bool.false_or] using List.all_eq_true.mp lower_images.2 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(1007+1728*t) at h
    change value (comp p.source p.phase) w = 290098+497664*t
    omega

#print axioms no_keep
end CollatzConjecture.Row314BoardB16IssuerKeep
