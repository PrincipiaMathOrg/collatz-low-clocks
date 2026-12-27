import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314RunFour36AllKeep
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (apart miss)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

/-- The nine pre-selection states leave these three source rays at the genuine source residue. -/
def sources : List Form := [⟨8628677671474,601157982486528⟩,⟨392083357858354,601157982486528⟩,⟨105709558386039346,230844665274826752⟩]

private def clear (g : Form) : Bool := sources.all (fun f => apart f g)

private theorem excludes {f : Form} (mem : f ∈ sources) {g : Form}
    (ok : clear g = true) (j : ℕ) :
    ¬Nat.ModEq g.slope (value f j) g.constant := by
  have apart := of_decide_eq_true (List.all_eq_true.mp ok f mem)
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

/-- The three compatible physical source rays are outside the original pointed Keep on every cofactor. -/
theorem no_keep {f : Form} (mp : f ∈ sources) (w : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (value f w) := by
  rintro ((h | (low | vacant)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact excludes mp (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact excludes mp (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact excludes mp (List.all_eq_true.mp (interior book) r mem) w addr
  · exact vacant
  · obtain ⟨t,h,_⟩ := image
    apply miss (List.all_eq_true.mp lower_images.1 f mp) w t
    change value f w = 82+288*(127+288*t) at h
    change value f w = 36658+82944*t
    omega
  · obtain ⟨t,h,_⟩ := image
    apply miss (List.all_eq_true.mp lower_images.2 f mp) w t
    change value f w = 82+288*(1007+1728*t) at h
    change value f w = 290098+497664*t
    omega

#print axioms no_keep
end CollatzConjecture.Row314RunFour36AllKeep
