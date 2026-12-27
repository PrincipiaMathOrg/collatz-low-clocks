import Collatz.Community.Ledger.TriplingPaperPackedTable
import Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
import Collatz.Community.Ledger.Row314FourIntervalCore
import Collatz.Community.Ledger.OneFamilyRetainedSource

/-! Three incidence projections using the numerical representation of
the original request table, following SparseShareTable. -/
namespace CollatzConjecture.Row314Packed

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
open private missOK from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

def q0 : RequestRay := ⟨615,576,154,144⟩
def q499 : RequestRay := ⟨925863,497664,274330,147456⟩

def rowOK (q : RequestRay) : Bool :=
  decide (q=q0) || (missOK 6490 1934917632 q &&
    ((decide (q=q499) || missOK 22687642 185752092672 q) && missOK 270650026 322486272 q))

private def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
private def groupOK (xs : List PackedChunk) := (xs.flatMap readChunk).all rowOK

private theorem groups_ok (xss : List (List PackedChunk)) :
    (xss.flatten.flatMap readChunk).all rowOK = xss.all groupOK := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.flatMap_append, List.all_append, List.all_cons, ih, groupOK]

set_option maxRecDepth 200000
set_option maxHeartbeats 30000000
private theorem ok00 : groupOK numericGroup00 = true := by decide +kernel
private theorem ok01 : groupOK numericGroup01 = true := by decide +kernel
private theorem ok02 : groupOK numericGroup02 = true := by decide +kernel
private theorem ok03 : groupOK numericGroup03 = true := by decide +kernel
private theorem ok04 : groupOK numericGroup04 = true := by decide +kernel
private theorem ok05 : groupOK numericGroup05 = true := by decide +kernel
private theorem ok06 : groupOK numericGroup06 = true := by decide +kernel
private theorem ok07 : groupOK numericGroup07 = true := by decide +kernel
private theorem ok08 : groupOK numericGroup08 = true := by decide +kernel
private theorem ok09 : groupOK numericGroup09 = true := by decide +kernel
private theorem ok10 : groupOK numericGroup10 = true := by decide +kernel
private theorem ok11 : groupOK numericGroup11 = true := by decide +kernel
private theorem ok12 : groupOK numericGroup12 = true := by decide +kernel
private theorem ok13 : groupOK numericGroup13 = true := by decide +kernel
private theorem ok14 : groupOK numericGroup14 = true := by decide +kernel
private theorem ok15 : groupOK numericGroup15 = true := by decide +kernel
private theorem ok16 : groupOK numericGroup16 = true := by decide +kernel
private theorem ok17 : groupOK numericGroup17 = true := by decide +kernel
private theorem ok18 : groupOK numericGroup18 = true := by decide +kernel

/-- All three incidence projections use the same original table. -/
theorem rows_ok : paperRequests.all rowOK = true := by
  rw [original_numeric_rows, List.all_append]
  change (initialRequests.all rowOK &&
    (verifiedPackedGroups.flatten.flatMap readChunk).all rowOK) = true
  rw [groups_ok]
  have init : initialRequests.all rowOK = true := by decide
  have grp : verifiedPackedGroups.all groupOK = true := by
    delta verifiedPackedGroups
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok00, ok01, ok02, ok03, ok04, ok05, ok06, ok07, ok08, ok09, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18]
  exact Bool.and_eq_true_iff.mpr ⟨init, grp⟩

theorem all_requests (q : RequestRay) (mem : q∈paperRequests) :
    q=q0 ∨ (missOK 6490 1934917632 q=true ∧
    (q=q499 ∨ missOK 22687642 185752092672 q=true) ∧ missOK 270650026 322486272 q=true) := by
  have h := List.all_eq_true.mp rows_ok q mem
  simpa only [rowOK,Bool.or_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq] using h

#print axioms rows_ok
#print axioms all_requests
end CollatzConjecture.Row314Packed

namespace CollatzConjecture.Row314OnlyZero
open Row314Packed
open TriplingOneFamilySparseRequests
open ThreeHeightSixGateCertificates (endpoint value)
open Row314FourIntervalCore (clock_label)
open Row314CriticalTransfer (Inv)
open private missOK miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

abbrev A : ℕ := 6490
abbrev S : ℕ := 1934917632
abbrev buyer (t : ℕ) := A+S*t
abbrev helper (t : ℕ) := 21607+3145728*(2048*t)

theorem incoming (q : RequestRay) (mem : q∈TriplingMersenneSupport.paperRequests)
    (u t : ℕ) (eq : parent q u=buyer t) : source q u=4*buyer t-1 := by
  rcases all_requests q mem with h|⟨h,_⟩
  · subst q
    change 154+144*u=buyer t at eq
    change 615+576*u=4*buyer t-1
    omega
  exact (miss_sound A S q h u t eq).elim

theorem contact {P : ℕ → Prop} (inv : Inv P) (t : ℕ) :
    P (9*buyer t-1) ↔ P (helper t) := by
  let x : ThreeHeightSixGateCertificates.Form := ⟨58409,8503056⟩
  let y : ThreeHeightSixGateCertificates.Form := ⟨21607,3145728⟩
  have eq : endpoint x 4=endpoint y 20 := by dsimp only [x,y]; decide +kernel
  have left := clock_label inv x 4 (2048*t) (by dsimp only [x]; decide +kernel)
  have right := clock_label inv y 20 (2048*t) (by dsimp only [y]; decide +kernel)
  rw [eq] at left
  have ex : 9*buyer t-1=value x (2048*t) := by
    unfold buyer A S value
    dsimp only [x]
    omega
  rw [ex]
  exact left.trans right.symm

theorem sizes (t : ℕ) :
    0<buyer t ∧ buyer t%144=10 ∧ buyer t<4*buyer t-1 ∧
    0<helper t ∧ helper t%3≠0 ∧ helper t<4*buyer t-1 := by
  unfold buyer A S helper
  omega

theorem first_live : TriplingMersenneSupport.S (buyer 0) := by
  have mem : q0∈TriplingMersenneSupport.paperRequests := by
    apply List.mem_append_left
    decide +kernel
  change sparse Nat.size TriplingMersenneSupport.paperRequests (parent q0 44)=true
  exact sparse_of_request (t:=44) mem (by decide) (by decide) (by decide +kernel)

theorem first_unpaid : ¬OneFamilyRetainedSource.ForwardPaid (buyer 0) := by
  rintro ⟨i,j,l,cap,_⟩
  change 196609*shortcutStep^[i] (buyer 0) ≤ 6490 at cap
  omega

#print axioms incoming
#print axioms contact
#print axioms sizes
#print axioms first_live
#print axioms first_unpaid
end CollatzConjecture.Row314OnlyZero

namespace CollatzConjecture.Row314Incoming89
open Row314Packed
open TriplingOneFamilySparseRequests
open private missOK miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

abbrev A : ℕ := 22687642
abbrev S : ℕ := 185752092672
abbrev buyer (t : ℕ) := A+S*t
abbrev helper (t : ℕ) := 9442522+77309411328*t
abbrev first (t : ℕ) := 90750567+743008370688*t
abbrev second (t : ℕ) := 76570791+626913312768*t

theorem incoming (q : RequestRay) (mem : q∈TriplingMersenneSupport.paperRequests)
    (u t : ℕ) (eq : parent q u=buyer t) :
    source q u=first t ∨ source q u=second t := by
  rcases all_requests q mem with h|⟨_,(h|h),_⟩
  · subst q
    change 154+144*u=22687642+185752092672*t at eq
    left
    change 615+576*u=90750567+743008370688*t
    omega
  · subst q
    change 274330+147456*u=22687642+185752092672*t at eq
    right
    change 925863+497664*u=76570791+626913312768*t
    omega
  exact (miss_sound A S q h u t eq).elim

theorem sources {t : ℕ} (call : TriplingMersenneSupport.S (buyer t)) :
    OneFamilyRetainedSource.live (first t) ∨ OneFamilyRetainedSource.live (second t) := by
  obtain ⟨q,hq,j,_,eq,_,live⟩ := sparse_iff.mp call
  rcases incoming q hq j t eq with e|e
  · left
    rw [←e]
    exact live
  right
  rw [←e]
  exact live

#print axioms incoming
#print axioms sources
end CollatzConjecture.Row314Incoming89

namespace CollatzConjecture.Row314Incoming881
open TriplingOneFamilySparseRequests Row314Packed
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission
abbrev buyer (t : ℕ) := 270650026+322486272*t

theorem incoming (q : RequestRay) (mem : q∈TriplingMersenneSupport.paperRequests)
    (u t : ℕ) (eq : parent q u=buyer t) : source q u=4*buyer t-1 := by
  rcases all_requests q mem with h|⟨_,_,h⟩
  · subst q
    change 154+144*u=270650026+322486272*t at eq
    change 615+576*u=4*(270650026+322486272*t)-1
    omega
  exact (miss_sound _ _ q h u t eq).elim

theorem sources {t : ℕ} (call : TriplingMersenneSupport.S (buyer t)) :
    OneFamilyRetainedSource.live (4*buyer t-1) := by
  obtain ⟨q,hq,j,_,eq,_,life⟩ := sparse_iff.mp call
  rw [←incoming q hq j t eq]
  exact life

#print axioms incoming
#print axioms sources
end CollatzConjecture.Row314Incoming881
