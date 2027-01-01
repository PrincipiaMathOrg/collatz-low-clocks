import Collatz.Community.Ledger.OneFamilySparse14310SecondForms
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparse14310Earlier
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd TriplingPaperOccupancyCensus
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def buyer (j : ℕ) := 6044927064522634+12824703626379264*j
def donor (j : ℕ) := 3498221680858+7421703487488*j
def issuer (j : ℕ) := 2073020255323+4398046511104*j
def front (j : ℕ) := 3594327164444+7625597484987*j
def small (j : ℕ) := 9860979875+20920706406*j
def wholeBuyer (k : ℕ) := 534757258+509607936*k
def wholeDonor (k : ℕ) := 309466+294912*k

def Fits (r d : RequestRay) : Prop :=
  r.sourceBase=d.sourceBase ∧ r.sourceStride=d.sourceStride ∧
  r.parentBase=1728*d.parentBase+10 ∧ r.parentStride=1728*d.parentStride ∧ 0<d.parentStride
instance (r d : RequestRay) : Decidable (Fits r d) := by unfold Fits; infer_instance
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def checkList (xs : List RequestRay) := xs.all (fun r =>
  OneFamilySparseDeadCylinder.rawCheck 534757258 509607936 r || xs.any (fun d => decide (Fits r d)))
def chunkPass (p : PackedChunk) := checkList (readChunk p)
def passGroup (g : List PackedChunk) := g.all chunkPass
def Table : Prop := checkList initialRequests=true ∧ verifiedPackedGroups.all passGroup=true

private theorem witness {r : RequestRay} (member : r∈paperRequests) (table : Table) :
    OneFamilySparseDeadCylinder.rawCheck 534757258 509607936 r=true ∨ ∃ d∈paperRequests,Fits r d := by
  have sheet : ∀ (xs : List RequestRay), checkList xs=true → r∈xs →
      (∀ d∈xs,d∈paperRequests) → (OneFamilySparseDeadCylinder.rawCheck 534757258 509607936 r=true ∨ ∃ d∈paperRequests,Fits r d) := by
    intro xs yes h includeRow
    have ok := List.all_eq_true.mp yes r h
    rcases (Bool.or_eq_true _ _).mp ok with dead|pair
    · exact Or.inl dead
    · obtain ⟨d,memberD,valid⟩ := List.any_eq_true.mp pair
      exact Or.inr ⟨d,includeRow d memberD,of_decide_eq_true valid⟩
  rw [original_numeric_rows] at member
  rcases List.mem_append.mp member with first|rest
  · apply sheet initialRequests table.1 first
    intro d hd
    rw [original_numeric_rows]
    exact List.mem_append_left _ hd
  · obtain ⟨p,hp,reading⟩ := List.mem_flatMap.mp rest
    obtain ⟨g,users,has⟩ := List.mem_flatten.mp hp
    have ok := List.all_eq_true.mp (List.all_eq_true.mp table.2 g users) p has
    apply sheet (readChunk p) ok reading
    intro d hd
    rw [original_numeric_rows]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,List.mem_flatten.mpr ⟨g,users,has⟩,hd⟩)

theorem whole_issued_of_table (table : Table) (j : ℕ) (onB : S (wholeBuyer j)) :
    S (wholeDonor j) := by
  obtain ⟨r,mem,t,_,filed,_,guard⟩ := sparse_iff.mp onB
  rcases witness mem table with dead|⟨d,memberD,ys,ss,ps,ds,stride⟩
  · have gone := OneFamilySparseDeadCylinder.sound dead filed
    rw [guard] at gone
    contradiction
  · have equal : parent r t=1728*parent d t+10 := by unfold parent;rw [ps,ds];ring
    have atD : parent d t=wholeDonor j := by rw [filed] at equal;unfold wholeBuyer at equal;unfold wholeDonor;omega
    have same : source r t=source d t := by unfold source;rw [ys,ss]
    rw [same] at guard
    have gate : parent d t%144=10 := by rw [atD];unfold wholeDonor;omega
    exact atD ▸ sparse_of_request memberD stride gate guard

theorem whole_strictly_less (j : ℕ) : wholeDonor j<wholeBuyer j := by unfold wholeDonor wholeBuyer; omega
theorem whole_earlier_of_table (table : Table) (j : ℕ) {P : ℕ → Prop}
    (below : TriplingAgreementBelowWith V P (wholeBuyer j)) : Q P (wholeDonor j) :=
  OneFamilySparseSourcePrice.comparison (by unfold wholeDonor; omega) (by unfold wholeDonor; omega)
    (whole_strictly_less j) (whole_issued_of_table table j) below

theorem earlier_of_table (table : Table) (j : ℕ) {P : ℕ → Prop}
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (donor j) := by
  have b : wholeBuyer (3*(3953972+8388608*j))=buyer j := by unfold wholeBuyer buyer;omega
  have d : wholeDonor (3*(3953972+8388608*j))=donor j := by unfold wholeDonor donor;omega
  rw [←b] at below
  rw [←d]
  exact whole_earlier_of_table table _ below

theorem whole_reduction_of_table (table : Table) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (wholeBuyer k)) :
    Q P (wholeBuyer k) ↔ (P (wholeDonor k) ↔ P (9*wholeBuyer k-1)) := by
  have ep := whole_earlier_of_table table k below
  change P (wholeDonor k) ↔ P (9*wholeDonor k-1) at ep
  have a := (label_iterate inv 10 (wholeBuyer k)).trans (Iff.of_eq (congrArg P
    (result 10 534757258 509607936 4700015 4478976 k (by decide +kernel))))
  have b := (label_iterate inv 4 (9*wholeDonor k-1)).trans (Iff.of_eq (congrArg P
    (show shortcutStep^[4] (9*wholeDonor k-1)=4700015+4478976*k by
      rw [show 9*wholeDonor k-1=2785193+2654208*k by unfold wholeDonor;omega]
      exact result 4 2785193 2654208 4700015 4478976 k (by decide +kernel))))
  have lower := (a.trans b.symm).trans ep.symm
  change (P (wholeBuyer k) ↔ P (9*wholeBuyer k-1)) ↔ _
  exact ⟨fun q => lower.symm.trans q,fun q => lower.trans q⟩

private theorem raw_lower (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    P (buyer j) ↔ P (53129241778031+112717121716224*j) := by
  have a := (label_iterate inv 10 (6044927064522634+12824703626379264*j)).trans
    (Iff.of_eq (congrArg P (result 10 6044927064522634 12824703626379264 53129241778031 112717121716224 j (by decide +kernel))))
  convert a using 2 <;> first | rfl | (dsimp [buyer,donor,front,small,issuer]; omega)

private theorem donor_upper (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    P (9*donor j-1) ↔ P (53129241778031+112717121716224*j) := by
  have a := (label_iterate inv 4 (31483995127721+66795331387392*j)).trans
    (Iff.of_eq (congrArg P (result 4 31483995127721 66795331387392 53129241778031 112717121716224 j (by decide +kernel))))
  convert a using 2 <;> first | rfl | (dsimp [buyer,donor,front,small,issuer]; omega)

private theorem donor_lower (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    P (donor j) ↔ P (front j+6) := by
  have a := (label_iterate inv 38 (3498221680858+7421703487488*j)).trans
    (Iff.of_eq (congrArg P (result 38 3498221680858 7421703487488 3594327164450 7625597484987 j (by decide +kernel))))
  convert a using 2 <;> first | rfl | (dsimp [buyer,donor,front,small,issuer]; omega)

private theorem raw_upper (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    P (9*buyer j-1) ↔ P (small j) := by
  have a := (label_iterate inv 43 (54404343580703705+115422332637413376*j)).trans
    (Iff.of_eq (congrArg P (result 43 54404343580703705 115422332637413376 9860979875 20920706406 j (by decide +kernel))))
  convert a using 2 <;> first | rfl | (dsimp [buyer,donor,front,small,issuer]; omega)

theorem source_clock (j : ℕ) : shortcutStep^[42] (issuer j)=front j :=
  result 42 2073020255323 4398046511104 3594327164444 7625597484987 j (by decide +kernel)

theorem one_label_of_table (table : Table) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (buyer j)) :
    Q P (buyer j) ↔ (P (front j+6) ↔ P 1) := by
  have ep := earlier_of_table table j below
  change P (donor j) ↔ P (9*donor j-1) at ep
  have lower := ((raw_lower j inv).trans (donor_upper j inv).symm).trans (ep.symm.trans (donor_lower j inv))
  have floor : buyer j≤V (buyer j) := by unfold V rank;split <;> omega
  have fee : 196609*small j≤buyer j := by unfold small buyer; omega
  have smallPaid := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<small j by unfold small;omega) (fee.trans floor)
  have upper := (raw_upper j inv).trans smallPaid
  change (P (buyer j) ↔ P (9*buyer j-1)) ↔ _
  exact ⟨fun q => lower.symm.trans (q.trans upper),fun q => lower.trans (q.trans upper.symm)⟩

theorem hard_of_table (table : Table) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (buyer (3453547607+17179869184*k))) :
    Q P (buyer (3453547607+17179869184*k)) := by
  let j := 3453547607+17179869184*k
  have ep := earlier_of_table table j below
  change P (donor j) ↔ P (9*donor j-1) at ep
  have va : donor j=25631206322575958522074+127503895037480420769792*k := by dsimp [donor,j]; omega
  have atY := (label_iterate inv 72 (donor j)).trans (Iff.of_eq (congrArg P (show shortcutStep^[72] (donor j)=197961530249077689592+984770902183611232881*k by
    rw [va];exact result 72 25631206322575958522074 127503895037480420769792 197961530249077689592 984770902183611232881 k (by decide +kernel))))
  have floor : buyer j ≤ V (buyer j) := by unfold V rank;split <;> omega
  have fee : 196609*(197961530249077689592+984770902183611232881*k)≤buyer j := by dsimp [buyer,j]; omega
  have paid := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<197961530249077689592+984770902183611232881*k by omega) (fee.trans floor)
  exact (one_label_of_table table j inv below).mpr ((donor_lower j inv).symm.trans (atY.trans paid))
#print axioms whole_issued_of_table
#print axioms whole_reduction_of_table
#print axioms earlier_of_table
#print axioms one_label_of_table
#print axioms hard_of_table
end CollatzConjecture.OneFamilySparse14310Earlier
