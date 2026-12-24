import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparse3201Negative
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd TriplingPaperOccupancyCensus OneFamilySparseSourceTransport
open private row keeps iter move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open OneFamilySparseDeadCylinder (rawCheck)
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

def owner : RequestRay := ⟨795367,497664,2013274,1259712⟩
def checkRow (r : RequestRay) := decide (r=owner) || rawCheck 119101962244186 1444408272617472 r
private def loan : RequestRay := ⟨988071,497664,292762,147456⟩
private def block := numericGroup00[7]'(by decide)
private theorem mem : loan∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block,List.mem_flatten.mpr ⟨numericGroup00,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=0) (show verifiedPackedGroups[0]?=some numericGroup00 from rfl)
  · exact List.getElem_mem (n:=7) (by decide : 7<numericGroup00.length)
  · apply List.mem_of_getElem? (i:=47)
    decide +kernel

theorem earlier_of_table (catalogue : paperRequests.all checkRow=true) (j : ℕ) :
    S (119101962244186+1444408272617472*j) → S (13055432636314+158329674399744*j) := by
  intro live
  obtain ⟨f,member,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp catalogue f member
  simp only [checkRow,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl|dead
  · have bound : w=(94546976+1146617856*j) := by dsimp [parent,owner] at filed;omega
    subst w
    have eqN : source owner (94546976+1146617856*j)=(47052627059431+570630428688384*j) := by unfold source owner;dsimp;ring
    rw [eqN] at held
    have yy : source loan (88537817+1073741824*j)=(44062085147559+534362651099136*j) := by unfold source loan;dsimp;ring
    have dd : parent loan (88537817+1073741824*j)=(13055432636314+158329674399744*j) := by unfold parent loan;dsimp;ring
    rw [←dd]
    apply OneFamilySparseSourcePrice.issued_by_contact (n:=(47052627059431+570630428688384*j)) (p:=11) (q:=0) mem (by decide)
    · rw [dd];omega
    · rw [yy];omega
    · rw [yy];have le:=Nat.size_le_size (show (44062085147559+534362651099136*j)≤(47052627059431+570630428688384*j) by omega);omega
    · rw [yy];exact keeps _ _ 11 j (by decide +kernel)
    · rw [yy,iter];change shortcutStep^[11] (44062085147559+534362651099136*j)=(47052627059431+570630428688384*j)
      exact row 44062085147559 534362651099136 11 47052627059431 570630428688384 j (by decide +kernel) (by decide +kernel)
    · exact held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))

theorem price_of_table (table : paperRequests.all checkRow=true) (j : ℕ) : V (13055432636314+158329674399744*j)<V (119101962244186+1444408272617472*j) :=
  OneFamilySparseSourcePrice.strictly_earlier (by omega) (earlier_of_table table j)

theorem lower_of_table (table : paperRequests.all checkRow=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (119101962244186+1444408272617472*j)) :
    Q P (119101962244186+1444408272617472*j) ↔ (P (119101962244186+1444408272617472*j) ↔ P (13055432636314+158329674399744*j)) := by
  have prev:=OneFamilySparseSourcePrice.comparison (d:=(13055432636314+158329674399744*j)) (by omega) (by omega) (by omega) (earlier_of_table table j) below
  change P (13055432636314+158329674399744*j) ↔ P (9*(13055432636314+158329674399744*j)-1) at prev
  have top : P (1071917660197673+12999674453557248*j) ↔ P (117498893726825+1424967069597696*j) :=
    move inv ((row 1071917660197673 12999674453557248 25 50931661717874 617673396283947 j (by decide +kernel) (by decide +kernel)).trans (row 117498893726825 1424967069597696 44 50931661717874 617673396283947 j (by decide +kernel) (by decide +kernel)).symm)
  have hi : P (9*(119101962244186+1444408272617472*j)-1) ↔ P (9*(13055432636314+158329674399744*j)-1) := by
    rw [show 9*(119101962244186+1444408272617472*j)-1=(1071917660197673+12999674453557248*j) by omega,show 9*(13055432636314+158329674399744*j)-1=(117498893726825+1424967069597696*j) by omega];exact top
  change (P (119101962244186+1444408272617472*j) ↔ P (9*(119101962244186+1444408272617472*j)-1)) ↔ (P (119101962244186+1444408272617472*j) ↔ P (13055432636314+158329674399744*j))
  exact ⟨fun h=>h.trans (hi.trans prev.symm),fun h=>h.trans (prev.trans hi.symm)⟩

theorem original_of_table (table : paperRequests.all checkRow=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (630352506614429429929529434+50820598111960224220739272704*j)) : Q P (630352506614429429929529434+50820598111960224220739272704*j) := by
  let k:= 436408817759+35184372088832*j
  have buyer : (119101962244186+1444408272617472*k)=(630352506614429429929529434+50820598111960224220739272704*j) := by dsimp [k];ring
  have donor : (13055432636314+158329674399744*k)=(69096466020972742444890010+5570730176784211237046059008*j) := by dsimp [k];ring
  have before : TriplingAgreementBelowWith V P (119101962244186+1444408272617472*k) := by rw [buyer];exact below
  have lower:=lower_of_table (P:=P) table k inv before
  rw [buyer,donor] at lower
  apply lower.mpr
  have bbound : (630352506614429429929529434+50820598111960224220739272704*j) ≤ V (630352506614429429929529434+50820598111960224220739272704*j) := by unfold V rank;split <;> omega
  have lo:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<(2968145547585983170030+239299329230617529590083*j) by omega) (show 196609*(2968145547585983170030+239299329230617529590083*j)≤V (630352506614429429929529434+50820598111960224220739272704*j) by omega)
  have hi:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<(2567807085748309573636+207023039592163656597504*j) by omega) (show 196609*(2567807085748309573636+207023039592163656597504*j)≤V (630352506614429429929529434+50820598111960224220739272704*j) by omega)
  have origin:=label_iterate inv 70 (630352506614429429929529434+50820598111960224220739272704*j)
  have prior:=label_iterate inv 48 (69096466020972742444890010+5570730176784211237046059008*j)
  rw [row 630352506614429429929529434 50820598111960224220739272704 70 2968145547585983170030 239299329230617529590083 j (by decide +kernel) (by decide +kernel)] at origin
  rw [row 69096466020972742444890010 5570730176784211237046059008 48 2567807085748309573636 207023039592163656597504 j (by decide +kernel) (by decide +kernel)] at prior
  exact origin.trans (lo.trans (hi.symm.trans prior.symm))

#print axioms earlier_of_table
#print axioms price_of_table
#print axioms lower_of_table
#print axioms original_of_table
end CollatzConjecture.OneFamilySparse3201Negative
