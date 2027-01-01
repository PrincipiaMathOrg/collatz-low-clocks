import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparseReturnExitBuyers
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd TriplingPaperOccupancyCensus OneFamilySparseSourceTransport
open private row keeps iter move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open OneFamilySparseDeadCylinder (rawCheck)
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

def owner8 : RequestRay := ⟨14959,13824,159562,147456⟩
def ok8 (r : RequestRay) := decide (r=owner8) || rawCheck 283951017802 743008370688 r
def owner6973 : RequestRay := ⟨799903,497664,8532298,5308416⟩
def ok6973 (r : RequestRay) := decide (r=owner6973) || rawCheck 270398009674 835884417024 r
def checkRow (r : RequestRay) := ok8 r && ok6973 r
private def loan8 : RequestRay := ⟨744991,497664,12728890,8503056⟩
private def block8 := numericGroup07[1]'(by decide)
private theorem mem8 : loan8 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block8,List.mem_flatten.mpr ⟨numericGroup07,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=7) (show verifiedPackedGroups[7]?=some numericGroup07 from rfl)
  · exact List.getElem_mem (n:=1) (by decide : 1<numericGroup07.length)
  · apply List.mem_of_getElem? (i:=9)
    decide +kernel
theorem original8_of_table (catalogue : paperRequests.all checkRow = true) (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (283951017802+743008370688*j)) : Q P (283951017802+743008370688*j) := by
  have send : S (283951017802+743008370688*j) → S (212963263354+557256278016*j) := by
    intro live
    obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
    have check := List.all_eq_true.mp catalogue f mem
    have good : ok8 f = true := (Bool.and_eq_true_iff.mp check).1
    simp only [ok8,Bool.or_eq_true,decide_eq_true_eq] at good
    rcases good with rfl | dead
    · have bound : w = (1925665+5038848*j) := by dsimp [parent,owner8] at filed;omega
      subst w
      have liveN : drops (26620407919+69657034752*j) (Nat.size (26620407919+69657034752*j)) (26620407919+69657034752*j) = false := by
        have eqN : source owner8 (1925665+5038848*j)=(26620407919+69657034752*j) := by unfold source owner8;dsimp;ring
        rw [eqN] at held
        exact held
      have y : source loan8 (25044+65536*j)=(12464242207+32614907904*j) := by unfold source loan8;dsimp;ring
      have d : parent loan8 (25044+65536*j)=(212963263354+557256278016*j) := by unfold parent loan8;dsimp;ring
      rw [←d]
      apply OneFamilySparseSourcePrice.issued_by_contact (n:=(26620407919+69657034752*j)) (p:=10) (q:=0) (mem8) (by decide)
      · rw [d];omega
      · rw [y];omega
      · rw [y];have hn:=Nat.size_le_size (show (12464242207+32614907904*j)≤(26620407919+69657034752*j) by omega);omega
      · rw [y];exact keeps _ _ 10 j (by decide +kernel)
      · rw [y,iter]; change shortcutStep^[10] (12464242207+32614907904*j)=(26620407919+69657034752*j)
        exact row 12464242207 32614907904 10 26620407919 69657034752 j (by decide +kernel) (by decide +kernel)
      · exact liveN
    · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (invalid.symm.trans held))
  have loan := OneFamilySparseSourcePrice.comparison (d:=(212963263354+557256278016*j)) (by omega) (by omega) (by omega) send below
  change P _ ↔ P _
  have m0 := move inv ((row 283951017802 743008370688 22 971409498983 2541865828329 j (by decide +kernel) (by decide +kernel)).trans
    (row 212963263354 557256278016 20 971409498983 2541865828329 j (by decide +kernel) (by decide +kernel)).symm)
  have m1 := move inv ((row 2555559160217 6687075336192 22 11992709864 31381059609 j (by decide +kernel) (by decide +kernel)).trans
    (row 1916669370185 5015306502144 20 11992709864 31381059609 j (by decide +kernel) (by decide +kernel)).symm)
  have Btop : 9*(283951017802+743008370688*j)-1=(2555559160217+6687075336192*j) := by omega
  have Dtop : 9*(212963263354+557256278016*j)-1=(1916669370185+5015306502144*j) := by omega
  change P (212963263354+557256278016*j) ↔ P (9*(212963263354+557256278016*j)-1) at loan
  rw [Dtop] at loan
  rw [Btop]
  exact m0.trans (loan.trans m1.symm)

private def loan6973 : RequestRay := ⟨5996223,5971968,153676666,153055008⟩
private def block6973 := numericGroup17[3]'(by decide)
private theorem mem6973 : loan6973 ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block6973,List.mem_flatten.mpr ⟨numericGroup17,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]?=some numericGroup17 from rfl)
  · exact List.getElem_mem (n:=3) (by decide : 3<numericGroup17.length)
  · apply List.mem_of_getElem? (i:=56)
    decide +kernel
theorem original6973_of_table (catalogue : paperRequests.all checkRow = true) (j : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (270398009674+835884417024*j)) : Q P (270398009674+835884417024*j) := by
  have send : S (270398009674+835884417024*j) → S (202798507258+626913312768*j) := by
    intro live
    obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
    have check := List.all_eq_true.mp catalogue f mem
    have good : ok6973 f = true := (Bool.and_eq_true_iff.mp check).2
    simp only [ok6973,Bool.or_eq_true,decide_eq_true_eq] at good
    rcases good with rfl | dead
    · have bound : w = (50936+157464*j) := by dsimp [parent,owner6973] at filed;omega
      subst w
      have liveN : drops (25349813407+78364164096*j) (Nat.size (25349813407+78364164096*j)) (25349813407+78364164096*j) = false := by
        have eqN : source owner6973 (50936+157464*j)=(25349813407+78364164096*j) := by unfold source owner6973;dsimp;ring
        rw [eqN] at held
        exact held
      have y : source loan6973 (1324+4096*j)=(7912881855+24461180928*j) := by unfold source loan6973;dsimp;ring
      have d : parent loan6973 (1324+4096*j)=(202798507258+626913312768*j) := by unfold parent loan6973;dsimp;ring
      rw [←d]
      apply OneFamilySparseSourcePrice.issued_by_contact (n:=(25349813407+78364164096*j)) (p:=11) (q:=0) (mem6973) (by decide)
      · rw [d];omega
      · rw [y];omega
      · rw [y];have hn:=Nat.size_le_size (show (7912881855+24461180928*j)≤(25349813407+78364164096*j) by omega);omega
      · rw [y];exact keeps _ _ 11 j (by decide +kernel)
      · rw [y,iter]; change shortcutStep^[11] (7912881855+24461180928*j)=(25349813407+78364164096*j)
        exact row 7912881855 24461180928 11 25349813407 78364164096 j (by decide +kernel) (by decide +kernel)
      · exact liveN
    · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
      exact False.elim (Bool.noConfusion (invalid.symm.trans held))
  have loan := OneFamilySparseSourcePrice.comparison (d:=(202798507258+626913312768*j)) (by omega) (by omega) (by omega) send below
  change P _ ↔ P _
  have m0 := move inv ((row 270398009674 835884417024 19 274087121327 847288609443 j (by decide +kernel) (by decide +kernel)).trans
    (row 202798507258 626913312768 17 274087121327 847288609443 j (by decide +kernel) (by decide +kernel)).symm)
  have m1 := move inv ((row 2433582087065 7522959753216 19 30454124591 94143178827 j (by decide +kernel) (by decide +kernel)).trans
    (row 1825186565321 5642219814912 17 30454124591 94143178827 j (by decide +kernel) (by decide +kernel)).symm)
  have Btop : 9*(270398009674+835884417024*j)-1=(2433582087065+7522959753216*j) := by omega
  have Dtop : 9*(202798507258+626913312768*j)-1=(1825186565321+5642219814912*j) := by omega
  change P (202798507258+626913312768*j) ↔ P (9*(202798507258+626913312768*j)-1) at loan
  rw [Dtop] at loan
  rw [Btop]
  exact m0.trans (loan.trans m1.symm)

#print axioms original8_of_table
#print axioms original6973_of_table
end CollatzConjecture.OneFamilySparseReturnExitBuyers
