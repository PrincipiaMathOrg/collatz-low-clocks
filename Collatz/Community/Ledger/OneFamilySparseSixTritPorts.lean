import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparseSixTrit
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd TriplingPaperOccupancyCensus OneFamilySparseSourceTransport
open private row keeps iter move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open OneFamilySparseDeadCylinder (rawCheck)
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

private def own_row2861 : RequestRay := ⟨506599,497664,218851210,214990848⟩
private def ok_row2861 (r : RequestRay) := decide (r=own_row2861) || rawCheck 490612975498 626913312768 r
private def own_row1449 : RequestRay := ⟨767067,497664,372795274,241864704⟩
private def ok_row1449 (r : RequestRay) := decide (r=own_row1449) || rawCheck 1329661208458 5642219814912 r
private def own_row4990 : RequestRay := ⟨607215,497664,221330314,181398528⟩
private def ok_row4990 (r : RequestRay) := decide (r=own_row4990) || rawCheck 643641909130 8463329722368 r
def checkRow (r : RequestRay) := ok_row2861 r && (ok_row1449 r && ok_row4990 r)
private def loan86 : RequestRay := ⟨155367,82944,8838730,4718592⟩
private def bl86 := numericGroup00[1]'(by decide)
private theorem mem86 : loan86∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl86,List.mem_flatten.mpr ⟨numericGroup00,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=0) (show verifiedPackedGroups[0]?=some numericGroup00 from rfl)
  · exact List.getElem_mem (n:=1) (by decide : 1<numericGroup00.length)
  · apply List.mem_of_getElem? (i:=20)
    decide +kernel
private def loan167 : RequestRay := ⟨101791,82944,2895418,2359296⟩
private def bl167 := numericGroup00[2]'(by decide)
private theorem mem167 : loan167∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl167,List.mem_flatten.mpr ⟨numericGroup00,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=0) (show verifiedPackedGroups[0]?=some numericGroup00 from rfl)
  · exact List.getElem_mem (n:=2) (by decide : 2<numericGroup00.length)
  · apply List.mem_of_getElem? (i:=37)
    decide +kernel
private def loan1450 : RequestRay := ⟨767067,497664,232734250,150994944⟩
private def bl1450 := numericGroup01[6]'(by decide)
private theorem mem1450 : loan1450∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl1450,List.mem_flatten.mpr ⟨numericGroup01,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=1) (show verifiedPackedGroups[1]?=some numericGroup01 from rfl)
  · exact List.getElem_mem (n:=6) (by decide : 6<numericGroup01.length)
  · apply List.mem_of_getElem? (i:=40)
    decide +kernel
private def loan2862 : RequestRay := ⟨506599,497664,76853098,75497472⟩
private def bl2862 := numericGroup02[12]'(by decide)
private theorem mem2862 : loan2862∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl2862,List.mem_flatten.mpr ⟨numericGroup02,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=2) (show verifiedPackedGroups[2]?=some numericGroup02 from rfl)
  · exact List.getElem_mem (n:=12) (by decide : 12<numericGroup02.length)
  · apply List.mem_of_getElem? (i:=44)
    decide +kernel
private def loan4466 : RequestRay := ⟨546927,497664,39378826,35831808⟩
private def bl4466 := numericGroup04[5]'(by decide)
private theorem mem4466 : loan4466∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl4466,List.mem_flatten.mpr ⟨numericGroup04,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=4) (show verifiedPackedGroups[4]?=some numericGroup04 from rfl)
  · exact List.getElem_mem (n:=5) (by decide : 5<numericGroup04.length)
  · apply List.mem_of_getElem? (i:=48)
    decide +kernel
private def loan4991 : RequestRay := ⟨607215,497664,184233898,150994944⟩
private def bl4991 := numericGroup04[13]'(by decide)
private theorem mem4991 : loan4991∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl4991,List.mem_flatten.mpr ⟨numericGroup04,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=4) (show verifiedPackedGroups[4]?=some numericGroup04 from rfl)
  · exact List.getElem_mem (n:=13) (by decide : 13<numericGroup04.length)
  · apply List.mem_of_getElem? (i:=61)
    decide +kernel
private theorem issue_row2861_0 (j : ℕ) (issued : S (20427990922+156728328192*j) → drops (47287015+362797056*j) (Nat.size (47287015+362797056*j)) (47287015+362797056*j)=false) (live : S (20427990922+156728328192*j)) : S (7173615466+55037657088*j) := by
  have yy : source loan2862 (94+729*j)=(47287015+362797056*j) := by unfold source loan2862;dsimp;ring
  have dd : parent loan2862 (94+729*j)=(7173615466+55037657088*j) := by unfold parent loan2862;dsimp;ring
  rw [←dd]
  apply sparse_of_request mem2862 (by decide)
  · rw [dd];omega
  · rw [yy];exact issued live
private theorem issue_row2861_1 (j : ℕ) (issued : S (20427990922+156728328192*j) → drops (47287015+362797056*j) (Nat.size (47287015+362797056*j)) (47287015+362797056*j)=false) (live : S (20427990922+156728328192*j)) : S (2519129674+19327352832*j) := by
  have yy : source loan86 (532+4096*j)=(44281575+339738624*j) := by unfold source loan86;dsimp;ring
  have dd : parent loan86 (532+4096*j)=(2519129674+19327352832*j) := by unfold parent loan86;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(47287015+362797056*j)) (p:=12) (q:=1) mem86 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (44281575+339738624*j)≤(47287015+362797056*j) by omega);omega
  · rw [yy];exact keeps _ _ 12 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 44281575 339738624 12 70930523 544195584 j (by decide +kernel) (by decide +kernel)).trans (row 47287015 362797056 1 70930523 544195584 j (by decide +kernel) (by decide +kernel)).symm
  · exact issued live
theorem row2861_of_source (j : ℕ) (issued : S (20427990922+156728328192*j) → drops (47287015+362797056*j) (Nat.size (47287015+362797056*j)) (47287015+362797056*j)=false) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (20427990922+156728328192*j)) : Q P (20427990922+156728328192*j) := by
  have edge0 : P (20427990922+156728328192*j) ↔ P (22672167065+173946175488*j) := by
    exact move inv ((row 20427990922 156728328192 10 179542889 1377495072 j (by decide +kernel) (by decide +kernel)).trans (row 22672167065 173946175488 26 179542889 1377495072 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (22672167065+173946175488*j) ↔ P (2519129674+19327352832*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(2519129674+19327352832*j)) (by omega) (by omega) (by omega) (issue_row2861_1 j issued) below
    change P (2519129674+19327352832*j) ↔ P (9*(2519129674+19327352832*j)-1) at loan
    rw [show 9*(2519129674+19327352832*j)-1=(22672167065+173946175488*j) by omega] at loan
    exact loan.symm
  have edge2 : P (2519129674+19327352832*j) ↔ P (7173615466+55037657088*j) := by
    exact move inv ((row 2519129674 19327352832 28 14961908 114791256 j (by decide +kernel) (by decide +kernel)).trans (row 7173615466 55037657088 20 14961908 114791256 j (by decide +kernel) (by decide +kernel)).symm)
  have edge3 : P (7173615466+55037657088*j) ↔ P (64562539193+495338913792*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(7173615466+55037657088*j)) (by omega) (by omega) (by omega) (issue_row2861_0 j issued) below
    change P (7173615466+55037657088*j) ↔ P (9*(7173615466+55037657088*j)-1) at loan
    rw [show 9*(7173615466+55037657088*j)-1=(64562539193+495338913792*j) by omega] at loan
    exact loan
  have edge4 : P (64562539193+495338913792*j) ↔ P (183851918297+1410554953728*j) := by
    exact move inv ((row 64562539193 495338913792 20 3635743502 27894275208 j (by decide +kernel) (by decide +kernel)).trans (row 183851918297 1410554953728 12 3635743502 27894275208 j (by decide +kernel) (by decide +kernel)).symm)
  change P (20427990922+156728328192*j) ↔ P (9*(20427990922+156728328192*j)-1)
  rw [show 9*(20427990922+156728328192*j)-1=(183851918297+1410554953728*j) by omega]
  exact edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))
private theorem issue_row1449_0 (j : ℕ) (issued : S (95425623946+176319369216*j) → drops (196349019+362797056*j) (Nat.size (196349019+362797056*j)) (196349019+362797056*j)=false) (live : S (95425623946+176319369216*j)) : S (59573747242+110075314176*j) := by
  have yy : source loan1450 (393+729*j)=(196349019+362797056*j) := by unfold source loan1450;dsimp;ring
  have dd : parent loan1450 (393+729*j)=(59573747242+110075314176*j) := by unfold parent loan1450;dsimp;ring
  rw [←dd]
  apply sparse_of_request mem1450 (by decide)
  · rw [dd];omega
  · rw [yy];exact issued live
private theorem issue_row1449_3 (j : ℕ) (issued : S (95425623946+176319369216*j) → drops (196349019+362797056*j) (Nat.size (196349019+362797056*j)) (196349019+362797056*j)=false) (live : S (95425623946+176319369216*j)) : S (9928957834+18345885696*j) := by
  have yy : source loan4466 (276+512*j)=(137902191+254803968*j) := by unfold source loan4466;dsimp;ring
  have dd : parent loan4466 (276+512*j)=(9928957834+18345885696*j) := by unfold parent loan4466;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(196349019+362797056*j)) (p:=13) (q:=4) mem4466 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (137902191+254803968*j)≤(196349019+362797056*j) by omega);omega
  · rw [yy];exact keeps _ _ 13 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 137902191 254803968 13 331338971 612220032 j (by decide +kernel) (by decide +kernel)).trans (row 196349019 362797056 4 331338971 612220032 j (by decide +kernel) (by decide +kernel)).symm
  · exact issued live
theorem row1449_of_source (j : ℕ) (issued : S (95425623946+176319369216*j) → drops (196349019+362797056*j) (Nat.size (196349019+362797056*j)) (196349019+362797056*j)=false) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (95425623946+176319369216*j)) : Q P (95425623946+176319369216*j) := by
  have edge0 : P (95425623946+176319369216*j) ↔ P (89360620505+165112971264*j) := by
    exact move inv ((row 95425623946 176319369216 10 838701773 1549681956 j (by decide +kernel) (by decide +kernel)).trans (row 89360620505 165112971264 21 838701773 1549681956 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (89360620505+165112971264*j) ↔ P (9928957834+18345885696*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(9928957834+18345885696*j)) (by omega) (by omega) (by omega) (issue_row1449_3 j issued) below
    change P (9928957834+18345885696*j) ↔ P (9*(9928957834+18345885696*j)-1) at loan
    rw [show 9*(9928957834+18345885696*j)-1=(89360620505+165112971264*j) by omega] at loan
    exact loan.symm
  have edge2 : P (9928957834+18345885696*j) ↔ P (59573747242+110075314176*j) := by
    exact move inv ((row 9928957834 18345885696 11 130899347 241864704 j (by decide +kernel) (by decide +kernel)).trans (row 59573747242 110075314176 12 130899347 241864704 j (by decide +kernel) (by decide +kernel)).symm)
  have edge3 : P (59573747242+110075314176*j) ↔ P (536163725177+990677827584*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(59573747242+110075314176*j)) (by omega) (by omega) (by omega) (issue_row1449_0 j issued) below
    change P (59573747242+110075314176*j) ↔ P (9*(59573747242+110075314176*j)-1) at loan
    rw [show 9*(59573747242+110075314176*j)-1=(536163725177+990677827584*j) by omega] at loan
    exact loan
  have edge4 : P (536163725177+990677827584*j) ↔ P (858830615513+1586874322944*j) := by
    exact move inv ((row 536163725177 990677827584 22 22644947870 41841412812 j (by decide +kernel) (by decide +kernel)).trans (row 858830615513 1586874322944 10 22644947870 41841412812 j (by decide +kernel) (by decide +kernel)).symm)
  change P (95425623946+176319369216*j) ↔ P (9*(95425623946+176319369216*j)-1)
  rw [show 9*(95425623946+176319369216*j)-1=(858830615513+1586874322944*j) by omega]
  exact edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))
private theorem issue_row4990_0 (j : ℕ) (issued : S (114683801482+132239526912*j) → drops (314633199+362797056*j) (Nat.size (314633199+362797056*j)) (314633199+362797056*j)=false) (live : S (114683801482+132239526912*j)) : S (95462043562+110075314176*j) := by
  have yy : source loan4991 (631+729*j)=(314633199+362797056*j) := by unfold source loan4991;dsimp;ring
  have dd : parent loan4991 (631+729*j)=(95462043562+110075314176*j) := by unfold parent loan4991;dsimp;ring
  rw [←dd]
  apply sparse_of_request mem4991 (by decide)
  · rw [dd];omega
  · rw [yy];exact issued live
private theorem issue_row4990_1 (j : ℕ) (issued : S (114683801482+132239526912*j) → drops (314633199+362797056*j) (Nat.size (314633199+362797056*j)) (314633199+362797056*j)=false) (live : S (114683801482+132239526912*j)) : S (8380755514+9663676416*j) := by
  have yy : source loan167 (3551+4096*j)=(294635935+339738624*j) := by unfold source loan167;dsimp;ring
  have dd : parent loan167 (3551+4096*j)=(8380755514+9663676416*j) := by unfold parent loan167;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(314633199+362797056*j)) (p:=12) (q:=1) mem167 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (294635935+339738624*j)≤(314633199+362797056*j) by omega);omega
  · rw [yy];exact keeps _ _ 12 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 294635935 339738624 12 471949799 544195584 j (by decide +kernel) (by decide +kernel)).trans (row 314633199 362797056 1 471949799 544195584 j (by decide +kernel) (by decide +kernel)).symm
  · exact issued live
theorem row4990_of_source (j : ℕ) (issued : S (114683801482+132239526912*j) → drops (314633199+362797056*j) (Nat.size (314633199+362797056*j)) (314633199+362797056*j)=false) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (114683801482+132239526912*j)) : Q P (114683801482+132239526912*j) := by
  have edge0 : P (114683801482+132239526912*j) ↔ P (75426799625+86973087744*j) := by
    exact move inv ((row 114683801482 132239526912 10 1007963099 1162261467 j (by decide +kernel) (by decide +kernel)).trans (row 75426799625 86973087744 30 1007963099 1162261467 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (75426799625+86973087744*j) ↔ P (8380755514+9663676416*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(8380755514+9663676416*j)) (by omega) (by omega) (by omega) (issue_row4990_1 j issued) below
    change P (8380755514+9663676416*j) ↔ P (9*(8380755514+9663676416*j)-1) at loan
    rw [show 9*(8380755514+9663676416*j)-1=(75426799625+86973087744*j) by omega] at loan
    exact loan.symm
  have edge2 : P (8380755514+9663676416*j) ↔ P (95462043562+110075314176*j) := by
    exact move inv ((row 8380755514 9663676416 20 1415849402 1632586752 j (by decide +kernel) (by decide +kernel)).trans (row 95462043562 110075314176 14 1415849402 1632586752 j (by decide +kernel) (by decide +kernel)).symm)
  have edge3 : P (95462043562+110075314176*j) ↔ P (859158392057+990677827584*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(95462043562+110075314176*j)) (by omega) (by omega) (by omega) (issue_row4990_0 j issued) below
    change P (95462043562+110075314176*j) ↔ P (9*(95462043562+110075314176*j)-1) at loan
    rw [show 9*(95462043562+110075314176*j)-1=(859158392057+990677827584*j) by omega] at loan
    exact loan
  have edge4 : P (859158392057+990677827584*j) ↔ P (1032154213337+1190155742208*j) := by
    exact move inv ((row 859158392057 990677827584 24 27215003672 31381059609 j (by decide +kernel) (by decide +kernel)).trans (row 1032154213337 1190155742208 10 27215003672 31381059609 j (by decide +kernel) (by decide +kernel)).symm)
  change P (114683801482+132239526912*j) ↔ P (9*(114683801482+132239526912*j)-1)
  rw [show 9*(114683801482+132239526912*j)-1=(1032154213337+1190155742208*j) by omega]
  exact edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4))))
theorem source_row2861 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (490612975498+626913312768*j)) : drops (1135678183+1451188224*j) (Nat.size (1135678183+1451188224*j)) (1135678183+1451188224*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_row2861 f=true := (Bool.and_eq_true_iff.mp ok).1
  simp only [ok_row2861,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(2281+2916*j) := by dsimp [parent,own_row2861] at filed;omega
    subst w
    have same : source own_row2861 (2281+2916*j)=(1135678183+1451188224*j) := by unfold source own_row2861;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))

theorem source_row1449 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (1329661208458+5642219814912*j)) : drops (2735928411+11609505792*j) (Nat.size (2735928411+11609505792*j)) (2735928411+11609505792*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_row1449 f=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  simp only [ok_row1449,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(5496+23328*j) := by dsimp [parent,own_row1449] at filed;omega
    subst w
    have same : source own_row1449 (5496+23328*j)=(2735928411+11609505792*j) := by unfold source own_row1449;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))

theorem source_row4990 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (643641909130+8463329722368*j)) : drops (1765821423+23219011584*j) (Nat.size (1765821423+23219011584*j)) (1765821423+23219011584*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_row4990 f=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  simp only [ok_row4990,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(3547+46656*j) := by dsimp [parent,own_row4990] at filed;omega
    subst w
    have same : source own_row4990 (3547+46656*j)=(1765821423+23219011584*j) := by unfold source own_row4990;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))
#print axioms row2861_of_source
#print axioms row1449_of_source
#print axioms row4990_of_source
end CollatzConjecture.OneFamilySparseSixTrit
