import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparseJointNegative
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd TriplingPaperOccupancyCensus OneFamilySparseSourceTransport
open private row keeps iter move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open OneFamilySparseDeadCylinder (rawCheck)
set_option maxRecDepth 150000
set_option maxHeartbeats 10000000

private def own_minus17 : RequestRay := ⟨506599,497664,218851210,214990848⟩
private def ok_minus17 (r : RequestRay) := decide (r=own_minus17) || rawCheck 130205066102167078380726154 198517961374844625862262784 r
private def own_minus5 : RequestRay := ⟨506599,497664,218851210,214990848⟩
private def ok_minus5 (r : RequestRay) := decide (r=own_minus5) || rawCheck 150425998109268469642 189321481108517289984 r
private def own_minus1 : RequestRay := ⟨69447,41472,703162,419904⟩
private def ok_minus1 (r : RequestRay) := decide (r=own_minus1) || rawCheck 2919724694093565946 8874444426961747968 r
def checkRow (r : RequestRay) := ok_minus17 r && (ok_minus5 r && ok_minus1 r)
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
private def loan16051 : RequestRay := ⟨4615911,2985984,233416954,150994944⟩
private def bl16051 := numericGroup15[10]'(by decide)
private theorem mem16051 : loan16051∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl16051,List.mem_flatten.mpr ⟨numericGroup15,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=15) (show verifiedPackedGroups[15]?=some numericGroup15 from rfl)
  · exact List.getElem_mem (n:=10) (by decide : 10<numericGroup15.length)
  · apply List.mem_of_getElem? (i:=49)
    decide +kernel
private def loan16065 : RequestRay := ⟨4357863,2985984,1762943914,1207959552⟩
private def bl16065 := numericGroup15[10]'(by decide)
private theorem mem16065 : loan16065∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl16065,List.mem_flatten.mpr ⟨numericGroup15,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=15) (show verifiedPackedGroups[15]?=some numericGroup15 from rfl)
  · exact List.getElem_mem (n:=10) (by decide : 10<numericGroup15.length)
  · apply List.mem_of_getElem? (i:=63)
    decide +kernel
private def loan16066 : RequestRay := ⟨4357863,2985984,627532282,429981696⟩
private def bl16066 := numericGroup15[11]'(by decide)
private theorem mem16066 : loan16066∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl16066,List.mem_flatten.mpr ⟨numericGroup15,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=15) (show verifiedPackedGroups[15]?=some numericGroup15 from rfl)
  · exact List.getElem_mem (n:=11) (by decide : 11<numericGroup15.length)
  · apply List.mem_of_getElem? (i:=0)
    decide +kernel
private def loan17356 : RequestRay := ⟨5437567,2985984,68741578,37748736⟩
private def bl17356 := numericGroup16[15]'(by decide)
private theorem mem17356 : loan17356∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨bl17356,List.mem_flatten.mpr ⟨numericGroup16,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=16) (show verifiedPackedGroups[16]?=some numericGroup16 from rfl)
  · exact List.getElem_mem (n:=15) (by decide : 15<numericGroup16.length)
  · apply List.mem_of_getElem? (i:=10)
    decide +kernel
private theorem source_minus17 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (130205066102167078380726154+198517961374844625862262784*j)) : drops (301400615977238607362791+459532317997325522829312*j) (Nat.size (301400615977238607362791+459532317997325522829312*j)) (301400615977238607362791+459532317997325522829312*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_minus17 f=true := (Bool.and_eq_true_iff.mp ok).1
  simp only [ok_minus17,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(605630738765991928+923378661099307008*j) := by dsimp [parent,own_minus17] at filed;omega
    subst w
    have same : source own_minus17 (605630738765991928+923378661099307008*j)=(301400615977238607362791+459532317997325522829312*j) := by unfold source own_minus17;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))
private theorem issue_minus17_0 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (130205066102167078380726154+198517961374844625862262784*j)) : S (45723589742324790213259114+69712754611742420055883776*j) := by
  have yy : source loan2862 (605630738765991928+923378661099307008*j)=(301400615977238607362791+459532317997325522829312*j) := by unfold source loan2862;dsimp;ring
  have dd : parent loan2862 (605630738765991928+923378661099307008*j)=(45723589742324790213259114+69712754611742420055883776*j) := by unfold parent loan2862;dsimp;ring
  rw [←dd]
  apply sparse_of_request mem2862 (by decide)
  · rw [dd];omega
  · rw [yy];exact source_minus17 table j live
private theorem issue_minus17_5 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (130205066102167078380726154+198517961374844625862262784*j)) : S (114180047910112690573697962+174085318024506601157689344*j) := by
  have yy : source loan16065 (94523072168324299+144115188075855872*j)=(282244381125461667983079+430325645751496420098048*j) := by unfold source loan16065;dsimp;ring
  have dd : parent loan16065 (94523072168324299+144115188075855872*j)=(114180047910112690573697962+174085318024506601157689344*j) := by unfold parent loan16065;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(301400615977238607362791+459532317997325522829312*j)) (p:=12) (q:=1) mem16065 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (282244381125461667983079+430325645751496420098048*j)≤(301400615977238607362791+459532317997325522829312*j) by omega);omega
  · rw [yy];exact keeps _ _ 12 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 282244381125461667983079 430325645751496420098048 12 452100923965857911044187 689298476995988284243968 j (by decide +kernel) (by decide +kernel)).trans (row 301400615977238607362791 459532317997325522829312 1 452100923965857911044187 689298476995988284243968 j (by decide +kernel) (by decide +kernel)).symm
  · exact source_minus17 table j live
private theorem issue_minus17_6 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (130205066102167078380726154+198517961374844625862262784*j)) : S (40643190882066480189563386+61966892988215484494118912*j) := by
  have yy : source loan16066 (94523072168324299+144115188075855872*j)=(282244381125461667983079+430325645751496420098048*j) := by unfold source loan16066;dsimp;ring
  have dd : parent loan16066 (94523072168324299+144115188075855872*j)=(40643190882066480189563386+61966892988215484494118912*j) := by unfold parent loan16066;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(301400615977238607362791+459532317997325522829312*j)) (p:=12) (q:=1) mem16066 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (282244381125461667983079+430325645751496420098048*j)≤(301400615977238607362791+459532317997325522829312*j) by omega);omega
  · rw [yy];exact keeps _ _ 12 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 282244381125461667983079 430325645751496420098048 12 452100923965857911044187 689298476995988284243968 j (by decide +kernel) (by decide +kernel)).trans (row 301400615977238607362791 459532317997325522829312 1 452100923965857911044187 689298476995988284243968 j (by decide +kernel) (by decide +kernel)).symm
  · exact source_minus17 table j live
theorem minus17_of_table (table : paperRequests.all checkRow=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (130205066102167078380726154+198517961374844625862262784*j)) : Q P (130205066102167078380726154+198517961374844625862262784*j) := by
  have edge0 : P (130205066102167078380726154+198517961374844625862262784*j) ↔ P (114180047910112690573697962+174085318024506601157689344*j) := by
    exact move inv ((row 130205066102167078380726154 198517961374844625862262784 10 1144380463788577837330601 1744786769896095344492544 j (by decide +kernel) (by decide +kernel)).trans (row 114180047910112690573697962 174085318024506601157689344 32 1144380463788577837330601 1744786769896095344492544 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (114180047910112690573697962+174085318024506601157689344*j) ↔ P (1027620431191014215163281657+1566767862220559410419204096*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(114180047910112690573697962+174085318024506601157689344*j)) (by omega) (by omega) (by omega) (issue_minus17_5 table j) below
    change P (114180047910112690573697962+174085318024506601157689344*j) ↔ P (9*(114180047910112690573697962+174085318024506601157689344*j)-1) at loan
    rw [show 9*(114180047910112690573697962+174085318024506601157689344*j)-1=(1027620431191014215163281657+1566767862220559410419204096*j) by omega] at loan
    exact loan
  have edge2 : P (1027620431191014215163281657+1566767862220559410419204096*j) ↔ P (365788717938598321706070473+557702036893939360447070208*j) := by
    exact move inv ((row 1027620431191014215163281657 1566767862220559410419204096 14 411512307680923111919329283 627414791505681780502953984 j (by decide +kernel) (by decide +kernel)).trans (row 365788717938598321706070473 557702036893939360447070208 3 411512307680923111919329283 627414791505681780502953984 j (by decide +kernel) (by decide +kernel)).symm)
  have edge3 : P (365788717938598321706070473+557702036893939360447070208*j) ↔ P (40643190882066480189563386+61966892988215484494118912*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(40643190882066480189563386+61966892988215484494118912*j)) (by omega) (by omega) (by omega) (issue_minus17_6 table j) below
    change P (40643190882066480189563386+61966892988215484494118912*j) ↔ P (9*(40643190882066480189563386+61966892988215484494118912*j)-1) at loan
    rw [show 9*(40643190882066480189563386+61966892988215484494118912*j)-1=(365788717938598321706070473+557702036893939360447070208*j) by omega] at loan
    exact loan.symm
  have edge4 : P (40643190882066480189563386+61966892988215484494118912*j) ↔ P 1 := by
    have bbound : (130205066102167078380726154+198517961374844625862262784*j) ≤ V (130205066102167078380726154+198517961374844625862262784*j) := by unfold V rank;split <;> omega
    have fund:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below (show 0<(645897023756942488597+984770902183611232881*j) by omega) (show 196609*(645897023756942488597+984770902183611232881*j)≤V (130205066102167078380726154+198517961374844625862262784*j) by omega)
    have sh:=label_iterate inv 73 (40643190882066480189563386+61966892988215484494118912*j)
    rw [row 40643190882066480189563386 61966892988215484494118912 73 645897023756942488597 984770902183611232881 j (by decide +kernel) (by decide +kernel)] at sh
    exact (sh.trans fund)
  have edge5 : P 1 ↔ P (45723589742324790213259114+69712754611742420055883776*j) := by
    have bbound : (130205066102167078380726154+198517961374844625862262784*j) ≤ V (130205066102167078380726154+198517961374844625862262784*j) := by unfold V rank;split <;> omega
    have fund:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below (show 0<(566403100319454068737+863569998909114679296*j) by omega) (show 196609*(566403100319454068737+863569998909114679296*j)≤V (130205066102167078380726154+198517961374844625862262784*j) by omega)
    have sh:=label_iterate inv 48 (45723589742324790213259114+69712754611742420055883776*j)
    rw [row 45723589742324790213259114 69712754611742420055883776 48 566403100319454068737 863569998909114679296 j (by decide +kernel) (by decide +kernel)] at sh
    exact (sh.trans fund).symm
  have edge6 : P (45723589742324790213259114+69712754611742420055883776*j) ↔ P (411512307680923111919332025+627414791505681780502953984*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(45723589742324790213259114+69712754611742420055883776*j)) (by omega) (by omega) (by omega) (issue_minus17_0 table j) below
    change P (45723589742324790213259114+69712754611742420055883776*j) ↔ P (9*(45723589742324790213259114+69712754611742420055883776*j)-1) at loan
    rw [show 9*(45723589742324790213259114+69712754611742420055883776*j)-1=(411512307680923111919332025+627414791505681780502953984*j) by omega] at loan
    exact loan
  have edge7 : P (411512307680923111919332025+627414791505681780502953984*j) ↔ P (1171845594919503705426535385+1786661652373601632760365056*j) := by
    exact move inv ((row 411512307680923111919332025 627414791505681780502953984 20 23173704391718701205944670 35331932090395930725974016 j (by decide +kernel) (by decide +kernel)).trans (row 1171845594919503705426535385 1786661652373601632760365056 12 23173704391718701205944670 35331932090395930725974016 j (by decide +kernel) (by decide +kernel)).symm)
  change P (130205066102167078380726154+198517961374844625862262784*j) ↔ P (9*(130205066102167078380726154+198517961374844625862262784*j)-1)
  rw [show 9*(130205066102167078380726154+198517961374844625862262784*j)-1=(1171845594919503705426535385+1786661652373601632760365056*j) by omega]
  exact edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5.trans (edge6.trans (edge7)))))))
private theorem source_minus5 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (150425998109268469642+189321481108517289984*j)) : drops (348208328956639975+438244169232678912*j) (Nat.size (348208328956639975+438244169232678912*j)) (348208328956639975+438244169232678912*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_minus5 f=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  simp only [ok_minus5,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(699685588984+880602513408*j) := by dsimp [parent,own_minus5] at filed;omega
    subst w
    have same : source own_minus5 (699685588984+880602513408*j)=(348208328956639975+438244169232678912*j) := by unfold source own_minus5;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))
private theorem issue_minus5_0 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (150425998109268469642+189321481108517289984*j)) : S (52824493163199901546+66483263599150104576*j) := by
  have yy : source loan2862 (699685588984+880602513408*j)=(348208328956639975+438244169232678912*j) := by unfold source loan2862;dsimp;ring
  have dd : parent loan2862 (699685588984+880602513408*j)=(52824493163199901546+66483263599150104576*j) := by unfold parent loan2862;dsimp;ring
  rw [←dd]
  apply sparse_of_request mem2862 (by decide)
  · rw [dd];omega
  · rw [yy];exact source_minus5 table j live
private theorem issue_minus5_3 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (150425998109268469642+189321481108517289984*j)) : S (16489035512609876218+20752587082923245568*j) := by
  have yy : source loan16051 (109202567156+137438953472*j)=(326077118291357415+410390516044136448*j) := by unfold source loan16051;dsimp;ring
  have dd : parent loan16051 (109202567156+137438953472*j)=(16489035512609876218+20752587082923245568*j) := by unfold parent loan16051;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(348208328956639975+438244169232678912*j)) (p:=12) (q:=1) mem16051 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (326077118291357415+410390516044136448*j)≤(348208328956639975+438244169232678912*j) by omega);omega
  · rw [yy];exact keeps _ _ 12 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 326077118291357415 410390516044136448 12 522312493434959963 657366253849018368 j (by decide +kernel) (by decide +kernel)).trans (row 348208328956639975 438244169232678912 1 522312493434959963 657366253849018368 j (by decide +kernel) (by decide +kernel)).symm
  · exact source_minus5 table j live
theorem minus5_of_table (table : paperRequests.all checkRow=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (150425998109268469642+189321481108517289984*j)) : Q P (150425998109268469642+189321481108517289984*j) := by
  have edge0 : P (150425998109268469642+189321481108517289984*j) ↔ P (16489035512609876218+20752587082923245568*j) := by
    exact move inv ((row 150425998109268469642 189321481108517289984 10 1322103499007242409 1663958330055327744 j (by decide +kernel) (by decide +kernel)).trans (row 16489035512609876218 20752587082923245568 29 1322103499007242409 1663958330055327744 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (16489035512609876218+20752587082923245568*j) ↔ P (148401319613488885961+186773283746309210112*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(16489035512609876218+20752587082923245568*j)) (by omega) (by omega) (by omega) (issue_minus5_3 table j) below
    change P (16489035512609876218+20752587082923245568*j) ↔ P (9*(16489035512609876218+20752587082923245568*j)-1) at loan
    rw [show 9*(16489035512609876218+20752587082923245568*j)-1=(148401319613488885961+186773283746309210112*j) by omega] at loan
    exact loan
  have edge2 : P (148401319613488885961+186773283746309210112*j) ↔ P 1 := by
    have bbound : (150425998109268469642+189321481108517289984*j) ≤ V (150425998109268469642+189321481108517289984*j) := by unfold V rank;split <;> omega
    have fund:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below (show 0<(726253142765209+914039610015744*j) by omega) (show 196609*(726253142765209+914039610015744*j)≤V (150425998109268469642+189321481108517289984*j) by omega)
    have sh:=label_iterate inv 43 (148401319613488885961+186773283746309210112*j)
    rw [row 148401319613488885961 186773283746309210112 43 726253142765209 914039610015744 j (by decide +kernel) (by decide +kernel)] at sh
    exact (sh.trans fund)
  have edge3 : P 1 ↔ P (52824493163199901546+66483263599150104576*j) := by
    have bbound : (150425998109268469642+189321481108517289984*j) ≤ V (150425998109268469642+189321481108517289984*j) := by unfold V rank;split <;> omega
    have fund:=interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below (show 0<(490774404454913+617673396283947*j) by omega) (show 196609*(490774404454913+617673396283947*j)≤V (150425998109268469642+189321481108517289984*j) by omega)
    have sh:=label_iterate inv 50 (52824493163199901546+66483263599150104576*j)
    rw [row 52824493163199901546 66483263599150104576 50 490774404454913 617673396283947 j (by decide +kernel) (by decide +kernel)] at sh
    exact (sh.trans fund).symm
  have edge4 : P (52824493163199901546+66483263599150104576*j) ↔ P (475420438468799113913+598349372392350941184*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(52824493163199901546+66483263599150104576*j)) (by omega) (by omega) (by omega) (issue_minus5_0 table j) below
    change P (52824493163199901546+66483263599150104576*j) ↔ P (9*(52824493163199901546+66483263599150104576*j)-1) at loan
    rw [show 9*(52824493163199901546+66483263599150104576*j)-1=(475420438468799113913+598349372392350941184*j) by omega] at loan
    exact loan
  have edge5 : P (475420438468799113913+598349372392350941184*j) ↔ P (1353833982983416226777+1703893329976655609856*j) := by
    exact move inv ((row 475420438468799113913 598349372392350941184 20 26772595854896658782 33695156183620386816 j (by decide +kernel) (by decide +kernel)).trans (row 1353833982983416226777 1703893329976655609856 12 26772595854896658782 33695156183620386816 j (by decide +kernel) (by decide +kernel)).symm)
  change P (150425998109268469642+189321481108517289984*j) ↔ P (9*(150425998109268469642+189321481108517289984*j)-1)
  rw [show 9*(150425998109268469642+189321481108517289984*j)-1=(1353833982983416226777+1703893329976655609856*j) by omega]
  exact edge0.trans (edge1.trans (edge2.trans (edge3.trans (edge4.trans (edge5)))))
private theorem source_minus1 (table : paperRequests.all checkRow=true) (j : ℕ)
    (live : S (2919724694093565946+8874444426961747968*j)) : drops (288367871021586759+876488338465357824*j) (Nat.size (288367871021586759+876488338465357824*j)) (288367871021586759+876488338465357824*j)=false := by
  obtain ⟨f,mem,w,_,filed,_,held⟩ := sparse_iff.mp live
  have ok:=List.all_eq_true.mp table f mem
  have test : ok_minus1 f=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  simp only [ok_minus1,Bool.or_eq_true,decide_eq_true_eq] at test
  rcases test with rfl|dead
  · have eqw : w=(6953314791221+21134460321792*j) := by dsimp [parent,own_minus1] at filed;omega
    subst w
    have same : source own_minus1 (6953314791221+21134460321792*j)=(288367871021586759+876488338465357824*j) := by unfold source own_minus1;dsimp;ring
    rwa [same] at held
  · have invalid:=OneFamilySparseDeadCylinder.sound dead filed
    exact False.elim (Bool.noConfusion (invalid.symm.trans held))
private theorem issue_minus1_27 (table : paperRequests.all checkRow=true) (j : ℕ) (live : S (2919724694093565946+8874444426961747968*j)) : S (1706919274525288906+5188146770730811392*j) := by
  have yy : source loan17356 (45217918673+137438953472*j)=(135019981676316799+410390516044136448*j) := by unfold source loan17356;dsimp;ring
  have dd : parent loan17356 (45217918673+137438953472*j)=(1706919274525288906+5188146770730811392*j) := by unfold parent loan17356;dsimp;ring
  rw [←dd]
  apply OneFamilySparseSourcePrice.issued_by_contact (n:=(288367871021586759+876488338465357824*j)) (p:=11) (q:=1) mem17356 (by decide)
  · rw [dd];omega
  · rw [yy];omega
  · rw [yy];have le:=Nat.size_le_size (show (135019981676316799+410390516044136448*j)≤(288367871021586759+876488338465357824*j) by omega);omega
  · rw [yy];exact keeps _ _ 11 j (by decide +kernel)
  · rw [yy];simp only [iter];exact (row 135019981676316799 410390516044136448 11 432551806532380139 1314732507698036736 j (by decide +kernel) (by decide +kernel)).trans (row 288367871021586759 876488338465357824 1 432551806532380139 1314732507698036736 j (by decide +kernel) (by decide +kernel)).symm
  · exact source_minus1 table j live
theorem minus1_of_table (table : paperRequests.all checkRow=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P (2919724694093565946+8874444426961747968*j)) : Q P (2919724694093565946+8874444426961747968*j) := by
  have edge0 : P (2919724694093565946+8874444426961747968*j) ↔ P (1706919274525288906+5188146770730811392*j) := by
    exact move inv ((row 2919724694093565946 8874444426961747968 4 547448380142543615 1663958330055327744 j (by decide +kernel) (by decide +kernel)).trans (row 1706919274525288906 5188146770730811392 27 547448380142543615 1663958330055327744 j (by decide +kernel) (by decide +kernel)).symm)
  have edge1 : P (1706919274525288906+5188146770730811392*j) ↔ P (15362273470727600153+46693320936577302528*j) := by
    have loan:=OneFamilySparseSourcePrice.comparison (d:=(1706919274525288906+5188146770730811392*j)) (by omega) (by omega) (by omega) (issue_minus1_27 table j) below
    change P (1706919274525288906+5188146770730811392*j) ↔ P (9*(1706919274525288906+5188146770730811392*j)-1) at loan
    rw [show 9*(1706919274525288906+5188146770730811392*j)-1=(15362273470727600153+46693320936577302528*j) by omega] at loan
    exact loan
  have edge2 : P (15362273470727600153+46693320936577302528*j) ↔ P (26277522246842093513+79869999842655731712*j) := by
    exact move inv ((row 15362273470727600153 46693320936577302528 59 148145052932958680 450283905890997363 j (by decide +kernel) (by decide +kernel)).trans (row 26277522246842093513 79869999842655731712 36 148145052932958680 450283905890997363 j (by decide +kernel) (by decide +kernel)).symm)
  change P (2919724694093565946+8874444426961747968*j) ↔ P (9*(2919724694093565946+8874444426961747968*j)-1)
  rw [show 9*(2919724694093565946+8874444426961747968*j)-1=(26277522246842093513+79869999842655731712*j) by omega]
  exact edge0.trans (edge1.trans (edge2))
#print axioms minus17_of_table
#print axioms minus5_of_table
#print axioms minus1_of_table
end CollatzConjecture.OneFamilySparseJointNegative
