import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparseMaximumIssuers
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseDeadCylinder
open private row replay move label from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

def R18717 : RequestRay := ⟨113994523,107495424,22412235390346,21134460321792⟩
def C18717 : RequestRay := ⟨113994523,107495424,32830422922,30958682112⟩
def test18717 (r : RequestRay) : Bool := decide (r=R18717) || rawCheck 22412235390346 21134460321792 r
private def block18717 := numericGroup18[4]'(by decide)
private theorem sibling18717 : C18717∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block18717, List.mem_flatten.mpr ⟨numericGroup18, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 18) (show verifiedPackedGroups[18]? = some numericGroup18 from rfl)
  · exact List.getElem_mem (n := 4) (by decide : 4 < numericGroup18.length)
  · exact List.mem_of_getElem? (i := 26) (by decide +kernel :
       (certifiedReader block18717.count block18717.start block18717.bits)[26]? = some (C18717))

def R18808 : RequestRay := ⟨1661904667,1289945088,326743752981898,253613523861504⟩
def C18808 : RequestRay := ⟨1661904667,1289945088,478628544394,371504185344⟩
def test18808 (r : RequestRay) : Bool := decide (r=R18808) || rawCheck 326743752981898 253613523861504 r
private def block18808 := numericGroup18[5]'(by decide)
private theorem sibling18808 : C18808∈paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨block18808, List.mem_flatten.mpr ⟨numericGroup18, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i := 18) (show verifiedPackedGroups[18]? = some numericGroup18 from rfl)
  · exact List.getElem_mem (n := 5) (by decide : 5 < numericGroup18.length)
  · exact List.mem_of_getElem? (i := 53) (by decide +kernel :
       (certifiedReader block18808.count block18808.start block18808.bits)[53]? = some (C18808))

def test (r : RequestRay) := test18717 r && test18808 r
private theorem price {P : ℕ → Prop} {a b : ℕ} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P b) (pos : 0<a) (fee : 196609*a≤b) : P a ↔ P 1 := by
  apply interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
  exact le_trans fee (by unfold rank; split <;> omega)

theorem issuer18717 (table : paperRequests.all test=true) (t : ℕ)
    (liveOwner : S (22412235390346+21134460321792*t)) : drops (113994523+107495424*t) (Nat.size (113994523+107495424*t)) (113994523+107495424*t)=false := by
  obtain ⟨r,mem,z,_,filed,_,guard⟩ := sparse_iff.mp liveOwner
  have both := List.all_eq_true.mp table r mem
  have ok : test18717 r = true := (Bool.and_eq_true_iff.mp both).1
  simp only [test18717,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have eq : z=t := by dsimp [parent,R18717] at filed; omega
    subst z
    exact guard
  · exact False.elim (Bool.noConfusion ((OneFamilySparseDeadCylinder.sound dead filed).symm.trans guard))

theorem comparison18717 (table : paperRequests.all test=true) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*t)) :
    Q P (22412235390346+21134460321792*t) ↔ (P (113994523+107495424*t) ↔ P 1) := by
  have loan : Q P (32830422922+30958682112*t) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by omega) _ below
    intro live
    change S (parent C18717 t)
    apply sparse_of_request sibling18717 (by decide) (by dsimp [parent,C18717]; omega)
    exact issuer18717 table t live
  have lower : P (22412235390346+21134460321792*t) ↔ P 1 :=
    (move inv ((row 22412235390346 21134460321792 24 324617219 306110016 t (by decide) (by decide +kernel)).trans (row 96182879 90699264 3 324617219 306110016 t (by decide) (by decide +kernel)).symm)).trans (price inv below (by omega) (by omega))
  have CL : P (32830422922+30958682112*t) ↔ P (113994523+107495424*t) := move inv ((row 32830422922 30958682112 10 288548639 272097792 t (by decide) (by decide +kernel)).trans (row 113994523 107495424 5 288548639 272097792 t (by decide) (by decide +kernel)).symm)
  have CU : P (201710118513113+190210142896128*t) ↔ P (295473806297+278628139008*t) := move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 t (by decide) (by decide +kernel)).trans (row 295473806297 278628139008 15 2191166228 2066242608 t (by decide) (by decide +kernel)).symm)
  change P (32830422922+30958682112*t) ↔ P (9*(32830422922+30958682112*t)-1) at loan
  rw [show 9*(32830422922+30958682112*t)-1=295473806297+278628139008*t by omega] at loan
  change (P (22412235390346+21134460321792*t) ↔ P (9*(22412235390346+21134460321792*t)-1)) ↔ _
  rw [show 9*(22412235390346+21134460321792*t)-1=201710118513113+190210142896128*t by omega]
  have upper := (CU.trans loan.symm).trans CL
  exact ⟨fun h => (upper.symm.trans h.symm).trans lower, fun h => lower.trans (h.symm.trans upper.symm)⟩
#print axioms comparison18717
theorem original18717_960_of_table (table : paperRequests.all test=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*(960+6561*j))) : Q P (22412235390346+21134460321792*(960+6561*j)) := by
  apply (comparison18717 table (960+6561*j) inv below).mpr
  rw [show 113994523+107495424*(960+6561*j)=103309601563+705277476864*j by omega]
  exact (move inv ((row 103309601563 705277476864 0 103309601563 705277476864 j (by decide) (by decide +kernel)).trans (row 80528665599 549755813888 25 103309601563 705277476864 j (by decide) (by decide +kernel)).symm)).trans (price inv below (by omega) (by omega))
#print axioms original18717_960_of_table
theorem issuer18808 (table : paperRequests.all test=true) (t : ℕ)
    (liveOwner : S (326743752981898+253613523861504*t)) : drops (1661904667+1289945088*t) (Nat.size (1661904667+1289945088*t)) (1661904667+1289945088*t)=false := by
  obtain ⟨r,mem,z,_,filed,_,guard⟩ := sparse_iff.mp liveOwner
  have both := List.all_eq_true.mp table r mem
  have ok : test18808 r = true := (Bool.and_eq_true_iff.mp both).2
  simp only [test18808,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · have eq : z=t := by dsimp [parent,R18808] at filed; omega
    subst z
    exact guard
  · exact False.elim (Bool.noConfusion ((OneFamilySparseDeadCylinder.sound dead filed).symm.trans guard))

theorem comparison18808 (table : paperRequests.all test=true) (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*t)) :
    Q P (326743752981898+253613523861504*t) ↔ (P (1661904667+1289945088*t) ↔ P 1) := by
  have loan : Q P (478628544394+371504185344*t) := by
    apply OneFamilySparseSourcePrice.comparison (by omega) (by omega) (by omega) _ below
    intro live
    change S (parent C18808 t)
    apply sparse_of_request sibling18808 (by decide) (by dsimp [parent,C18808]; omega)
    exact issuer18808 table t live
  have lower : P (326743752981898+253613523861504*t) ↔ P 1 :=
    (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 t (by decide) (by decide +kernel)).trans (row 1402232063 1088391168 3 4732533215 3673320192 t (by decide) (by decide +kernel)).symm)).trans (price inv below (by omega) (by omega))
  have CL : P (478628544394+371504185344*t) ↔ P (1661904667+1289945088*t) := move inv ((row 478628544394 371504185344 10 4206696191 3265173504 t (by decide) (by decide +kernel)).trans (row 1661904667 1289945088 5 4206696191 3265173504 t (by decide) (by decide +kernel)).symm)
  have CU : P (2940693776837081+2282521714753536*t) ↔ P (4307656899545+3343537668096*t) := move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 t (by decide) (by decide +kernel)).trans (row 4307656899545 3343537668096 15 31944599201 24794911296 t (by decide) (by decide +kernel)).symm)
  change P (478628544394+371504185344*t) ↔ P (9*(478628544394+371504185344*t)-1) at loan
  rw [show 9*(478628544394+371504185344*t)-1=4307656899545+3343537668096*t by omega] at loan
  change (P (326743752981898+253613523861504*t) ↔ P (9*(326743752981898+253613523861504*t)-1)) ↔ _
  rw [show 9*(326743752981898+253613523861504*t)-1=2940693776837081+2282521714753536*t by omega]
  have upper := (CU.trans loan.symm).trans CL
  exact ⟨fun h => (upper.symm.trans h.symm).trans lower, fun h => lower.trans (h.symm.trans upper.symm)⟩
#print axioms comparison18808
theorem original18808_331_of_table (table : paperRequests.all test=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(331+2187*j))) : Q P (326743752981898+253613523861504*(331+2187*j)) := by
  apply (comparison18808 table (331+2187*j) inv below).mpr
  rw [show 1661904667+1289945088*(331+2187*j)=428633728795+2821109907456*j by omega]
  exact (move inv ((row 428633728795 2821109907456 0 428633728795 2821109907456 j (by decide) (by decide +kernel)).trans (row 334115142143 2199023255552 25 428633728795 2821109907456 j (by decide) (by decide +kernel)).symm)).trans (price inv below (by omega) (by omega))
#print axioms original18808_331_of_table
theorem original18808_1746_of_table (table : paperRequests.all test=true) (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(1746+2187*j))) : Q P (326743752981898+253613523861504*(1746+2187*j)) := by
  apply (comparison18808 table (1746+2187*j) inv below).mpr
  rw [show 1661904667+1289945088*(1746+2187*j)=2253906028315+2821109907456*j by omega]
  exact (move inv ((row 2253906028315 2821109907456 0 2253906028315 2821109907456 j (by decide) (by decide +kernel)).trans (row 1756894248959 2199023255552 25 2253906028315 2821109907456 j (by decide) (by decide +kernel)).symm)).trans (price inv below (by omega) (by omega))
#print axioms original18808_1746_of_table
theorem original18717_698 (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P (22412235390346+21134460321792*(698+729*j))) :
    Q P (22412235390346+21134460321792*(698+729*j)) := by
  change P (22412235390346+21134460321792*(698+729*j)) ↔ P (9*(22412235390346+21134460321792*(698+729*j))-1)
  rw [show 22412235390346+21134460321792*(698+729*j)=14774265540001162+15407021574586368*j by omega]
  rw [show 9*(14774265540001162+15407021574586368*j)-1=132968389860010457+138663194171277312*j by omega]
  have left : P (14774265540001162+15407021574586368*j) ↔ P 1 :=
    (move inv ((row 14774265540001162 15407021574586368 24 213989408387 223154201664 j (by decide) (by decide +kernel)).trans (row 63404269151 66119763456 3 213989408387 223154201664 j (by decide) (by decide +kernel)).symm)).trans
       (price inv below (by omega) (by omega))
  have right : P (132968389860010457+138663194171277312*j) ↔ P 1 :=
    (move inv ((row 132968389860010457 138663194171277312 26 1444428506612 1506290861232 j (by decide) (by decide +kernel)).trans (row 65897213951 68719476736 32 1444428506612 1506290861232 j (by decide) (by decide +kernel)).symm)).trans
       (price inv below (by omega) (by omega))
  exact left.trans right.symm
#print axioms original18717_698
theorem original18808_202 (j : ℕ) {P : ℕ→Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(202+2187*j))) :
    Q P (326743752981898+253613523861504*(202+2187*j)) := by
  change P (326743752981898+253613523861504*(202+2187*j)) ↔ P (9*(326743752981898+253613523861504*(202+2187*j))-1)
  rw [show 326743752981898+253613523861504*(202+2187*j)=51556675573005706+554652776685109248*j by omega]
  rw [show 9*(51556675573005706+554652776685109248*j)-1=464010080157051353+4991874990165983232*j by omega]
  have left : P (51556675573005706+554652776685109248*j) ↔ P 1 :=
    (move inv ((row 51556675573005706 554652776685109248 24 746743211999 8033551259904 j (by decide) (by decide +kernel)).trans (row 221257247999 2380311484416 3 746743211999 8033551259904 j (by decide) (by decide +kernel)).symm)).trans
       (price inv below (by omega) (by omega))
  have right : P (464010080157051353+4991874990165983232*j) ↔ P 1 :=
    (move inv ((row 464010080157051353 4991874990165983232 26 5040516680993 54226471004352 j (by decide) (by decide +kernel)).trans (row 204405951487 2199023255552 35 5040516680993 54226471004352 j (by decide) (by decide +kernel)).symm)).trans
       (price inv below (by omega) (by omega))
  exact left.trans right.symm
#print axioms original18808_202
end CollatzConjecture.OneFamilySparseMaximumIssuers
