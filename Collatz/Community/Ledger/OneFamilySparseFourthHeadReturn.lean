import Collatz.Community.Ledger.OneFamilySparseEarlierReturn

namespace CollatzConjecture.OneFamilySparseFourthHeadReturn
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseEarlierReturn (b Header Funded)
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def valid (c : Header) : Bool :=
  let x:=2+27*c.start
  let y:=152+2187*c.start
  let l:=coeff (2+27*c.residue) (27*2^c.depth) c.depth
  let u:=coeff (152+2187*c.residue) (2187*2^c.depth) c.depth
  decide (c.start<c.residue ∧ c.stride≤2^c.depth ∧
    l=(if c.crossed then (y,2187*c.stride) else (x,27*c.stride)) ∧
    u=(if c.crossed then (x,27*c.stride) else (y,2187*c.stride)))

private theorem four (v : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    Q P (b v) ↔ (P (2+27*v)↔P (152+2187*v)) := by
  have l:=label_iterate inv 4 (10+144*v)
  have u:=label_iterate inv 4 (89+1296*v)
  rw [row 10 144 4 2 27 v (by decide) (by decide +kernel)] at l
  rw [row 89 1296 4 152 2187 v (by decide) (by decide +kernel)] at u
  change (P (10+144*v)↔P (9*(10+144*v)-1))↔_
  rw [show 9*(10+144*v)-1=89+1296*v by omega]
  exact iff_congr l u

theorem physical (c : Header) (hc : valid c=true) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) :
    Q P (b (c.residue+2^c.depth*j)) ↔ Q P (b (c.start+c.stride*j)) := by
  simp only [valid,decide_eq_true_eq] at hc
  rw [four _ inv,four _ inv]
  simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
  have lo:=label_iterate inv c.depth ((2+27*c.residue)+(27*2^c.depth)*j)
  have hi:=label_iterate inv c.depth ((152+2187*c.residue)+(2187*2^c.depth)*j)
  have dl : 2^c.depth ∣ 27*2^c.depth := dvd_mul_left _ _
  have dh : 2^c.depth ∣ 2187*2^c.depth := dvd_mul_left _ _
  cases cross : c.crossed
  · simp only [cross,Bool.false_eq_true,if_false] at hc
    rw [row _ _ _ _ _ j dl hc.2.2.1] at lo
    rw [row _ _ _ _ _ j dh hc.2.2.2] at hi
    exact iff_congr lo hi
  · simp only [cross,if_true] at hc
    rw [row _ _ _ _ _ j dl hc.2.2.1] at lo
    rw [row _ _ _ _ _ j dh hc.2.2.2] at hi
    exact (iff_congr lo hi).trans Iff.comm

private theorem smaller (c : Header) (hc : valid c=true) (j : ℕ) :
    b (c.start+c.stride*j)<b (c.residue+2^c.depth*j) := by
  simp only [valid,decide_eq_true_eq] at hc
  have le := Nat.mul_le_mul_right j hc.2.1
  unfold b;omega

theorem transfer (c : Header) (hc : valid c=true) (j : ℕ)
    (paid : Funded (b (c.start+c.stride*j))) : Funded (b (c.residue+2^c.depth*j)) := by
  intro B earlier P inv below
  exact (physical c hc j inv).mpr (paid B ((smaller c hc j).le.trans earlier) P inv below)

theorem retained (c : Header) (hc : valid c=true) (j : ℕ)
    (small : TriplingMersenneSupport.S (b (c.start+c.stride*j)))
    {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (b (c.residue+2^c.depth*j))) :
    Q P (b (c.residue+2^c.depth*j)) := by
  have dec := smaller c hc j
  have child : V (b (c.start+c.stride*j))=b (c.start+c.stride*j) := rank_at_sparse small
  have bound : b (c.residue+2^c.depth*j)≤V (b (c.residue+2^c.depth*j)) := by unfold V rank;split <;> omega
  apply (physical c hc j inv).mpr
  apply below _ (by dsimp [b];omega) (by dsimp [b];omega)
  omega

theorem first (j : ℕ) (paid : Funded (b (821+2187*j))) : Funded (b (6151+16384*j)) :=
  transfer ⟨14,6151,821,2187,false⟩ (by decide +kernel) j paid

theorem original00 (j : ℕ) : Funded (b (2128285202610949+4503599627370496*j)) := by
  have raw : b (2128285202610949+4503599627370496*j)=306473069175976666+648518346341351424*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 306473069175976666 648518346341351424 56 133468925528 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 70304619207 148769467776 7 133468925528 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 2758257622583789993 5836665117072162816 52 6406508425337 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 1185052346815 2507653251072 15 6406508425337 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(70304619207+148769467776*j)) (z:=(1185052346815+2507653251072*j)) (by omega) (by omega) (by omega) (by omega) 56 7 52 15 meet0
  rw [show 9*(306473069175976666+648518346341351424*j)-1=2758257622583789993+5836665117072162816*j by omega]
  exact meet1
theorem original01 (j : ℕ) : Funded (b (407613566504369+9007199254740992*j)) := by
  have raw : b (407613566504369+9007199254740992*j)=58696353576629146+1297036692682702848*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 58696353576629146 1297036692682702848 57 12781121789 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 8520747859 188286357654 1 12781121789 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 528267182189662313 11673330234144325632 53 613493845865 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 272663931495 6025163444928 2 613493845865 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(8520747859+188286357654*j)) (z:=(272663931495+6025163444928*j)) (by omega) (by omega) (by omega) (by omega) 57 1 53 2 meet0
  rw [show 9*(58696353576629146+1297036692682702848*j)-1=528267182189662313+11673330234144325632*j by omega]
  exact meet1
theorem original02 (j : ℕ) : Funded (b (8501490189194804+9007199254740992*j)) := by
  have raw : b (8501490189194804+9007199254740992*j)=1224214587244051786+1297036692682702848*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 1224214587244051786 1297036692682702848 53 12795481653065 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 5686880734695 6025163444928 2 12795481653065 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 11017931285196466073 11673330234144325632 57 266572534439 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 140416808263 148769467776 7 266572534439 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(5686880734695+6025163444928*j)) (z:=(140416808263+148769467776*j)) (by omega) (by omega) (by omega) (by omega) 53 2 57 7 meet0
  rw [show 9*(1224214587244051786+1297036692682702848*j)-1=11017931285196466073+11673330234144325632*j by omega]
  exact meet1
theorem original03 (j : ℕ) : Funded (b (4747050830413567+9007199254740992*j)) := by
  have raw : b (4747050830413567+9007199254740992*j)=683575319579553658+1297036692682702848*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 683575319579553658 1297036692682702848 57 148848418667 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 99232279111 188286357654 1 148848418667 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 6152177876215982921 11673330234144325632 53 7144724096009 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 3175432931559 6025163444928 2 7144724096009 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(99232279111+188286357654*j)) (z:=(3175432931559+6025163444928*j)) (by omega) (by omega) (by omega) (by omega) 57 1 53 2 meet0
  rw [show 9*(683575319579553658+1297036692682702848*j)-1=6152177876215982921+11673330234144325632*j by omega]
  exact meet1
theorem original04 (j : ℕ) : Funded (b (33628214365238516+36028797018963968*j)) := by
  have raw : b (33628214365238516+36028797018963968*j)=4842462868594346314+5188146770730811392*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 4842462868594346314 5188146770730811392 59 790834147823 847288609443 j (by decide +kernel) (by decide +kernel)).trans (row 527222765215 564859072962 1 790834147823 847288609443 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 43582165817349116825 46693320936577302528 55 37960039095497 40669853253264 j (by decide +kernel) (by decide +kernel)).trans (row 16871128486887 18075490334784 2 37960039095497 40669853253264 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(527222765215+564859072962*j)) (z:=(16871128486887+18075490334784*j)) (by omega) (by omega) (by omega) (by omega) 59 1 55 2 meet0
  rw [show 9*(4842462868594346314+5188146770730811392*j)-1=43582165817349116825+46693320936577302528*j by omega]
  exact meet1
theorem original05 (j : ℕ) : Funded (b (8828263529829915+36028797018963968*j)) := by
  have raw : b (8828263529829915+36028797018963968*j)=1271269948295507770+5188146770730811392*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 1271269948295507770 5188146770730811392 59 207614123948 847288609443 j (by decide +kernel) (by decide +kernel)).trans (row 138409415965 564859072962 1 207614123948 847288609443 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 11441429534659569929 46693320936577302528 55 9965477949497 40669853253264 j (by decide +kernel) (by decide +kernel)).trans (row 4429101310887 18075490334784 2 9965477949497 40669853253264 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(138409415965+564859072962*j)) (z:=(4429101310887+18075490334784*j)) (by omega) (by omega) (by omega) (by omega) 59 1 55 2 meet0
  rw [show 9*(1271269948295507770+5188146770730811392*j)-1=11441429534659569929+46693320936577302528*j by omega]
  exact meet1
theorem original06 (j : ℕ) : Funded (b (6705573470178820+9007199254740992*j)) := by
  have raw : b (6705573470178820+9007199254740992*j)=965602579705750090+1297036692682702848*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 965602579705750090 1297036692682702848 57 210259810343 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 103714895391 139314069504 18 210259810343 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 8690423217351750809 11673330234144325632 53 10092470896457 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 4485542620647 6025163444928 2 10092470896457 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(103714895391+139314069504*j)) (z:=(4485542620647+6025163444928*j)) (by omega) (by omega) (by omega) (by omega) 57 18 53 2 meet0
  rw [show 9*(965602579705750090+1297036692682702848*j)-1=8690423217351750809+11673330234144325632*j by omega]
  exact meet1
theorem original07 (j : ℕ) : Funded (b (10820279077753367+36028797018963968*j)) := by
  have raw : b (10820279077753367+36028797018963968*j)=1558120187196484858+5188146770730811392*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 1558120187196484858 5188146770730811392 55 12214095353225 40669853253264 j (by decide +kernel) (by decide +kernel)).trans (row 5428486823655 18075490334784 2 12214095353225 40669853253264 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 14023081684768363721 46693320936577302528 59 254460319859 847288609443 j (by decide +kernel) (by decide +kernel)).trans (row 169640213239 564859072962 1 254460319859 847288609443 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(5428486823655+18075490334784*j)) (z:=(169640213239+564859072962*j)) (by omega) (by omega) (by omega) (by omega) 55 2 59 1 meet0
  rw [show 9*(1558120187196484858+5188146770730811392*j)-1=14023081684768363721+46693320936577302528*j by omega]
  exact meet1
theorem original08 (j : ℕ) : Funded (b (33841716214277716+36028797018963968*j)) := by
  have raw : b (33841716214277716+36028797018963968*j)=4873207134855991114+5188146770730811392*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 4873207134855991114 5188146770730811392 55 114603129675593 122009559759792 j (by decide +kernel) (by decide +kernel)).trans (row 23848723220607 25389989167104 12 114603129675593 122009559759792 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 43858864213703920025 46693320936577302528 59 2387565201575 2541865828329 j (by decide +kernel) (by decide +kernel)).trans (row 1591710134383 1694577218886 1 2387565201575 2541865828329 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(23848723220607+25389989167104*j)) (z:=(1591710134383+1694577218886*j)) (by omega) (by omega) (by omega) (by omega) 55 12 59 1 meet0
  rw [show 9*(4873207134855991114+5188146770730811392*j)-1=43858864213703920025+46693320936577302528*j by omega]
  exact meet1
theorem original09 (j : ℕ) : Funded (b (4183002360175351+4503599627370496*j)) := by
  have raw : b (4183002360175351+4503599627370496*j)=602352339865250554+648518346341351424*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 602352339865250554 648518346341351424 52 4197188082185 4518872583696 j (by decide +kernel) (by decide +kernel)).trans (row 1865416925415 2008387814976 2 4197188082185 4518872583696 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 5421171058787254985 5836665117072162816 56 87441418379 94143178827 j (by decide +kernel) (by decide +kernel)).trans (row 58294278919 62762119218 1 87441418379 94143178827 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(1865416925415+2008387814976*j)) (z:=(58294278919+62762119218*j)) (by omega) (by omega) (by omega) (by omega) 52 2 56 1 meet0
  rw [show 9*(602352339865250554+648518346341351424*j)-1=5421171058787254985+5836665117072162816*j by omega]
  exact meet1
theorem original10 (j : ℕ) : Funded (b (2842079621569080+9007199254740992*j)) := by
  have raw : b (2842079621569080+9007199254740992*j)=409259465505947530+1297036692682702848*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 409259465505947530 1297036692682702848 57 89116184450 282429536481 j (by decide +kernel) (by decide +kernel)).trans (row 59410789633 188286357654 1 89116184450 282429536481 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 3683335189553527769 11673330234144325632 53 4277576853593 13556617751088 j (by decide +kernel) (by decide +kernel)).trans (row 1901145268263 6025163444928 2 4277576853593 13556617751088 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(59410789633+188286357654*j)) (z:=(1901145268263+6025163444928*j)) (by omega) (by omega) (by omega) (by omega) 57 1 53 2 meet0
  rw [show 9*(409259465505947530+1297036692682702848*j)-1=3683335189553527769+11673330234144325632*j by omega]
  exact meet1
theorem original11 (j : ℕ) : Funded (b (18789858251017483+36028797018963968*j)) := by
  have raw : b (18789858251017483+36028797018963968*j)=2705739588146517562+5188146770730811392*j := by unfold b;ring
  rw [raw]
  have meet0 := (row 2705739588146517562 5188146770730811392 59 441880778333 847288609443 j (by decide +kernel) (by decide +kernel)).trans (row 294587185555 564859072962 1 441880778333 847288609443 j (by decide +kernel) (by decide +kernel)).symm
  have meet1 := (row 24351656293318658057 46693320936577302528 55 21210277359977 40669853253264 j (by decide +kernel) (by decide +kernel)).trans (row 9426789937767 18075490334784 2 21210277359977 40669853253264 j (by decide +kernel) (by decide +kernel)).symm
  apply OneFamilySparseEarlierReturn.interval_pair (a:=(294587185555+564859072962*j)) (z:=(9426789937767+18075490334784*j)) (by omega) (by omega) (by omega) (by omega) 59 1 55 2 meet0
  rw [show 9*(2705739588146517562+5188146770730811392*j)-1=24351656293318658057+46693320936577302528*j by omega]
  exact meet1
#print axioms physical
#print axioms first
#print axioms retained
#print axioms original00
#print axioms original01
#print axioms original02
#print axioms original03
#print axioms original04
#print axioms original05
#print axioms original06
#print axioms original07
#print axioms original08
#print axioms original09
#print axioms original10
#print axioms original11
end CollatzConjecture.OneFamilySparseFourthHeadReturn
