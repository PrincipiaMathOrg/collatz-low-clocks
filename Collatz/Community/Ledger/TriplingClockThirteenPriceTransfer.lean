import Collatz.Community.Ledger.TriplingClockTwelvePriceBank
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseThreeResidual

/- The nine ordinary/gated paths of TriplingClockThirteenDepthZeroPhaseThreePartial,
rechecked with explicit fees at an arbitrary induction rank. This extends
TriplingClockThirteenRankPort to allow the entire clock-twelve parent progression
to carry a threefold tariff while preserving the strict original-parent budget. -/
namespace CollatzConjecture.TriplingClockThirteenPriceTransfer
open TriplingAffineRoute
open private avoids avoids_sound walk walk_label from Collatz.Ledger.TriplingIntervalRoute
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

private def decode (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

def clearForm (x : Form) : Bool :=
  avoids x 16 0 && avoids x 4 1 &&
  avoids x 705841640443892003065823232 444678841622456290934438419

/-- A helper progression receives the larger fee precisely when it may meet
the additionally raised clock-twelve progression. -/
def fee (x : Form) : ℕ := if avoids x 73728 59923 then 1 else 3

section Transport
variable {P : ℕ → Prop} {W base : ℕ → ℕ}
  (hp : ∀ n, P n ↔ P (shortcutStep n))
  (hb : TriplingRaisedWeightCompatible base)
  (raised : ∀ n, base n ≤ W n)
  (clearprice : ∀ x k, clearForm x=true → W (value x k) ≤ fee x * base (value x k))
  (interval : ∀ {B n}, TriplingAgreementBelowWith W P B → 0<n → 38*n<W B → (P n ↔ P 1))

include clearprice in
private theorem gate_price (x : Form) (k : ℕ) (clear : clearForm x=true)
    (cheap : base (value x k) ≤ value x k) : W (value x k) ≤ fee x * value x k :=
  (clearprice x k clear).trans (Nat.mul_le_mul_left (fee x) cheap)

include hp hb raised interval
private theorem via (a s y t : ℕ) (w : String) (cs : List Form)
    (pass : walk (fun c => decide (c ∈ cs)) (a,s) (decode w)=some (y,t))
    (size : 0 < y ∧ 38*y < a ∧ 38*t ≤ s ∧ ∀ c ∈ cs, fee c * c.1 < a ∧ fee c * c.2 ≤ s)
    (k : ℕ) (below : TriplingAgreementBelowWith W P (a+s*k))
    (cheap : ∀ c ∈ cs, W (value c k) ≤ fee c * value c k) : P (a+s*k) ↔ P 1 := by
  have rank := (extendedTriplingWeight_ge (a+s*k)).trans ((hb.1 _).trans (raised _))
  have join : P (a+s*k) ↔ P (y+t*k) := by
    apply walk_label hp _ (decode w) (a,s) (y,t) pass
    intro c cp ca mem
    have hm : c ∈ cs := of_decide_eq_true mem
    have pair := size.2.2.2 c hm
    have lim : fee c * value c k < a+s*k := by
      simpa only [value,Nat.mul_add,Nat.mul_assoc] using
        Nat.add_lt_add_of_lt_of_le pair.1 (Nat.mul_le_mul_right k pair.2)
    exact below _ cp ca ((cheap c hm).trans_lt (lim.trans_le rank))
  apply join.trans (interval below (by have := size.1; omega) _)
  have p := Nat.mul_le_mul_right k size.2.2.1
  exact (show 38*(y+t*k)<a+s*k by nlinarith only [size.2.1,p]).trans_le rank

include hp hb raised clearprice interval
private theorem node649 (k : ℕ) (_safe : (649+2048*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (95795731+301989888*k)) : P (95795731+301989888*k) ↔ P 1 := by
  have p13 : W (25574374+80621568*k) ≤ fee (25574374,80621568) * (25574374+80621568*k) := by
    apply gate_price clearprice (25574374,80621568) k (by decide : clearForm (25574374,80621568)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (25574374,80621568)=true) k
  apply via hp hb raised interval 95795731 301989888 2022973 6377292 "OOHHOOHOHOHOHGOHHHHHOHHH" [(25574374,80621568)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact p13

private theorem node13961 (k : ℕ) (_safe : (13961+65536*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (2058730003+9663676416*k)) : P (2058730003+9663676416*k) ↔ P 1 := by
  have p13 : W (549614566+2579890176*k) ≤ fee (549614566,2579890176) * (549614566+2579890176*k) := by
    apply gate_price clearprice (549614566,2579890176) k (by decide : clearForm (549614566,2579890176)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (549614566,2579890176)=true) k
  apply via hp hb raised interval 2058730003 9663676416 43475371 204073344 "OOHHOOHOHOHOHGOHHHHHOHHH" [(549614566,2579890176)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact p13

private theorem node23988 (k : ℕ) (_safe : (23988+59049*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (3537271315+8707129344*k)) : P (3537271315+8707129344*k) ↔ P 1 := by
  have p7 : W (1863254026+4586471424*k) ≤ fee (1863254026,4586471424) * (1863254026+4586471424*k) := by
    apply gate_price clearprice (1863254026,4586471424) k (by decide : clearForm (1863254026,4586471424)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (1863254026,4586471424)=true) k
  apply via hp hb raised interval 3537271315 8707129344 73693153 181398528 "DDDIIDIRHOHHHOHOHOH" [(1863254026,4586471424)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact p7

private theorem node551513400904999437 (k : ℕ) (_safe : (551513400904999437+2337302235907620864*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (81323960043847597079059+344649238497994142121984*k)) : P (81323960043847597079059+344649238497994142121984*k) ↔ P 1 := by
  by_cases bad1290 : (78247408985107882573816+331610879581100036849664*k)%1099511627776=1099511627768
  · have h : k=1290+2048*(k/2048) := by omega
    omega
  have p13 : W (21710876540026207862782+92010239818739402932224*k) ≤ fee (21710876540026207862782,92010239818739402932224) * (21710876540026207862782+92010239818739402932224*k) := by
    apply gate_price clearprice (21710876540026207862782,92010239818739402932224) k (by decide : clearForm (21710876540026207862782,92010239818739402932224)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (21710876540026207862782,92010239818739402932224)=true) k

  have p21 : W (43421753080052415725563+184020479637478805864448*k) ≤ fee (43421753080052415725563,184020479637478805864448) * (43421753080052415725563+184020479637478805864448*k) := by
    apply gate_price clearprice (43421753080052415725563,184020479637478805864448) k (by decide : clearForm (43421753080052415725563,184020479637478805864448)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (43421753080052415725563,184020479637478805864448)=true) k

  have p47 : W (78247408985107882573816+331610879581100036849664*k) ≤ fee (78247408985107882573816,331610879581100036849664) * (78247408985107882573816+331610879581100036849664*k) := by
    apply gate_price clearprice (78247408985107882573816,331610879581100036849664) k (by decide : clearForm (78247408985107882573816,331610879581100036849664)=true)
    dsimp only [value]
    apply hb.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  apply via hp hb raised interval 81323960043847597079059 344649238497994142121984 1932034789755750187007 8187922952619753996288 "OOHHOOHOHOHOHGOHHIDIIGHOHOOOOHOOOHHHOOOOHODDIIIRHHHIIII" [(21710876540026207862782,92010239818739402932224),(43421753080052415725563,184020479637478805864448),(78247408985107882573816,331610879581100036849664)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact p13
  · exact p21
  · exact p47

omit hp clearprice in
private theorem node1671185673887900173 (k : ℕ) (_safe : (1671185673887900173+2337302235907620864*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (246426354728814208006675+344649238497994142121984*k)) : P (246426354728814208006675+344649238497994142121984*k) ↔ P 1 := by
  apply interval below (by omega)
  apply lt_of_lt_of_le _ ((hb.1 _).trans (raised _))
  have h : (246426354728814208006675+344649238497994142121984*k)%4782969=1 := by omega
  simp only [extendedTriplingWeight]
  split_ifs <;> omega
private theorem node2766459068941 (k : ℕ) (_safe : (2766459068941+4398046511104*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (407930988469860883+648518346341351424*k)) : P (407930988469860883+648518346341351424*k) ↔ P 1 := by
  by_cases bad125399 : (203965494234930442+324259173170675712*k)%4782969=4782952
  · have h : k=125399+531441*(k/531441) := by omega
    have eqB : (407930988469860883+648518346341351424*k)=81323960043847597079059+344649238497994142121984*(k/531441) := by omega
    rw [eqB] at below ⊢
    apply node551513400904999437 hp hb raised clearprice interval _ _ below
    omega
  by_cases bad379983 : (203965494234930442+324259173170675712*k)%4782969=1
  · have h : k=379983+531441*(k/531441) := by omega
    have eqB : (407930988469860883+648518346341351424*k)=246426354728814208006675+344649238497994142121984*(k/531441) := by omega
    rw [eqB] at below ⊢
    apply node1671185673887900173 hb raised interval _ _ below
    omega
  have p13 : W (108904427707957246+173133498956120064*k) ≤ fee (108904427707957246,173133498956120064) * (108904427707957246+173133498956120064*k) := by
    apply gate_price clearprice (108904427707957246,173133498956120064) k (by decide : clearForm (108904427707957246,173133498956120064)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (108904427707957246,173133498956120064)=true) k

  have p32 : W (203965494234930442+324259173170675712*k) ≤ fee (203965494234930442,324259173170675712) * (203965494234930442+324259173170675712*k) := by
    apply gate_price clearprice (203965494234930442,324259173170675712) k (by decide : clearForm (203965494234930442,324259173170675712)=true)
    dsimp only [value]
    apply hb.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  apply via hp hb raised interval 407930988469860883 648518346341351424 6050245983775403 9618527719784448 "OOHHOOHOHOHOHGOHHIDIIDIDIDDDIIDIRHOHHHOHOOHOHH" [(108904427707957246,173133498956120064),(203965494234930442,324259173170675712)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact p13
  · exact p32

private theorem node17679999501 (k : ℕ) (_safe : (17679999501+274877906944*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (2607022006516243+40532396646334464*k)) : P (2607022006516243+40532396646334464*k) ↔ P 1 := by
  by_cases bad10 : (2348969153789944+36520347436056576*k)%1099511627776=1099511627768
  · have h : k=10+16*(k/16) := by omega
    have eqB : (2607022006516243+40532396646334464*k)=407930988469860883+648518346341351424*(k/16) := by omega
    rw [eqB] at below ⊢
    apply node2766459068941 hp hb raised clearprice interval _ _ below
    omega
  have p13 : W (695990860382206+10820843684757504*k) ≤ fee (695990860382206,10820843684757504) * (695990860382206+10820843684757504*k) := by
    apply gate_price clearprice (695990860382206,10820843684757504) k (by decide : clearForm (695990860382206,10820843684757504)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (695990860382206,10820843684757504)=true) k

  have p21 : W (1391981720764411+21641687369515008*k) ≤ fee (1391981720764411,21641687369515008) * (1391981720764411+21641687369515008*k) := by
    apply gate_price clearprice (1391981720764411,21641687369515008) k (by decide : clearForm (1391981720764411,21641687369515008)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (1391981720764411,21641687369515008)=true) k

  have p36 : W (2348969153789944+36520347436056576*k) ≤ fee (2348969153789944,36520347436056576) * (2348969153789944+36520347436056576*k) := by
    apply gate_price clearprice (2348969153789944,36520347436056576) k (by decide : clearForm (2348969153789944,36520347436056576)=true)
    dsimp only [value]
    apply hb.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  apply via hp hb raised interval 2607022006516243 40532396646334464 57999238365183 901736973729792 "OOHHOOHOHOHOHGOHHIDIIGHOHOOOOHODDIIIRHHHIIII" [(695990860382206,10820843684757504),(1391981720764411,21641687369515008),(2348969153789944,36520347436056576)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact p13
  · exact p21
  · exact p36

private theorem node134233929865 (k : ℕ) (_safe : (134233929865+274877906944*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (19793598362270227+40532396646334464*k)) : P (19793598362270227+40532396646334464*k) ↔ P 1 := by
  have p13 : W (5284252883091430+10820843684757504*k) ≤ fee (5284252883091430,10820843684757504) * (5284252883091430+10820843684757504*k) := by
    apply gate_price clearprice (5284252883091430,10820843684757504) k (by decide : clearForm (5284252883091430,10820843684757504)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (5284252883091430,10820843684757504)=true) k
  apply via hp hb raised interval 19793598362270227 40532396646334464 417992659697662 855945643032576 "OOHHOOHOHOHOHGOHHHHHOHHH" [(5284252883091430,10820843684757504)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl
  · exact p13

private theorem node0 (k : ℕ) (_safe : (0+1*k)%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (96787+147456*k)) : P (96787+147456*k) ↔ P 1 := by
  by_cases bad649 : (17227+26244*k)%8192=2031
  · have h : k=649+2048*(k/2048) := by omega
    have eqB : (96787+147456*k)=95795731+301989888*(k/2048) := by omega
    rw [eqB] at below ⊢
    apply node649 hp hb raised clearprice interval _ _ below
    omega
  by_cases bad13961 : (17227+26244*k)%262144=194543
  · have h : k=13961+65536*(k/65536) := by omega
    have eqB : (96787+147456*k)=2058730003+9663676416*(k/65536) := by omega
    rw [eqB] at below ⊢
    apply node13961 hp hb raised clearprice interval _ _ below
    omega
  by_cases bad23988 : (3403+5184*k)%4782969=1
  · have h : k=23988+59049*(k/59049) := by omega
    have eqB : (96787+147456*k)=3537271315+8707129344*(k/59049) := by omega
    rw [eqB] at below ⊢
    apply node23988 hp hb raised clearprice interval _ _ below
    omega
  by_cases bad17679999501 : (17227+26244*k)%1099511627776=1099511627775
  · have h : k=17679999501+274877906944*(k/274877906944) := by omega
    have eqB : (96787+147456*k)=2607022006516243+40532396646334464*(k/274877906944) := by omega
    rw [eqB] at below ⊢
    apply node17679999501 hp hb raised clearprice interval _ _ below
    omega
  by_cases bad134233929865 : (17227+26244*k)%1099511627776=1099511627759
  · have h : k=134233929865+274877906944*(k/274877906944) := by omega
    have eqB : (96787+147456*k)=19793598362270227+40532396646334464*(k/274877906944) := by omega
    rw [eqB] at below ⊢
    apply node134233929865 hp hb raised clearprice interval _ _ below
    omega
  have p19 : W (81667+124416*k) ≤ fee (81667,124416) * (81667+124416*k) := by
    apply gate_price clearprice (81667,124416) k (by decide : clearForm (81667,124416)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (81667,124416)=true) k

  have p27 : W (17227+26244*k) ≤ fee (17227,26244) * (17227+26244*k) := by
    apply gate_price clearprice (17227,26244) k (by decide : clearForm (17227,26244)=true)
    dsimp only [value]
    apply hb.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega

  have p34 : W (40834+62208*k) ≤ fee (40834,62208) * (40834+62208*k) := by
    apply gate_price clearprice (40834,62208) k (by decide : clearForm (40834,62208)=true)
    dsimp only [value]
    exact light_sound hb (by decide : light (40834,62208)=true) k

  have p37 : W (3403+5184*k) ≤ fee (3403,5184) * (3403+5184*k) := by
    apply gate_price clearprice (3403,5184) k (by decide : clearForm (3403,5184)=true)
    dsimp only [value]
    apply hb.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  apply via hp hb raised interval 96787 147456 1436 2187 "OOHHOOHOHOHODDIDDIDROOHHHOHGIDDIDIRHOROOHOHH" [(81667,124416),(17227,26244),(40834,62208),(3403,5184)] (by decide +kernel) (by decide +kernel) k below
  intro c mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact p19
  · exact p27
  · exact p34
  · exact p37

theorem complement (k : ℕ)
    (covered : k%4786794979138807529472≠3015671397721735913997)
    (below : TriplingAgreementBelowWith W P (96787+147456*k)) :
    P (96787+147456*k) ↔ P (9*(96787+147456*k)-1) := by
  have lo := node0 hp hb raised clearprice interval k (by simpa using covered) below
  have rank := (extendedTriplingWeight_ge (96787+147456*k)).trans ((hb.1 _).trans (raised _))
  have hi := interval below (n:=319+486*k)
    (by omega) ((show 38*(319+486*k)<96787+147456*k by omega).trans_le rank)
  have joined : P (9*(96787+147456*k)-1) ↔ P (319+486*k) := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (v:=319+486*k)
      (u:=96787+147456*k) (by omega) (by decide : 2≤13)
      (by decide : 3=0+2 ∨ 3=0+3) (by norm_num; omega))
  exact lo.trans (hi.symm.trans joined.symm)

omit hb raised clearprice in
/-- Four times the parent rank pays both ordinary labels on the complete depth-zero,
phase-three, clock-thirteen progression. -/
theorem charged (k : ℕ) (fee : 4*(96787+147456*k) ≤ W (96787+147456*k))
    (below : TriplingAgreementBelowWith W P (96787+147456*k)) :
    P (96787+147456*k) ↔ P (9*(96787+147456*k)-1) := by
  have join : P (96787+147456*k) ↔ P (8613+13122*k) := by
    apply walk_label hp _ (decode "OOHHOOHOHOHOHHI") (96787,147456) (8613,13122)
      (by decide +kernel : walk (fun _ => false) (96787,147456) (decode "OOHHOOHOHOHOHHI")=some (8613,13122))
    intro c cp ca h
    contradiction
  have low := interval below (n:=8613+13122*k) (by omega)
    ((show 38*(8613+13122*k)<4*(96787+147456*k) by omega).trans_le fee)
  have high := interval below (n:=319+486*k) (by omega)
    ((show 38*(319+486*k)<4*(96787+147456*k) by omega).trans_le fee)
  have upper : P (9*(96787+147456*k)-1) ↔ P (319+486*k) := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (v:=319+486*k)
      (u:=96787+147456*k) (by omega) (by decide : 2≤13)
      (by decide : 3=0+2 ∨ 3=0+3) (by norm_num; omega))
  exact join.trans (low.trans (high.symm.trans upper.symm))

#print axioms complement
#print axioms charged
end Transport

private theorem clear_rank {base : ℕ → ℕ} (hb : TriplingRaisedWeightCompatible base)
    (x : Form) (k : ℕ) (safe : clearForm x=true) :
    TriplingClockTwelvePriceBank.rank base (value x k) ≤ fee x * base (value x k) := by
  simp only [clearForm,Bool.and_eq_true] at safe
  have off16 := avoids_sound safe.1.1 k
  have off4 := avoids_sound safe.1.2 k
  have offSparse := avoids_sound safe.2 k
  have offMask : ¬ TriplingAffinePriceBank.mask (value x k) := by
    simp only [TriplingAffinePriceBank.mask]
    omega
  have offQuarter : value x k%512≠384 := by omega
  have off192 : value x k%512≠192 := by omega
  have old : TriplingAffinePriceBank.rank base (value x k)=base (value x k) := by
    simp [TriplingAffinePriceBank.rank,TriplingAffinePriceBank.sparseMod,
      TriplingAffinePriceBank.sparseResidue,offMask,offSparse,offQuarter]
  have lower := (extendedTriplingWeight_ge (value x k)).trans (hb.1 _)
  change TriplingClockTwelvePriceBank.raiseRank
    (TriplingClockTwelvePriceBank.raiseRank (TriplingAffinePriceBank.rank base) 512 192 152)
    73728 59923 3 (value x k) ≤ fee x * base (value x k)
  simp only [TriplingClockTwelvePriceBank.raiseRank,off192,ite_false,old]
  by_cases free : avoids x 73728 59923=true
  · simp [fee,free,avoids_sound free k]
  · simp only [fee,ite_eq_right free]
    split
    · exact max_le (by omega) (Nat.mul_le_mul_left 3 lower)
    · omega

/-- The entire zero-depth third-phase clock-thirteen row persists when the
clock-twelve parents are raised. The sole intersecting helper is paid at
three times its value, still strictly below the original parent budget. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) (k : ℕ)
    (below : TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) P (96787+147456*k)) :
    P (96787+147456*k) ↔ P (9*(96787+147456*k)-1) := by
  have interval {b n : ℕ}
      (lo : TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) P b)
      (pos : 0 < n) (small : 38*n < TriplingClockTwelvePriceBank.rank base b) : P n ↔ P 1 :=
    TriplingClockTwelvePriceBank.initial_interval hp (TriplingClockTwelvePriceBank.prices hb) lo pos small
  by_cases done : k%4786794979138807529472≠3015671397721735913997
  · exact complement hp hb (fun n => (TriplingClockTwelvePriceBank.bounds hb n).1)
      (clear_rank hb) interval k done below
  · apply charged hp interval k _ below
    apply TriplingClockTwelvePriceBank.sparse_budget
    simp only [TriplingAffinePriceBank.sparseMod,TriplingAffinePriceBank.sparseResidue]
    omega

/-- All admitted physical parents in this profile, using the enlarged rank's
own strict induction hypothesis. -/
theorem physical {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {B v : ℕ} (adm : B%9=1) (oddv : Odd v) (shape : 3^3*B=1+2^13*v)
    (below : TriplingAgreementBelowWith (TriplingClockTwelvePriceBank.rank base) P B) :
    P B ↔ P (9*B-1) := by
  have odd := Nat.odd_iff.mp oddv
  have rep : B=96787+147456*(B/147456) := by norm_num at shape; omega
  rw [rep] at below ⊢
  exact agreement hp hb _ below

#print axioms agreement
#print axioms physical

end CollatzConjecture.TriplingClockThirteenPriceTransfer
