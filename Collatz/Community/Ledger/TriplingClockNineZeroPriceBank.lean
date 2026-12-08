import Collatz.Community.Ledger.TriplingClockNineWeakPriceBank
namespace CollatzConjecture.TriplingClockNineZeroPriceBank
open TriplingAffineRoute TriplingDescentWords TriplingAffinePriceBank
open private avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute
open private replacement from Collatz.Community.Ledger.TriplingClockElevenPriceBank
open private part0 from Collatz.Community.Ledger.TriplingInitialInterval38
open private decode lowerRow from Collatz.Community.Ledger.TriplingDyadicRankHighClocks

private def contains (r x : Form) : Bool := decide (x.1%r.2=r.1%r.2 ∧ x.2%r.2=0)
private theorem contains_point {r x : Form} (h : contains r x=true) (k : ℕ) :
    contains r (value x k,0)=true := by
  have hh := of_decide_eq_true h
  change x.1%r.2=r.1%r.2 ∧ x.2%r.2=0 at hh
  apply decide_eq_true
  simp only [value, Nat.zero_mod, and_true]
  rw [Nat.add_mod,Nat.mul_mod,hh.2,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,hh.1]

private def low : Form := (4349971,17915904)
private def middle : List Form := [(27163, 52488), (17227, 26244), (46531, 157464), (366931, 11337408), (86995, 1259712), (886339, 944784), (4705939, 7558272), (2654947, 4251528), (172891, 472392), (786835, 7558272), (804691, 944784), (5825683, 7558272), (27683731, 34012224), (5489299, 8503056), (2182555, 4251528), (10071955, 12754584), (17771491, 38263752), (6174307, 38263752)]

def band (x : Form) : ℕ :=
  if contains low x then 2 else if middle.any (fun r => contains r x) then 5 else 6

private theorem band_sound (x : Form) (k : ℕ) : band (value x k,0) ≤ band x := by
  unfold band
  by_cases lowHit : contains low x=true
  · simp only [lowHit,contains_point lowHit k,ite_true,le_refl]
  simp only [ite_eq_right lowHit]
  by_cases midHit : middle.any (fun r => contains r x)=true
  · obtain ⟨r,mem,h⟩ := List.any_eq_true.mp midHit
    have atPoint : middle.any (fun r => contains r (value x k,0))=true :=
      List.any_eq_true.mpr ⟨r,mem,contains_point h k⟩
    simp only [midHit,atPoint,ite_true]
    split <;> decide
  · simp only [ite_eq_right midHit]
    split <;> first | decide | split <;> decide

def rank (base : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%9216=19 then max (TriplingClockNineWeakPriceBank.rank base n) (band (n,0)*n)
  else TriplingClockNineWeakPriceBank.rank base n

def rule : Rule := ⟨TriplingClockNineWeakPriceBank.rule.permit, fun x =>
  if avoids x 9216 19 then TriplingClockNineWeakPriceBank.rule.fee x
  else max (TriplingClockNineWeakPriceBank.rule.fee x) (band x)⟩

theorem rank_eq_of_off (base : ℕ→ℕ) {n : ℕ} (off : n%9216≠19) :
    rank base n=TriplingClockNineWeakPriceBank.rank base n := ite_eq_right off

theorem extends_rank (base : ℕ→ℕ) (n : ℕ) : TriplingClockNineWeakPriceBank.rank base n≤rank base n := by
  unfold rank
  split
  · exact le_max_left ..
  · exact le_rfl

theorem marked_budget (base : ℕ→ℕ) {n : ℕ} (h : n%9216=19) : band (n,0)*n≤rank base n := by
  rw [rank,ite_eq_left h]
  exact le_max_right ..

theorem bounds {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (n : ℕ) :
    base n≤rank base n ∧ rank base n≤2^20*n := by
  refine ⟨(TriplingClockNineWeakPriceBank.bounds hb n).1.trans (extends_rank base n),?_⟩
  have upper := (TriplingClockNineWeakPriceBank.bounds hb n).2
  unfold rank
  split
  · apply max_le upper (Nat.mul_le_mul_right n _)
    unfold band
    split <;> first | decide | split <;> decide
  · exact upper

theorem prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) : Prices rule (rank base) := by
  intro x k ok
  have old := TriplingClockNineWeakPriceBank.prices hb x k ok
  change rank base (value x k)≤(if avoids x 9216 19=true then _ else _)*_
  by_cases off : avoids x 9216 19=true
  · rw [ite_eq_left off,rank_eq_of_off base (avoids_sound off k)]
    exact old
  rw [ite_eq_right off]
  have h := old.trans (Nat.mul_le_mul_right (value x k) (le_max_left (TriplingClockNineWeakPriceBank.rule.fee x) (band x)))
  unfold rank
  split
  · exact max_le h (Nat.mul_le_mul_right _ ((band_sound x k).trans (le_max_right ..)))
  · exact h

theorem band_le (x : Form) : band x≤6 := by unfold band; split <;> first | decide | split <;> decide

theorem worst_le (base : ℕ→ℕ) (n : ℕ) : rank base n ≤
    TriplingClockTwelvePriceBank.raiseRank (TriplingClockNineWeakPriceBank.rank base) 9216 19 6 n := by
  unfold rank TriplingClockTwelvePriceBank.raiseRank
  split
  · exact max_le_max le_rfl (Nat.mul_le_mul_right n (band_le _))
  · exact le_rfl

theorem worst_prices {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) :
    Prices (TriplingClockTwelvePriceBank.raiseRule TriplingClockNineWeakPriceBank.rule 9216 19 6) (rank base) := by
  intro x k allowed
  exact (worst_le base _).trans (TriplingClockTwelvePriceBank.prices_raise
    (TriplingClockNineWeakPriceBank.prices hb) 9216 19 6 x k allowed)

theorem cap (base : ℕ→ℕ)
    (prior : ∀ n,TriplingClockNineWeakPriceBank.rank base n≤ max (base n) (152*n)) (n : ℕ) :
    rank base n≤ max (base n) (152*n) := by
  unfold rank
  split
  · exact max_le (prior n) ((Nat.mul_le_mul_right n ((band_le _).trans (by decide : 6≤152))).trans (le_max_right ..))
  · exact prior n

theorem form_cap (base : ℕ→ℕ) (x : Form) (k cap : ℕ)
    (prior : TriplingClockNineWeakPriceBank.rank base (value x k)≤cap)
    (room : band x * value x k ≤ cap) : rank base (value x k)≤cap := by
  unfold rank
  split
  · exact max_le prior ((Nat.mul_le_mul_right _ (band_sound x k)).trans room)
  · exact prior

theorem clock_eleven_budget (base : ℕ → ℕ) {n : ℕ} (h : n%36864=4627) : 5*n ≤ rank base n :=
  (TriplingClockNineWeakPriceBank.clock_eleven_budget base h).trans (extends_rank base n)
theorem clock_twelve_budget (base : ℕ → ℕ) {n : ℕ} (h : n%73728=59923) : 3*n ≤ rank base n :=
  (TriplingClockNineWeakPriceBank.clock_twelve_budget base h).trans (extends_rank base n)
theorem residue192_budget (base : ℕ → ℕ) {n : ℕ} (h : n%512=192) : 152*n ≤ rank base n :=
  (TriplingClockNineWeakPriceBank.residue192_budget base h).trans (extends_rank base n)
theorem sparse_budget (base : ℕ → ℕ) {n : ℕ} (h : n%sparseMod=sparseResidue) : 4*n ≤ rank base n :=
  (TriplingClockNineWeakPriceBank.sparse_budget base h).trans (extends_rank base n)

private def check (a s F : ℕ) (w : List ℕ) : Bool :=
  accepts (checkDescent rule) F (replacement a s w) a s
private abbrev ok' (t : Tree) (a s : ℕ) := accepts check 38 t a s = true
private theorem b2 {x y : Tree} {a s : ℕ} (l : ok' x a (2*s)) (r : ok' y (a+s) (2*s)) :
    ok' (.two x y) a s := Bool.and_eq_true_iff.mpr ⟨l,r⟩
private theorem b3 {x y z : Tree} {a s : ℕ} (l : ok' x a (3*s))
    (m : ok' y (a+s) (3*s)) (r : ok' z (a+2*s) (3*s)) :
    ok' (.three x y z) a s := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,m⟩,r⟩
open private part1 part5 part7 part11 part12 part13 part14 part15 part17 part19 part20 part21 part22 part27 part28 part29 part30 part31 part32 part33 part39 part40 part41 part44 part45 part46 part47 part48 part50 part52 part53 part54 part55 part58 part59 part60 part62 part63 part66 part69 part71 part72 part73 part74 part75 part77 part79 part80 part81 part83 part87 part89 part90 part91 part93 part94 part97 part98 part99 part101 part102 part105 part107 part108 part110 part111 part112 part114 part116 part117 part118 part119 part120 from Collatz.Community.Ledger.TriplingInitialInterval38

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
private theorem p1 : ok' part1 2 2 := by decide +kernel
private theorem p5 : ok' part5 3 16 := by decide +kernel
private theorem p7 : ok' part7 11 48 := by decide +kernel
private theorem p11 : ok' part11 27 864 := by decide +kernel
private theorem p12 : ok' part12 315 864 := by decide +kernel
private theorem p13 : ok' part13 603 864 := by decide +kernel
private theorem p14 : ok' part14 171 288 := by decide +kernel
private theorem p15 : ok' part15 75 144 := by decide +kernel
private theorem p17 : ok' part17 123 432 := by decide +kernel
private theorem p19 : ok' part19 267 864 := by decide +kernel
private theorem p20 : ok' part20 699 864 := by decide +kernel
private theorem p21 : ok' part21 411 432 := by decide +kernel
private theorem p22 : ok' part22 43 48 := by decide +kernel
private theorem p27 : ok' part27 7 432 := by decide +kernel
private theorem p28 : ok' part28 151 432 := by decide +kernel
private theorem p29 : ok' part29 295 432 := by decide +kernel
private theorem p30 : ok' part30 55 144 := by decide +kernel
private theorem p31 : ok' part31 103 144 := by decide +kernel
private theorem p32 : ok' part32 23 48 := by decide +kernel
private theorem p33 : ok' part33 39 48 := by decide +kernel
private theorem p39 : ok' part39 15 2592 := by decide +kernel
private theorem p40 : ok' part40 879 2592 := by decide +kernel
private theorem p41 : ok' part41 1743 2592 := by decide +kernel
private theorem p44 : ok' part44 303 5184 := by decide +kernel
private theorem p45 : ok' part45 2031 5184 := by decide +kernel
private theorem p46 : ok' part46 3759 5184 := by decide +kernel
private theorem p47 : ok' part47 1167 1728 := by decide +kernel
private theorem p48 : ok' part48 591 864 := by decide +kernel
private theorem p50 : ok' part50 159 864 := by decide +kernel
private theorem p52 : ok' part52 447 2592 := by decide +kernel
private theorem p53 : ok' part53 1311 2592 := by decide +kernel
private theorem p54 : ok' part54 2175 2592 := by decide +kernel
private theorem p55 : ok' part55 735 864 := by decide +kernel
private theorem p58 : ok' part58 63 1296 := by decide +kernel
private theorem p59 : ok' part59 495 1296 := by decide +kernel
private theorem p60 : ok' part60 927 1296 := by decide +kernel
private theorem p62 : ok' part62 207 864 := by decide +kernel
private theorem p63 : ok' part63 639 864 := by decide +kernel
private theorem p66 : ok' part66 351 2592 := by decide +kernel
private theorem p69 : ok' part69 1215 10368 := by decide +kernel
private theorem p71 : ok' part71 6399 20736 := by decide +kernel
private theorem p72 : ok' part72 16767 20736 := by decide +kernel
private theorem p73 : ok' part73 3807 5184 := by decide +kernel
private theorem p74 : ok' part74 2079 2592 := by decide +kernel
private theorem p75 : ok' part75 783 864 := by decide +kernel
private theorem p77 : ok' part77 111 288 := by decide +kernel
private theorem p79 : ok' part79 255 864 := by decide +kernel
private theorem p80 : ok' part80 543 864 := by decide +kernel
private theorem p81 : ok' part81 831 864 := by decide +kernel
private theorem p83 : ok' part83 31 144 := by decide +kernel
private theorem p87 : ok' part87 79 2592 := by decide +kernel
private theorem p89 : ok' part89 1375 5184 := by decide +kernel
private theorem p90 : ok' part90 3967 5184 := by decide +kernel
private theorem p91 : ok' part91 511 1296 := by decide +kernel
private theorem p93 : ok' part93 943 2592 := by decide +kernel
private theorem p94 : ok' part94 2239 2592 := by decide +kernel
private theorem p97 : ok' part97 223 2592 := by decide +kernel
private theorem p98 : ok' part98 1519 2592 := by decide +kernel
private theorem p99 : ok' part99 655 1296 := by decide +kernel
private theorem p101 : ok' part101 1087 2592 := by decide +kernel
private theorem p102 : ok' part102 2383 2592 := by decide +kernel
private theorem p105 : ok' part105 367 2592 := by decide +kernel
private theorem p107 : ok' part107 1663 5184 := by decide +kernel
private theorem p108 : ok' part108 4255 5184 := by decide +kernel
private theorem p110 : ok' part110 799 2592 := by decide +kernel
private theorem p111 : ok' part111 2095 2592 := by decide +kernel
private theorem p112 : ok' part112 1231 1296 := by decide +kernel
private theorem p114 : ok' part114 127 432 := by decide +kernel
private theorem p116 : ok' part116 271 864 := by decide +kernel
private theorem p117 : ok' part117 703 864 := by decide +kernel
private theorem p118 : ok' part118 415 432 := by decide +kernel
private theorem p119 : ok' part119 47 48 := by decide +kernel
private theorem p120 : ok' part120 5 4 := by decide +kernel
private theorem checked_cover : ok' part0 2 1 := (b2 p1 (b2 (b2 (b2 p5 (b3 p7 (b3 (b2 (b3 p11 p12 p13) p14) p15 (b3 p17 (b2 p19 p20) p21)) p22)) (b2 (b3 (b3 (b3 p27 p28 p29) p30 p31) p32 p33) (b3 (b3 (b2 (b3 (b3 p39 p40 p41) (b2 (b3 p44 p45 p46) p47) p48) (b3 p50 (b3 p52 p53 p54) p55)) (b3 (b3 p58 p59 p60) (b2 p62 p63) (b2 (b3 p66 (b2 (b2 p69 (b2 p71 p72)) p73) p74) p75)) (b2 p77 (b3 p79 p80 p81))) (b3 p83 (b3 (b3 (b2 p87 (b2 p89 p90)) p91 (b2 p93 p94)) (b3 (b2 p97 p98) p99 (b2 p101 p102)) (b3 (b2 p105 (b2 p107 p108)) (b2 p110 p111) p112)) (b3 p114 (b2 p116 p117) p118)) p119))) p120))

theorem interval_cover : Covers (checkDescent rule) 38 := by
  intro n hn
  obtain ⟨a,s,k,w,start,ok⟩ := covers_tree (check:=check) (C:=38) part0 2 1 (n-2) checked_cover
  obtain ⟨x,t,j,path,hx,pass⟩ := covers_tree (check:=checkDescent rule) (C:=38) (replacement a s w) a s k ok
  exact ⟨x,t,j,path,by clear * - hn start hx; omega,pass⟩

theorem initial_interval {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (oracle : Prices rule V) {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0<n) (price : 38*n<V B) : P n ↔ P 1 :=
  interval_of_cover hp oracle interval_cover below pos price

theorem high_words : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let row := lowerRow i.val (2+j.val)
    checkExit rule row.1 (2^22*9) (2^i.val) 869 (decode row.2)=true := by decide +kernel

theorem clock_eleven_certified : TriplingAffineClockEleven.Certified rule := by decide +kernel
theorem clock_twelve_certified : TriplingAffineClockTwelve.Certified rule := by decide +kernel
theorem transport_certified : TriplingAffineClockTransport.Certified rule := by decide +kernel

#print axioms bounds
#print axioms prices
#print axioms marked_budget
#print axioms interval_cover
#print axioms initial_interval
#print axioms high_words
#print axioms clock_eleven_certified
#print axioms clock_twelve_certified
#print axioms transport_certified
end CollatzConjecture.TriplingClockNineZeroPriceBank
