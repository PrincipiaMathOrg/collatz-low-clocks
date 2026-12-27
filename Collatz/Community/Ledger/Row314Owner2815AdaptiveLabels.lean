import Collatz.Community.Ledger.Row314Owner2815KeepAbsent

/-!
# Owner-2815: the 33 adaptive labels of n-b17e2b58fe at `price extra`

Part lean-67902c5f6f73. Each of the 33 depth-20 labels of n-b17e2b58fe is a disjoint dyadic
partition (195 cells): the 34 merger/Local receipts of `Row314AdaptiveLocalReceipts` (paid by
`Row314Owner2815Labels.ad_merger_*`, `Row314Owner2815MarkedSource.classPaid_ad_*`,
`Row314Owner2815LineASource.classPaid_ad_*`) and 161 outside-Keep cells (98 at depth 22, 63 at
depths 23-25: the canonical dyadic complement of the receipts, matching the note's count
`outside Keep: 161`). An outside-Keep cell is unmarked by the argument of
`Row314Owner2815KeepAbsent` (`not_keep` here, then `Row314Owner2815KeepAbsent.not_mark_of`), so it
is paid (`piece`); `label_<r>` combines the cells with `Row314Owner2815Labels.split`.
-/


namespace CollatzConjecture.Row314Owner2815AdaptiveLabels
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Owner2815Labels (terminal ClassPaid)
open Row314NestedSiblingRule (Mark price)
open Row314FootRank (Foot CompanionBook)

/-- The modulus `241864704*2^d` of the owner progression on a depth-`d` cell. -/
def S (d : ℕ) : ℕ := 241864704*2^d

/-- The 161 outside-Keep cells `(N, d)` of the 33 labels of n-b17e2b58fe. -/
def pieces : List (ℕ × ℕ) := [(100020,22), (1148596,22), (2197172,22), (7440052,23), (100404,22), (1148980,22), (6391860,23), (3246132,22), (129972,23), (12712884,24), (2227124,22), (3275700,22), (178868,22), (1227444,22), (10664628,24), (6470324,23), (3324596,22), (230311,22), (1278887,22), (2327463,23), (6521767,24), (3376039,22), (280244,22), (1328820,22), (2377396,22), (3425972,23), (24397492,25), (16008884,24), (302772,22), (1351348,22), (6594228,23), (3448500,22), (304039,22), (1352615,23), (2401191,22), (3449767,22), (331188,23), (4525492,24), (29691316,25), (1379764,22), (2428340,22), (3476916,22), (4526759,23), (1381031,22), (2429607,22), (3478183,22), (352692,23), (4546996,24), (1401268,22), (2449844,22), (3498420,22), (419508,24), (4613812,23), (1468084,22), (2516660,22), (3565236,22), (462503,22), (1511079,22), (2559655,22), (7802535,23), (542631,22), (1591207,22), (2639783,23), (6834087,24), (15222695,25), (3688359,22), (547508,22), (1596084,23), (2644660,22), (3693236,22), (552884,22), (1601460,23), (5795764,24), (2650036,22), (3698612,22), (570791,22), (1619367,22), (2667943,24), (27833767,25), (6862247,23), (3716519,22), (585652,22), (1634228,22), (2682804,22), (7925684,23), (632487,22), (1681063,22), (19506855,25), (11118247,24), (6923943,23), (3778215,22), (693415,22), (1741991,22), (2790567,23), (6984871,25), (15373479,24), (3839143,22), (5002292,23), (1856564,22), (2905140,22), (3953716,22), (829748,22), (1878324,22), (2926900,24), (28092724,25), (7121204,23), (3975476,22), (874036,23), (5068340,24), (13456948,25), (1922612,22), (2971188,22), (4019764,22), (891815,23), (1940391,22), (2988967,22), (4037543,22), (893863,22), (1942439,22), (11379623,24), (7185319,23), (4039591,22), (904615,22), (1953191,23), (3001767,22), (4050343,22), (909991,22), (1958567,22), (3007143,22), (4055719,23), (917300,22), (1965876,22), (3014452,22), (4063028,24), (12451636,25), (8257332,23), (930445,22), (6173325,23), (3027597,22), (4076173,22), (936615,22), (1985191,22), (3033767,22), (4082343,24), (29248167,25), (8276647,23), (1019815,22), (2068391,23), (23039911,25), (14651303,24), (3116967,22), (4165543,22), (1028263,22), (2076839,22), (3125415,22), (4173991,24), (8368295,23), (1040052,22), (2088628,23), (3137204,22), (4185780,22)]

/-- The node-2815 owner parent of the cell `N mod 2^d` is `62972722+241864704 (N+2^d z)`. -/
def A (N : ℕ) : ℕ := 62972722+241864704*N

/-- Gate parameters `t₀ (mod S/gcd)` of the pieces met by the gate of `book729_548`. -/
def H548 : List (ℕ × ℕ × ℕ) := [(100020,22,5126818), (1148596,22,58874530), (2197172,22,112622242), (7440052,23,381360802), (100404,22,5146501), (1148980,22,58894213), (6391860,23,327632773), (3246132,22,166389637), (129972,23,6662092), (12712884,24,651634636), (2227124,22,114157516), (3275700,22,167905228), (178868,22,9168394), (1227444,22,62916106), (10664628,24,546645514), (6470324,23,331654666), (3324596,22,170411530), (280244,22,14364706), (1328820,22,68112418), (2377396,22,121860130), (3425972,23,175607842), (24397492,25,1250562082), (16008884,24,820580386), (302772,22,15519442), (1351348,22,69267154), (6594228,23,338005714), (3448500,22,176762578), (331188,23,16975984), (4525492,24,231966832), (29691316,25,1521911920), (1379764,22,70723696), (2428340,22,124471408), (3476916,22,178219120), (352692,23,18078232), (4546996,24,233069080), (1401268,22,71825944), (2449844,22,125573656), (3498420,22,179321368), (419508,24,21503074), (4613812,23,236493922), (1468084,22,75250786), (2516660,22,128998498), (3565236,22,182746210), (547508,22,28064074), (1596084,23,81811786), (2644660,22,135559498), (3693236,22,189307210), (552884,22,28339636), (1601460,23,82087348), (5795764,24,297078196), (2650036,22,135835060), (3698612,22,189582772), (585652,22,30019252), (1634228,22,83766964), (2682804,22,137514676), (7925684,23,406253236), (5002292,23,256406557), (1856564,22,95163421), (2905140,22,148911133), (3953716,22,202658845), (829748,22,42531079), (1878324,22,96278791), (2926900,24,150026503), (28092724,25,1439971591), (7121204,23,365017351), (3975476,22,203774215), (874036,23,44801185), (5068340,24,259792033), (13456948,25,689773729), (1922612,22,98548897), (2971188,22,152296609), (4019764,22,206044321), (917300,22,47018803), (1965876,22,100766515), (3014452,22,154514227), (4063028,24,208261939), (12451636,25,638243635), (8257332,23,423252787), (1040052,22,53310802), (2088628,23,107058514), (3137204,22,160806226), (4185780,22,214553938)]

/-- Gate parameters of the pieces met by the gate of `book729_656`. -/
def H656 : List (ℕ × ℕ × ℕ) := [(230311,22,1967541), (1278887,22,10925493), (2327463,23,19883445), (6521767,24,55715253), (3376039,22,28841397), (304039,22,2597397), (1352615,23,11555349), (2401191,22,20513301), (3449767,22,29471253), (4526759,23,38671962), (1381031,22,11798106), (2429607,22,20756058), (3478183,22,29714010), (462503,22,3951150), (1511079,22,12909102), (2559655,22,21867054), (7802535,23,66656814), (542631,22,4635681), (1591207,22,13593633), (2639783,23,22551585), (6834087,24,58383393), (15222695,25,130047009), (3688359,22,31509537), (570791,22,4876251), (1619367,22,13834203), (2667943,24,22792155), (27833767,25,237783003), (6862247,23,58623963), (3716519,22,31750107), (632487,22,5403318), (1681063,22,14361270), (19506855,25,166646454), (11118247,24,94982838), (6923943,23,59151030), (3778215,22,32277174), (693415,22,5923824), (1741991,22,14881776), (2790567,23,23839728), (6984871,25,59671536), (15373479,24,131335152), (3839143,22,32797680), (891815,23,7618749), (1940391,22,16576701), (2988967,22,25534653), (4037543,22,34492605), (893863,22,7636245), (1942439,22,16594197), (11379623,24,97215765), (7185319,23,61383957), (4039591,22,34510101), (904615,22,7728099), (1953191,23,16686051), (3001767,22,25644003), (4050343,22,34601955), (909991,22,7774026), (1958567,22,16731978), (3007143,22,25689930), (4055719,23,34647882), (936615,22,8001474), (1985191,22,16959426), (3033767,22,25917378), (4082343,24,34875330), (29248167,25,249866178), (8276647,23,70707138), (1019815,22,8712249), (2068391,23,17670201), (23039911,25,196829241), (14651303,24,125165625), (3116967,22,26628153), (4165543,22,35586105), (1028263,22,8784420), (2076839,22,17742372), (3125415,22,26700324), (4173991,24,35658276), (8368295,23,71490084)]

private def far (a m : ℕ) : Bool :=
  pieces.all fun p => decide (A p.1 % Nat.gcd (S p.2) m ≠ a % Nat.gcd (S p.2) m)

private theorem far_mod {N d b a m : ℕ} (hN : (N,d) ∈ pieces) (ok : far a m=true)
    (hb : b % S d=A N % S d) (hit : b % m=a % m) : False := by
  have apart := of_decide_eq_true (List.all_eq_true.mp ok (N,d) hN)
  have eq₁ : b % Nat.gcd (S d) m=A N % Nat.gcd (S d) m := by
    have e := congrArg (fun x => x % Nat.gcd (S d) m) hb
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (S d) m)] at e
    exact e
  have eq₂ : b % Nat.gcd (S d) m=a % Nat.gcd (S d) m := by
    have e := congrArg (fun x => x % Nat.gcd (S d) m) hit
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (S d) m)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem farVal {N d b a m : ℕ} (hN : (N,d) ∈ pieces) (ok : far a m=true)
    (hb : b % S d=A N % S d) (t : ℕ) : b ≠ a+m*t := by
  rintro rfl
  exact far_mod hN ok hb (by simp [Nat.add_mod])

private def farBook (gs : List Gate) : Bool := gs.all (fun g => far g.form.constant g.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem noFoot {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) : ¬Foot b := by
  rintro ⟨gs,tag,g,mem,eqn⟩
  have ok : farBook gs=true := by cases tag <;> decide +kernel
  exact far_mod hN (List.all_eq_true.mp ok g mem) hb eqn

private def callers : List (ℕ × ℕ) :=
  H548.map (fun q => (735634+419904*q.2.2, 419904*(S q.2.1 / Nat.gcd (S q.2.1) 4718592))) ++
  H656.map (fun q => (377938+419904*q.2.2, 419904*(S q.2.1 / Nat.gcd (S q.2.1) 28311552)))

private def callerFar (gs : List Gate) : Bool :=
  callers.all fun r => gs.all fun g =>
    decide (r.1 % Nat.gcd r.2 g.form.slope ≠ g.form.constant % Nat.gcd r.2 g.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem callers_far {gs : List Gate} (tag : CompanionBook gs) : callerFar gs=true := by
  cases tag <;> decide +kernel

/-- Every caller class of the two single-gate Called books misses `Foot`. -/
private theorem caller_not_foot {R m b : ℕ} (hm : (R,m) ∈ callers) (hb : b % m=R % m) :
    ¬Foot b := by
  rintro ⟨gs,tag,g,mem,hit⟩
  have apart := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (callers_far tag) (R,m) hm) g mem)
  have eq₁ : b % Nat.gcd m g.form.slope=R % Nat.gcd m g.form.slope := by
    have e := congrArg (fun x => x % Nat.gcd m g.form.slope) hb
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left m g.form.slope)] at e
    exact e
  have eq₂ : b % Nat.gcd m g.form.slope=g.form.constant % Nat.gcd m g.form.slope := by
    have e := congrArg (fun x => x % Nat.gcd m g.form.slope) hit
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right m g.form.slope)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

/-- Pinning the gate parameter: `c+s t ≡ c+s t₀ (mod S)` fixes the caller `f+419904 t` modulo
`419904 (S / gcd S s)`. -/
private theorem pin {c s S t t₀ : ℕ} (hS : 0<S) (ht : (c+s*t) % S=(c+s*t₀) % S) (f : ℕ) :
    (f+419904*t) % (419904*(S / Nat.gcd S s))=(f+419904*t₀) % (419904*(S / Nat.gcd S s)) := by
  have e : s*t ≡ s*t₀ [MOD S] := Nat.ModEq.add_left_cancel' c ht
  have e2 : t ≡ t₀ [MOD S / Nat.gcd S s] := Nat.ModEq.cancel_left_div_gcd hS e
  exact Nat.ModEq.add_left f (Nat.ModEq.mul_left' 419904 e2)

/-- Per piece and Called book: the gate misses the piece's owner class by gcd, or a listed `t₀`
solves the gate congruence. -/
private def gateOk (H : List (ℕ × ℕ × ℕ)) (c s : ℕ) : Bool :=
  pieces.all fun p =>
    decide (A p.1 % Nat.gcd (S p.2) s ≠ c % Nat.gcd (S p.2) s) ||
    H.any fun q => decide (q.1=p.1 ∧ q.2.1=p.2 ∧ (c+s*q.2.2) % S p.2=A p.1 % S p.2)

private theorem ok548 : gateOk H548 8266546 4718592=true := by decide +kernel
private theorem ok656 : gateOk H656 25482034 28311552=true := by decide +kernel

private theorem single {H : List (ℕ × ℕ × ℕ)} {c s fc : ℕ} (ok : gateOk H c s=true)
    (mem : ∀ q ∈ H, (fc+419904*q.2.2, 419904*(S q.2.1 / Nat.gcd (S q.2.1) s)) ∈ callers)
    {N d t : ℕ} (hN : (N,d) ∈ pieces) (hb : (c+s*t) % S d=A N % S d)
    (foot : Foot (fc+419904*t)) : False := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok (N,d) hN) with far | any
  · have apart := of_decide_eq_true far
    apply apart
    have eq₁ := congrArg (fun x => x % Nat.gcd (S d) s) hb
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (S d) s)] at eq₁
    rw [← eq₁]
    have e : (c+s*t) % s=c % s := by simp [Nat.add_mod]
    have e2 := congrArg (fun x => x % Nat.gcd (S d) s) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (S d) s)] at e2
    exact e2
  · obtain ⟨⟨N',d',t₀⟩,hq,ok⟩ := List.any_eq_true.mp any
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true ok
    simp only at h1 h2 h3
    subst h1 h2
    have hS : 0<S d' := by unfold S; positivity
    have p := pin (c:=c) (s:=s) hS (t:=t) (t₀:=t₀) (hb.trans h3.symm) fc
    exact caller_not_foot (mem _ hq) p foot

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem noCalled {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) :
    ¬Row314FootCallerCheap.Called b := by
  rintro ⟨f,gs,tag,g,mem,t,foot,rfl⟩
  have three : farBook gs=true ∨ (gs=Row314JointCheap.book729_548 ∧ f=⟨735634,419904⟩) ∨
      (gs=Row314JointCheap.book729_656 ∧ f=⟨377938,419904⟩) := by
    cases tag <;> first
      | exact Or.inl (by decide +kernel)
      | exact Or.inr (Or.inl ⟨rfl,rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  rcases three with ok | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact farVal hN (List.all_eq_true.mp ok g mem) hb t rfl
  · change g ∈ [⟨⟨8266546,4718592⟩,19,false⟩] at mem
    rw [List.mem_singleton] at mem
    subst mem
    exact single ok548 (fun q hq => List.mem_append_left _ (List.mem_map_of_mem hq)) hN hb foot
  · change g ∈ [⟨⟨25482034,28311552⟩,20,false⟩] at mem
    rw [List.mem_singleton] at mem
    subst mem
    exact single ok656 (fun q hq => List.mem_append_right _ (List.mem_map_of_mem hq)) hN hb foot

private def farReceipts (rs : List Row314FootInterior.Receipt) : Bool :=
  rs.all (fun r => far r.gate.form.constant r.gate.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem noInterior {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  have ok : farReceipts rs=true := by cases tag <;> decide +kernel
  exact far_mod hN (List.all_eq_true.mp ok r mem) hb eqn

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem noDirect {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) :
    ¬Row314DirectSupport.Donors b := by
  intro tag
  cases tag with
  | gate0 t => exact farVal (a:=31129325362) (m:=19327352832) hN (by decide +kernel) hb t rfl
  | gate1 t => exact farVal (a:=102956847922) (m:=57982058496) hN (by decide +kernel) hb t rfl
  | gate2 t => exact farVal (a:=64302142258) (m:=57982058496) hN (by decide +kernel) hb t rfl
  | gate3 t => exact farVal (a:=132185465650) (m:=77309411328) hN (by decide +kernel) hb t rfl
  | gate4 t => exact farVal (a:=810292663090) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate5 t => exact farVal (a:=14296163122) (m:=9663676416) hN (by decide +kernel) hb t rfl
  | gate6 t => exact farVal (a:=655673840434) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate7 t => exact farVal (a:=83629495090) (m:=57982058496) hN (by decide +kernel) hb t rfl
  | gate8 t => exact farVal (a:=501055017778) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate9 t => exact farVal (a:=678889313074) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate10 t => exact farVal (a:=833508135730) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate11 t => exact farVal (a:=524270490418) (m:=463856467968) hN (by decide +kernel) hb t rfl
  | gate12 t => exact farVal (a:=136054711090) (m:=77309411328) hN (by decide +kernel) hb t rfl

private def farVirtual (gs : List Gate) (a d : ℕ) : Bool :=
  gs.all (fun g => far (value g.form a) (g.form.slope*d))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 400000000 in
private theorem noVirtual {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) :
    ¬Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs,a,e,tag,g,mem,t,rfl⟩
  have ok : farVirtual gs a e=true := by cases tag <;> decide +kernel
  exact farVal hN (List.all_eq_true.mp ok g mem) hb t (by unfold value; ring)

private theorem noLow {N d b : ℕ} (hN : (N,d) ∈ pieces) (hb : b % S d=A N % S d) :
    ¬Row314LocalizedFootprints.LowDonors b :=
  fun tag => tag.elim (noCalled hN hb) (fun row => row.elim (noInterior hN hb)
    (fun q => q.elim (noDirect hN hb) (noVirtual hN hb)))

/-- The node-2815 owner of a piece is outside literal `Keep`. -/
theorem not_keep {N d : ℕ} (hN : (N,d) ∈ pieces) (z : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (62972722+241864704*(N+2^d*z)) := by
  have hb : (62972722+241864704*(N+2^d*z)) % S d=A N % S d := by
    have e : 62972722+241864704*(N+2^d*z)=A N+S d*z := by unfold A S; ring
    rw [e, Nat.add_mul_mod_self_left]
  rintro ((foot | low | bad) | ⟨s,eqn,_⟩ | ⟨s,eqn,_⟩)
  · exact noFoot hN hb foot
  · exact noLow hN hb low
  · exact bad
  · change _=82+288*(127+288*s) at eqn
    exact farVal (a:=36658) (m:=82944) hN (by decide +kernel) hb s (by rw [eqn]; ring)
  · change _=82+288*(1007+1728*s) at eqn
    exact farVal (a:=290098) (m:=497664) hN (by decide +kernel) hb s (by rw [eqn]; ring)

/-- Each outside-Keep cell is paid at the actual rank `price extra`. -/
theorem piece (extra : ℕ → Prop) {N d : ℕ} (hN : (N,d) ∈ pieces) : ClassPaid (price extra) N d :=
  Row314Owner2815Unmarked.classPaid_of_unmarked fun z =>
    Row314Owner2815KeepAbsent.not_mark_of _ (not_keep hN z)

/-! ## The 33 whole depth-20 labels at `price extra` -/

/-- Label `u ≡ 100020 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_100020 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 100020 20 :=
  (Row314Owner2815Labels.split (a:=100020) (b:=1148596) (d:=20) (Row314Owner2815Labels.split (a:=100020) (b:=2197172) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1148596) (b:=3245748) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=3245748) (b:=7440052) (d:=22) (Row314Owner2815MarkedSource.classPaid_ad_3245748 inc) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 100404 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_100404 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 100404 20 :=
  (Row314Owner2815Labels.split (a:=100404) (b:=1148980) (d:=20) (Row314Owner2815Labels.split (a:=100404) (b:=2197556) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2197556) (b:=6391860) (d:=22) Row314Owner2815Labels.ad_merger_2197556 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1148980) (b:=3246132) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 129972 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_129972 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 129972 20 :=
  (Row314Owner2815Labels.split (a:=129972) (b:=1178548) (d:=20) (Row314Owner2815Labels.split (a:=129972) (b:=2227124) (d:=21) (Row314Owner2815Labels.split (a:=129972) (b:=4324276) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4324276) (b:=12712884) (d:=23) Row314Owner2815Labels.ad_merger_4324276 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1178548) (b:=3275700) (d:=21) Row314Owner2815Labels.ad_merger_1178548 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 178868 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_178868 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 178868 20 :=
  (Row314Owner2815Labels.split (a:=178868) (b:=1227444) (d:=20) (Row314Owner2815Labels.split (a:=178868) (b:=2276020) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2276020) (b:=6470324) (d:=22) (Row314Owner2815Labels.split (a:=2276020) (b:=10664628) (d:=23) Row314Owner2815Labels.ad_merger_2276020 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1227444) (b:=3324596) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 230311 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_230311 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 230311 20 :=
  (Row314Owner2815Labels.split (a:=230311) (b:=1278887) (d:=20) (Row314Owner2815Labels.split (a:=230311) (b:=2327463) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2327463) (b:=6521767) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=6521767) (b:=14910375) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_14910375 inc) (by norm_num)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1278887) (b:=3376039) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 280244 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_280244 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 280244 20 :=
  (Row314Owner2815Labels.split (a:=280244) (b:=1328820) (d:=20) (Row314Owner2815Labels.split (a:=280244) (b:=2377396) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1328820) (b:=3425972) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=3425972) (b:=7620276) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=7620276) (b:=16008884) (d:=23) (Row314Owner2815Labels.split (a:=7620276) (b:=24397492) (d:=24) Row314Owner2815Labels.ad_merger_7620276 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 302772 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_302772 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 302772 20 :=
  (Row314Owner2815Labels.split (a:=302772) (b:=1351348) (d:=20) (Row314Owner2815Labels.split (a:=302772) (b:=2399924) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2399924) (b:=6594228) (d:=22) Row314Owner2815Labels.ad_merger_2399924 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1351348) (b:=3448500) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 304039 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_304039 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 304039 20 :=
  (Row314Owner2815Labels.split (a:=304039) (b:=1352615) (d:=20) (Row314Owner2815Labels.split (a:=304039) (b:=2401191) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1352615) (b:=3449767) (d:=21) (Row314Owner2815Labels.split (a:=1352615) (b:=5546919) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_5546919 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 331188 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_331188 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 331188 20 :=
  (Row314Owner2815Labels.split (a:=331188) (b:=1379764) (d:=20) (Row314Owner2815Labels.split (a:=331188) (b:=2428340) (d:=21) (Row314Owner2815Labels.split (a:=331188) (b:=4525492) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4525492) (b:=12914100) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=12914100) (b:=29691316) (d:=24) Row314Owner2815Labels.ad_merger_12914100 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1379764) (b:=3476916) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 332455 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_332455 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 332455 20 :=
  (Row314Owner2815Labels.split (a:=332455) (b:=1381031) (d:=20) (Row314Owner2815Labels.split (a:=332455) (b:=2429607) (d:=21) (Row314Owner2815Labels.split (a:=332455) (b:=4526759) (d:=22) Row314Owner2815Labels.ad_merger_332455 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1381031) (b:=3478183) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 352692 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_352692 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 352692 20 :=
  (Row314Owner2815Labels.split (a:=352692) (b:=1401268) (d:=20) (Row314Owner2815Labels.split (a:=352692) (b:=2449844) (d:=21) (Row314Owner2815Labels.split (a:=352692) (b:=4546996) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4546996) (b:=12935604) (d:=23) (piece extra (by decide +kernel)) Row314Owner2815Labels.ad_merger_12935604 (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1401268) (b:=3498420) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 419508 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_419508 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 419508 20 :=
  (Row314Owner2815Labels.split (a:=419508) (b:=1468084) (d:=20) (Row314Owner2815Labels.split (a:=419508) (b:=2516660) (d:=21) (Row314Owner2815Labels.split (a:=419508) (b:=4613812) (d:=22) (Row314Owner2815Labels.split (a:=419508) (b:=8808116) (d:=23) (piece extra (by decide +kernel)) Row314Owner2815Labels.ad_merger_8808116 (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1468084) (b:=3565236) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 462503 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_462503 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 462503 20 :=
  (Row314Owner2815Labels.split (a:=462503) (b:=1511079) (d:=20) (Row314Owner2815Labels.split (a:=462503) (b:=2559655) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1511079) (b:=3608231) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=3608231) (b:=7802535) (d:=22) (Row314Owner2815LineASource.classPaid_ad_3608231 inc) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 542631 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_542631 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 542631 20 :=
  (Row314Owner2815Labels.split (a:=542631) (b:=1591207) (d:=20) (Row314Owner2815Labels.split (a:=542631) (b:=2639783) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2639783) (b:=6834087) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=6834087) (b:=15222695) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=15222695) (b:=31999911) (d:=24) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_31999911 inc) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1591207) (b:=3688359) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 547508 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_547508 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 547508 20 :=
  (Row314Owner2815Labels.split (a:=547508) (b:=1596084) (d:=20) (Row314Owner2815Labels.split (a:=547508) (b:=2644660) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1596084) (b:=3693236) (d:=21) (Row314Owner2815Labels.split (a:=1596084) (b:=5790388) (d:=22) (piece extra (by decide +kernel)) Row314Owner2815Labels.ad_merger_5790388 (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 552884 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_552884 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 552884 20 :=
  (Row314Owner2815Labels.split (a:=552884) (b:=1601460) (d:=20) (Row314Owner2815Labels.split (a:=552884) (b:=2650036) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1601460) (b:=3698612) (d:=21) (Row314Owner2815Labels.split (a:=1601460) (b:=5795764) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=5795764) (b:=14184372) (d:=23) (piece extra (by decide +kernel)) Row314Owner2815Labels.ad_merger_14184372 (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 570791 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_570791 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 570791 20 :=
  (Row314Owner2815Labels.split (a:=570791) (b:=1619367) (d:=20) (Row314Owner2815Labels.split (a:=570791) (b:=2667943) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2667943) (b:=6862247) (d:=22) (Row314Owner2815Labels.split (a:=2667943) (b:=11056551) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=11056551) (b:=27833767) (d:=24) (Row314Owner2815LineASource.classPaid_ad_11056551 inc) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1619367) (b:=3716519) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 585652 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_585652 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 585652 20 :=
  (Row314Owner2815Labels.split (a:=585652) (b:=1634228) (d:=20) (Row314Owner2815Labels.split (a:=585652) (b:=2682804) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1634228) (b:=3731380) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=3731380) (b:=7925684) (d:=22) (Row314Owner2815MarkedSource.classPaid_ad_3731380 inc) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 632487 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_632487 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 632487 20 :=
  (Row314Owner2815Labels.split (a:=632487) (b:=1681063) (d:=20) (Row314Owner2815Labels.split (a:=632487) (b:=2729639) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2729639) (b:=6923943) (d:=22) (Row314Owner2815Labels.split (a:=2729639) (b:=11118247) (d:=23) (Row314Owner2815Labels.split (a:=2729639) (b:=19506855) (d:=24) Row314Owner2815Labels.ad_merger_2729639 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1681063) (b:=3778215) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 693415 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_693415 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 693415 20 :=
  (Row314Owner2815Labels.split (a:=693415) (b:=1741991) (d:=20) (Row314Owner2815Labels.split (a:=693415) (b:=2790567) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2790567) (b:=6984871) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=6984871) (b:=15373479) (d:=23) (Row314Owner2815Labels.split (a:=6984871) (b:=23762087) (d:=24) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_23762087 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1741991) (b:=3839143) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 807988 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_807988 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 807988 20 :=
  (Row314Owner2815Labels.split (a:=807988) (b:=1856564) (d:=20) (Row314Owner2815Labels.split (a:=807988) (b:=2905140) (d:=21) (Row314Owner2815Labels.split (a:=807988) (b:=5002292) (d:=22) Row314Owner2815Labels.ad_merger_807988 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1856564) (b:=3953716) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 829748 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_829748 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 829748 20 :=
  (Row314Owner2815Labels.split (a:=829748) (b:=1878324) (d:=20) (Row314Owner2815Labels.split (a:=829748) (b:=2926900) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2926900) (b:=7121204) (d:=22) (Row314Owner2815Labels.split (a:=2926900) (b:=11315508) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=11315508) (b:=28092724) (d:=24) Row314Owner2815Labels.ad_merger_11315508 (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1878324) (b:=3975476) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 874036 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_874036 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 874036 20 :=
  (Row314Owner2815Labels.split (a:=874036) (b:=1922612) (d:=20) (Row314Owner2815Labels.split (a:=874036) (b:=2971188) (d:=21) (Row314Owner2815Labels.split (a:=874036) (b:=5068340) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=5068340) (b:=13456948) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=13456948) (b:=30234164) (d:=24) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_ad_30234164 inc) (by norm_num)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1922612) (b:=4019764) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 891815 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_891815 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 891815 20 :=
  (Row314Owner2815Labels.split (a:=891815) (b:=1940391) (d:=20) (Row314Owner2815Labels.split (a:=891815) (b:=2988967) (d:=21) (Row314Owner2815Labels.split (a:=891815) (b:=5086119) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_5086119 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1940391) (b:=4037543) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 893863 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_893863 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 893863 20 :=
  (Row314Owner2815Labels.split (a:=893863) (b:=1942439) (d:=20) (Row314Owner2815Labels.split (a:=893863) (b:=2991015) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=2991015) (b:=7185319) (d:=22) (Row314Owner2815Labels.split (a:=2991015) (b:=11379623) (d:=23) (Row314Owner2815LineASource.classPaid_ad_2991015 inc) (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (Row314Owner2815Labels.split (a:=1942439) (b:=4039591) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 904615 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_904615 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 904615 20 :=
  (Row314Owner2815Labels.split (a:=904615) (b:=1953191) (d:=20) (Row314Owner2815Labels.split (a:=904615) (b:=3001767) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1953191) (b:=4050343) (d:=21) (Row314Owner2815Labels.split (a:=1953191) (b:=6147495) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_6147495 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 909991 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_909991 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 909991 20 :=
  (Row314Owner2815Labels.split (a:=909991) (b:=1958567) (d:=20) (Row314Owner2815Labels.split (a:=909991) (b:=3007143) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1958567) (b:=4055719) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4055719) (b:=8250023) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_8250023 inc) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 917300 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_917300 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 917300 20 :=
  (Row314Owner2815Labels.split (a:=917300) (b:=1965876) (d:=20) (Row314Owner2815Labels.split (a:=917300) (b:=3014452) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1965876) (b:=4063028) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4063028) (b:=8257332) (d:=22) (Row314Owner2815Labels.split (a:=4063028) (b:=12451636) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=12451636) (b:=29228852) (d:=24) (piece extra (by decide +kernel)) Row314Owner2815Labels.ad_merger_29228852 (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 930445 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_930445 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 930445 20 :=
  (Row314Owner2815Labels.split (a:=930445) (b:=1979021) (d:=20) (Row314Owner2815Labels.split (a:=930445) (b:=3027597) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1979021) (b:=4076173) (d:=21) (Row314Owner2815Labels.split (a:=1979021) (b:=6173325) (d:=22) Row314Owner2815Labels.ad_merger_1979021 (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 936615 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_936615 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 936615 20 :=
  (Row314Owner2815Labels.split (a:=936615) (b:=1985191) (d:=20) (Row314Owner2815Labels.split (a:=936615) (b:=3033767) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=1985191) (b:=4082343) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4082343) (b:=8276647) (d:=22) (Row314Owner2815Labels.split (a:=4082343) (b:=12470951) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=12470951) (b:=29248167) (d:=24) (Row314Owner2815LineASource.classPaid_ad_12470951 inc) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 1019815 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_1019815 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1019815 20 :=
  (Row314Owner2815Labels.split (a:=1019815) (b:=2068391) (d:=20) (Row314Owner2815Labels.split (a:=1019815) (b:=3116967) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=2068391) (b:=4165543) (d:=21) (Row314Owner2815Labels.split (a:=2068391) (b:=6262695) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=6262695) (b:=14651303) (d:=23) (Row314Owner2815Labels.split (a:=6262695) (b:=23039911) (d:=24) (Row314Owner2815LineASource.classPaid_ad_6262695 inc) (piece extra (by decide +kernel)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 1028263 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_1028263 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1028263 20 :=
  (Row314Owner2815Labels.split (a:=1028263) (b:=2076839) (d:=20) (Row314Owner2815Labels.split (a:=1028263) (b:=3125415) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=2076839) (b:=4173991) (d:=21) (piece extra (by decide +kernel)) (Row314Owner2815Labels.split (a:=4173991) (b:=8368295) (d:=22) (Row314Owner2815Labels.split (a:=4173991) (b:=12562599) (d:=23) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_ad_12562599 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num)) (by norm_num))

/-- Label `u ≡ 1040052 (mod 2^20)` of n-b17e2b58fe, paid at `price extra`. -/
theorem label_1040052 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 1040052 20 :=
  (Row314Owner2815Labels.split (a:=1040052) (b:=2088628) (d:=20) (Row314Owner2815Labels.split (a:=1040052) (b:=3137204) (d:=21) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (by norm_num)) (Row314Owner2815Labels.split (a:=2088628) (b:=4185780) (d:=21) (Row314Owner2815Labels.split (a:=2088628) (b:=6282932) (d:=22) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_ad_6282932 inc) (by norm_num)) (piece extra (by decide +kernel)) (by norm_num)) (by norm_num))

#print axioms not_keep
#print axioms piece
#print axioms label_100020
#print axioms label_1040052

end CollatzConjecture.Row314Owner2815AdaptiveLabels
