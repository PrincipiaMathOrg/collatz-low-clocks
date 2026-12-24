import Collatz.Community.Ledger.Row314Owner2815MarkedSource
import Collatz.Community.Ledger.Row314Owner2815LineASource

/-!
# Owner-2815: the 86 Keep-absent depth-22 children and the 29 whole depth-20 labels

Part lean-67902c5f6f73 (delegated item lean-380dd7f9c53a), n-95b4cc65d9.

On the owner-2815 lane `terminal u = 362313774226+1391569403904u` a `Mark` forces its owner
(`Row314Owner2815LaneReplay.used_cases`) onto the chart `25475187250+97844723712w` (nodes
87/1960/1987, never `Keep`: `Row314Owner2815MarkedSource.owner_not_keep`) or to node 2815 at
`v = 2+9u`, parent `82+288h = 62972722+241864704u` (`not_mark_of`). On each of the 86
Keep-absent children `N mod 2^22` that parent progression (modulus `2^34*3^10`) misses literal
`Keep` (`not_keep`): every Foot / Interior / Direct / Virtual gate and both residue shapes by
gcd; every Called image by gcd, except the single gates of `book729_548` and `book729_656`, where
the gate parameter is pinned mod `S/gcd` (`pin`) and the caller class `f(t)` misses `Foot` by gcd.
So these classes are unmarked and paid at `price extra` (`piece`); with the mergers and the 33
Local children (`Row314Owner2815MarkedSource`, `Row314Owner2815LineASource`) the 29 whole labels
are paid at `price extra` from `inc` alone (`label_<r>`).
-/

namespace CollatzConjecture.Row314Owner2815KeepAbsent
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314Owner2815Labels (terminal ClassPaid)
open Row314NestedSiblingRule (Mark price)
open Row314FootRank (Foot CompanionBook)
open Row314Owner2815LaneReplay (lane used_cases param87 param1960 param1987 param2815
  header87_checked header1960_checked header1987_checked header2815_checked)
open Row314CompFiveLocate (pick_spec)

/-- The modulus `241864704*2^d` of the owner progression on a depth-`d` cell. -/
def S (d : ℕ) : ℕ := 241864704*2^d

/-- The 86 Keep-absent depth-22 children `(N, 22)` of the 29 labels of n-95b4cc65d9. -/
def pieces : List (ℕ × ℕ) := [(55732,22), (1104308,22), (3201460,22), (64948,22), (1113524,22), (3210676,22), (1122228,22), (2170804,22), (3219380,22), (80551,22), (2177703,22), (3226279,22), (279092,22), (1327668,22), (2376244,22), (327604,22), (1376180,22), (3473332,22), (337319,22), (1385895,22), (3483047,22), (432820,22), (2529972,22), (3578548,22), (477095,22), (2574247,22), (1526836,22), (2575412,22), (3623988,22), (522919,22), (1571495,22), (3668647,22), (1628852,22), (2677428,22), (3726004,22), (589236,22), (2686388,22), (3734964,22), (590759,22), (1639335,22), (2687911,22), (606887,22), (1655463,22), (3752615,22), (649908,22), (1698484,22), (2747060,22), (655284,22), (2752436,22), (3801012,22), (673703,22), (1722279,22), (2770855,22), (719527,22), (1768103,22), (3865255,22), (776372,22), (2873524,22), (3922100,22), (1838772,22), (2887348,22), (3935924,22), (817831,22), (2914983,22), (3963559,22), (850356,22), (2947508,22), (3996084,22), (1938228,22), (2986804,22), (4035380,22), (894388,22), (1942964,22), (4040116,22), (1970087,22), (3018663,22), (4067239,22), (2004404,22), (3052980,22), (4101556,22), (960692,22), (2009268,22), (3057844,22), (986791,22), (2035367,22), (3083943,22)]

/-- The node-2815 owner parent of the cell `N mod 2^d` is `62972722+241864704 (N+2^d z)`. -/
def A (N : ℕ) : ℕ := 62972722+241864704*N

/-- Gate parameters `t₀ (mod S/gcd)` of the pieces met by the gate of `book729_548`. -/
def H548 : List (ℕ × ℕ × ℕ) := [(55732,22,2856712), (1104308,22,56604424), (3201460,22,164099848), (64948,22,3329104), (1113524,22,57076816), (3210676,22,164572240), (1122228,22,57522964), (2170804,22,111270676), (3219380,22,165018388), (279092,22,14305657), (1327668,22,68053369), (2376244,22,121801081), (327604,22,16792276), (1376180,22,70539988), (3473332,22,178035412), (432820,22,22185418), (2529972,22,129680842), (3578548,22,183428554), (1526836,22,78262285), (2575412,22,132009997), (3623988,22,185757709), (1628852,22,83491402), (2677428,22,137239114), (3726004,22,190986826), (589236,22,30202960), (2686388,22,137698384), (3734964,22,191446096), (649908,22,33312874), (1698484,22,87060586), (2747060,22,140808298), (655284,22,33588436), (2752436,22,141083860), (3801012,22,194831572), (776372,22,39795142), (2873524,22,147290566), (3922100,22,201038278), (1838772,22,94251442), (2887348,22,147999154), (3935924,22,201746866), (850356,22,43587400), (2947508,22,151082824), (3996084,22,204830536), (1938228,22,99349339), (2986804,22,153097051), (4035380,22,206844763), (894388,22,45844384), (1942964,22,99592096), (4040116,22,207087520), (2004404,22,102741376), (3052980,22,156489088), (4101556,22,210236800), (960692,22,49242982), (2009268,22,102990694), (3057844,22,156738406)]

/-- Gate parameters of the pieces met by the gate of `book729_656`. -/
def H656 : List (ℕ × ℕ × ℕ) := [(80551,22,688146), (2177703,22,18604050), (3226279,22,27562002), (337319,22,2881707), (1385895,22,11839659), (3483047,22,29755563), (477095,22,4075809), (2574247,22,21991713), (522919,22,4467282), (1571495,22,13425234), (3668647,22,31341138), (590759,22,5046837), (1639335,22,14004789), (2687911,22,22962741), (606887,22,5184618), (1655463,22,14142570), (3752615,22,32058474), (673703,22,5755425), (1722279,22,14713377), (2770855,22,23671329), (719527,22,6146898), (1768103,22,15104850), (3865255,22,33020754), (817831,22,6986706), (2914983,22,24902610), (3963559,22,33860562), (1970087,22,16830393), (3018663,22,25788345), (4067239,22,34746297), (986791,22,8430126), (2035367,22,17388078), (3083943,22,26346030)]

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

/-- A lane point whose node-2815 owner parent `62972722+241864704u` is outside `Keep` is
unmarked. -/
theorem not_mark_of {extra : ℕ → Prop} (u : ℕ)
    (nk : ¬Row314TwoFamilyIndependentPointed.Keep (62972722+241864704*u)) :
    ¬Mark extra (terminal u) := by
  intro marked
  obtain ⟨_,h,guard,base,five,⟨w,chosen,used,_⟩,_⟩ := id marked
  obtain ⟨i,d,v⟩ := w
  obtain ⟨_,selected,hdr,address,_⟩ := pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  change Row314CompFiveData.header i=some d at hdr
  change value d.form v=2098+2304*(h/8) at address
  change Row314CompFiveGraph.Used i v (lane u) at used
  have keep : Row314TwoFamilyIndependentPointed.Keep (82+288*h) := by
    rcases base.1 with ⟨even,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  rcases used_cases used with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
  · rw [header87_checked] at hdr
    cases Option.some.inj hdr
    have pv := param87 e
    subst pv
    change 15922+124416*(204758+786432*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact Row314Owner2815MarkedSource.owner_not_keep u keep
  · rw [header1960_checked] at hdr
    cases Option.some.inj hdr
    have pv := param1960 e
    subst pv
    change 264754+746496*(34126+131072*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact Row314Owner2815MarkedSource.owner_not_keep u keep
  · rw [header1987_checked] at hdr
    cases Option.some.inj hdr
    have pv := param1987 e
    subst pv
    change 15922+124416*(204758+786432*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=25475187250+97844723712*u := by omega
    rw [eq] at keep
    exact Row314Owner2815MarkedSource.owner_not_keep u keep
  · rw [header2815_checked] at hdr
    cases Option.some.inj hdr
    have pv := param2815 e
    subst pv
    change 9225010+26873856*(2+9*u)=2098+2304*(h/8) at address
    have eq : 82+288*h=62972722+241864704*u := by omega
    rw [eq] at keep
    exact nk keep

/-- Each Keep-absent piece is paid at the actual rank `price extra`. -/
theorem piece (extra : ℕ → Prop) {N d : ℕ} (hN : (N,d) ∈ pieces) : ClassPaid (price extra) N d :=
  Row314Owner2815Unmarked.classPaid_of_unmarked fun z => not_mark_of _ (not_keep hN z)

/-! ## The 29 whole depth-20 labels at `price extra` -/

/-- Label `u ≡ 55732 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_55732 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 55732 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_d22_2152884 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 64948 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_64948 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 64948 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_d22_2162100 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 73652 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_73652 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 73652 20 :=
  Row314Owner2815Labels.four (Row314Owner2815MarkedSource.classPaid_d22_73652 inc) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 80551 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_80551 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 80551 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_1129127 inc) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 279092 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_279092 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 279092 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_d22_3424820 inc)

/-- Label `u ≡ 327604 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_327604 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 327604 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_d22_2424756 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 337319 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_337319 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 337319 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_2434471 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 432820 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_432820 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 432820 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_1481396 (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 477095 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_477095 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 477095 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_1525671 inc) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_3622823 inc)

/-- Label `u ≡ 478260 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_478260 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 478260 20 :=
  Row314Owner2815Labels.four Row314Owner2815Labels.d22_merger_478260 (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 522919 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_522919 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 522919 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_2620071 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 580276 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_580276 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 580276 20 :=
  Row314Owner2815Labels.four Row314Owner2815Labels.d22_merger_580276 (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 589236 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_589236 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 589236 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (Row314Owner2815MarkedSource.classPaid_d22_1637812 inc) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 590759 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_590759 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 590759 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_3736487 inc)

/-- Label `u ≡ 606887 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_606887 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 606887 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_2704039 (piece extra (by decide +kernel))

/-- Label `u ≡ 649908 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_649908 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 649908 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_3795636

/-- Label `u ≡ 655284 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_655284 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 655284 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_1703860 (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 673703 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_673703 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 673703 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_3819431 inc)

/-- Label `u ≡ 719527 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_719527 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 719527 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_2816679 inc) (piece extra (by decide +kernel))

/-- Label `u ≡ 776372 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_776372 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 776372 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_1824948 (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 790196 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_790196 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 790196 20 :=
  Row314Owner2815Labels.four Row314Owner2815Labels.d22_merger_790196 (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 817831 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_817831 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 817831 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_1866407 (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 850356 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_850356 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 850356 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_1898932 (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 889652 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_889652 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 889652 20 :=
  Row314Owner2815Labels.four Row314Owner2815Labels.d22_merger_889652 (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 894388 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_894388 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 894388 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_2991540 (piece extra (by decide +kernel))

/-- Label `u ≡ 921511 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_921511 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 921511 20 :=
  Row314Owner2815Labels.four (Row314Owner2815LineASource.classPaid_d22_921511 inc) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 955828 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_955828 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 955828 20 :=
  Row314Owner2815Labels.four Row314Owner2815Labels.d22_merger_955828 (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel))

/-- Label `u ≡ 960692 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_960692 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 960692 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) Row314Owner2815Labels.d22_merger_4106420

/-- Label `u ≡ 986791 (mod 2^20)` of n-95b4cc65d9, paid at `price extra`. -/
theorem label_986791 {extra : ℕ → Prop} (inc : ∀ h, Row314BatchPointed.Extra h → extra h) :
    ClassPaid (price extra) 986791 20 :=
  Row314Owner2815Labels.four (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (piece extra (by decide +kernel)) (Row314Owner2815LineASource.classPaid_d22_4132519 inc)

#print axioms not_keep
#print axioms piece
#print axioms label_55732
#print axioms label_986791

end CollatzConjecture.Row314Owner2815KeepAbsent
