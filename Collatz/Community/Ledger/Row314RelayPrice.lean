import Collatz.Community.Ledger.Row314DirectRelays
import Collatz.Community.Ledger.Row314RelayOrigins
import Collatz.Community.Ledger.Row314RelayPermit
import Collatz.Community.Ledger.Row314BatchSiblingCircuits
import Collatz.Community.Ledger.Row314RelayCatalog
import Collatz.Community.Ledger.Row314MinimumRank
import Collatz.Ledger.GapTwoRationalRestart
import Collatz.Community.Ledger.Row314SignBudget

namespace CollatzConjecture.Row314RelayPrice
open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Inv Valid Active Link)
open Row314CommonRank (Below parent Guard)
open Row314RepriceLower (DirectImages)
open Row314CommonSparse (cost Paid Moved)
open Row314DirectRelays (Relay Survives)
open Row314RelayCatalog (On38 On39 Left39)
open Row314RelayOrigins (origin selected Shape)
open Row314GraphModularAvoid (In)
open Row314CycleBlock (Match labels)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open Row314CostedPointed (terminal)
open Row314OwnTwoLift (OwnOne)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor Middle)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Discounted Residual stock residual_iff Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 8192

variable {b x y d h g n : ℕ} {P : ℕ → Prop}

theorem direct_stock (img : DirectImages b) : stock b=2^30*b := by
  have one := Row314DirectRank.one img
  have live : Live b := by
    obtain ⟨k,eq,ev⟩ : ∃ k, b=parent k ∧ k%2=0 := ⟨b/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have eq : stock b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  rw [eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one (Row314CarrySixShield.direct img)]
  <;> rfl

theorem owner_stock (gd : Guard h) (res : Residual h) (five : h%8=7) :
    (Floor LowDonors (parent h) ∧ stock (parent h)=parent h) ∨
    (¬Floor LowDonors (parent h) ∧ Middle (parent h) ∧ stock (parent h)=2^65*parent h) := by
  classical
  have keep : Keep (parent h) := by
    rcases res.1 with ⟨one,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  have phase : parent h % 2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have eq : stock (parent h)=fee (parent h)*parent h :=
    ThreeRow314Price.at_open314 (live_of_guard gd) (by omega)
  rw [fee,Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega)] at eq
  by_cases fl : Floor LowDonors (parent h)
  · rw [Row314StratifiedPrice.at_floor _ phase nr keep fl,one_mul] at eq
    exact .inl ⟨fl,eq⟩
  have md := ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep).resolve_left fl
  rw [Row314StratifiedPrice.price,if_pos ⟨phase,nr⟩,if_neg (not_not_intro keep),
    if_neg fl,if_pos md] at eq
  exact .inr ⟨fl,md,eq⟩

private abbrev center : Form := ⟨17363895465106,12524124635136⟩
private abbrev firstGate : Form := ⟨9767191199122,7044820107264⟩
private abbrev lastGate : Form := ⟨2170486933138,1565515579392⟩

/-- Three ordinary meetings at a common input. The two gates may have
different selectors in the original discount certificate. -/
theorem splice (i : Inv P) (k : ℕ) (a : Q P (value firstGate k)) (z : Q P (value lastGate k)) :
    Q P (value center k) := by
  have l := labels i (show Match center firstGate 34 30 by decide +kernel) k
  have m := labels i (show Match (upper firstGate) lastGate 30 31 by decide +kernel) k
  have r := labels i (show Match (upper center) (upper lastGate) 34 31 by decide +kernel) k
  rw [upper_value firstGate k (by decide +kernel)] at m
  rw [upper_value center k (by decide +kernel),upper_value lastGate k (by decide +kernel)] at r
  exact l.trans (a.trans (m.trans (z.trans r.symm)))

theorem coowner (i : Inv P) (l : Below old P b) (price : old b=b)
    (gd : Guard h) (res : Residual h) (five : h%8=7)
    (tx : terminal h x) (ty : terminal h y) (ex : 16*x+2=9*b) (ey : 8*y+2=b)
    (big : 11101833147538 ≤ b) (r : b%12524124635136=4839770829970)
    (budget : 8*stock (parent h) ≤ 2^30*(b-2)) : Q P b := by
  classical
  obtain ⟨k,e⟩ : ∃ k, b=17363895465106+12524124635136*k :=
    ⟨b/12524124635136-1,by omega⟩
  have pay (z : ℕ) (used : terminal h z) (own : OwnOne z) (small : z < b)
      (room : b ≤ 8*z+2) : Q P z := by
    have bound : stock (parent h) ≤ stock z := by
      have expensive : 2^30*z ≤ stock z := oneLower z own.1
      omega
    have hit : Discounted z := ⟨own,h,gd,res,five,used,bound⟩
    have q : old z=z := Row314CostlyTerminalLift.at_discount hit
    have one := own.1
    exact l z (by omega) (by omega) (by omega)
  have a := pay x tx (by unfold OwnOne;constructor <;> omega) (by omega) (by omega)
  have z := pay y ty (by unfold OwnOne;constructor <;> omega) (by omega) (by omega)
  have hx : x=value firstGate k := by simp only [value,firstGate];omega
  have hy : y=value lastGate k := by simp only [value,lastGate];omega
  rw [hx] at a
  rw [hy] at z
  rw [e]
  exact splice i k a z

theorem narrow39 {k : ℕ} (yes : On39 k) (no : ¬Row314RelayPermit.Schedule k) :
    Left39 k := by
  rcases yes with a|a|a|a|a|a|a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr a)
  · exfalso
    apply no
    have e : k=value ⟨803756,1048576⟩ (k/1048576) := by change k=803756+1048576*(k/1048576);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase0 (k/1048576))
  · exfalso
    apply no
    have e : k=value ⟨325464,1048576⟩ (k/1048576) := by change k=325464+1048576*(k/1048576);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase1 (k/1048576))
  · exfalso
    apply no
    have e : k=value ⟨1003288,2097152⟩ (k/2097152) := by change k=1003288+2097152*(k/2097152);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase2 (k/2097152))
  · exfalso
    apply no
    have e : k=value ⟨5930115,8388608⟩ (k/8388608) := by change k=5930115+8388608*(k/8388608);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase3 (k/8388608))
  · exfalso
    apply no
    have e : k=value ⟨8185608,8388608⟩ (k/8388608) := by change k=8185608+8388608*(k/8388608);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase4 (k/8388608))
  · exfalso
    apply no
    have e : k=value ⟨4596511,8388608⟩ (k/8388608) := by change k=4596511+8388608*(k/8388608);omega
    exact Eq.mpr (congrArg Row314RelayPermit.Schedule e) (.phase5 (k/8388608))

/-- Each alternative includes the input of the original owner. The first
requires the middle price and exclusion from the floor. The second
requires the floor. Neither alternative asserts the existence of a failure. -/
def Exception (h b : ℕ) : Prop :=
  (¬Floor LowDonors (parent h) ∧ Middle (parent h) ∧ stock (parent h)=2^65*parent h ∧
    ∃ k, parent h=4540978+5971968*k ∧ b=175530446532261010+230844665274826752*k ∧ On38 k) ∨
  (Floor LowDonors (parent h) ∧ stock (parent h)=parent h ∧
    ∃ k, parent h=3640114+8957952*k ∧ b=549639192458386+1352605460594688*k ∧
      Left39 k)

def Escape (b : ℕ) : Prop :=
  old b=b ∧ Discounted b ∧ ∃ h, Guard h ∧ Residual h ∧ h%8=7 ∧ terminal h b ∧
      stock (parent h) ≤ stock b ∧ Exception h b

theorem address {z : Row314EnvelopeLocate.Contact} {k : ℕ}
    (five : h%8=7) (picked : Row314CompFiveLocate.pick (h/8)=some z)
    (used : Row314CompFiveGraph.Used z.index z.parameter b)
    (hit : In origin b) (ph : parent h=3640114+8957952*k)
    (line : b=549639192458386+1352605460594688*k) :
    z.index=2359 ∧ z.parameter=k := by
  obtain ⟨_,p,hdr,eq,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [picked] at p
  cases Option.some.inj p
  obtain ⟨⟨f,ok,e⟩,_⟩ := Row314RelayOrigins.physical used hdr hit
  have phys : value z.claim.form z.parameter=parent h := eq.trans (by unfold parent;omega)
  rcases ok.2 with banned|⟨_,_,rfl⟩|⟨yes,_,rfl⟩|⟨a,s,_⟩
  · exact (Row314RelayOrigins.pick_safe _ picked (0,1)
      (by simp [Row314RelayOrigins.bad,banned]) (by simp [In];omega)).elim
  · simp only [value] at e
    omega
  · simp only [value] at e
    exact ⟨yes,by omega⟩
  have impossible : 274877906944*parent h+2 ≤ b := by
    rw [←phys,←e]
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    have o := Nat.mul_le_mul_right z.parameter s
    omega
  omega

theorem denied {z : Row314EnvelopeLocate.Contact} {k : ℕ}
    (i : Inv P) (l : Below old P b) (bad : ¬Q P b) (cash : old b=b)
    (gd : Guard h) (res : Residual h) (five : h%8=7)
    (picked : Row314CompFiveLocate.pick (h/8)=some z)
    (used : Row314CompFiveGraph.Used z.index z.parameter b)
    (hit : In origin b) (ph : parent h=3640114+8957952*k)
    (line : b=549639192458386+1352605460594688*k)
    (fl : Floor LowDonors (parent h)) : ¬Row314RelayPermit.Schedule k := by
  intro schedule
  obtain ⟨zi,zu⟩ := address five picked used hit ph line
  have atOwner : Row314NestedSiblingRule.Owner Extra 2359 z.claim h k := by
    refine ⟨gd,res,five,?_⟩
    rw [picked,←zi,←zu] <;> rfl
  subst b
  exact bad (Row314RelayPermit.paid39 i atOwner fl schedule cash l)

/-- Sixteen outer progressions cover every possible selected charge
on the common line. Keeping extra options here is harmless. -/
def menu : List Form := [
  ⟨1843868261967551673490,22692953975176569028608⟩,
  ⟨1583333581205431006354,3782158995862761504768⟩,
  ⟨7146763125621499460990098,198517961374844625862262784⟩,
  ⟨119946339350261937298,265933054396600418304⟩,
  ⟨11079688791664913489736850,13071141489701703760478208⟩,
  ⟨313455787543771624594,945539748965690376192⟩,
  ⟨549639192458386,1352605460594688⟩,
  ⟨175530446532261010,230844665274826752⟩,
  ⟨11738503660669383826,16620815899787526144⟩,
  ⟨786225662026616812690,8509857740691213385728⟩,
  ⟨586820782740108096658,945539748965690376192⟩,
  ⟨1949210577940625110162,7564317991725523009536⟩,
  ⟨3622844908923687941266,8509857740691213385728⟩,
  ⟨5731369573803386614930,7564317991725523009536⟩,
  ⟨6459464155820759069842,8509857740691213385728⟩,
  ⟨4713974302369599259292818,5514387815967906273951744⟩]

theorem menu_test {x f : Form} (mem : f ∈ Row314RelayOrigins.options x) :
    f.slope%12524124635136=0 → f ∈ menu := by
  unfold Row314RelayOrigins.options at mem
  split_ifs at mem <;> first
    | (exact (List.not_mem_nil mem).elim)
    | (rw [List.mem_singleton.mp mem]; decide +kernel)

def Possible (b : ℕ) := ∃ f ∈ menu, ∃ k, b=value f k

theorem support (hit : In origin b) (term : terminal h b) : Possible b := by
  obtain ⟨z,picked,used,_⟩ := term
  obtain ⟨_,p,hdr,_,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [picked] at p
  cases Option.some.inj p
  obtain ⟨⟨f,ok,e⟩,_⟩ := Row314RelayOrigins.physical used hdr hit
  refine ⟨f,menu_test ok.1 ?_,z.parameter,e.symm⟩
  rcases ok.2 with banned|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,_,s⟩
  · exact (Row314RelayOrigins.pick_safe _ picked (0,1)
      (by simp [Row314RelayOrigins.bad,banned]) (by simp [In];omega)).elim
  · decide +kernel
  · decide +kernel
  exact s

theorem nominal (img : DirectImages b) (hit : In origin b) (off : ¬Possible b) : old b=L*b := by
  apply Row314DirectRank.ordinary img
  rintro ⟨_,h,_,_,_,term,_⟩
  exact off (support hit term)

abbrev ray43 : Row314GraphModularAvoid.Ray := (1517127820522642,760840571584512)

theorem blocked43 (t : ℕ) : ¬Possible (1517127820522642+760840571584512*t) := by
  have audit : menu.all (fun f => Row314GraphModularAvoid.disjoint f.constant f.slope ray43)=true :=
    by decide +kernel
  rintro ⟨f,mem,k,eq⟩
  have no := Row314GraphModularAvoid.disjoint_sound (List.all_eq_true.mp audit f mem) k
  have hit : In ray43 (1517127820522642+760840571584512*t) := by
    simp only [In,ray43]
    omega
  rw [eq] at hit
  exact no hit

theorem price43 (t : ℕ) :
    old (1517127820522642+760840571584512*t)=L*(1517127820522642+760840571584512*t) :=
  nominal (.ray43 t) (by simp only [In,origin];omega) (blocked43 t)

theorem true43 (t : ℕ) : Relay (1517127820522642+760840571584512*t) 786431 :=
  .r43 t (price43 t)

theorem marked (i : Inv P) (l : Below old P b) (bad : ¬Q P b)
    (img : DirectImages b) (big : 11101833147538 ≤ b)
    (hit : In origin b) (mark : Discounted b) : Escape b := by
  classical
  have price : old b=b := Row314CostlyTerminalLift.at_discount mark
  refine ⟨price,mark,?_⟩
  obtain ⟨_,h,gd,res,five,term,limit⟩ := mark
  refine ⟨h,gd,res,five,term,limit,?_⟩
  obtain ⟨z,pickZ,used,cap⟩ := term
  obtain ⟨s,x,y,ux,uy,ex,ey⟩ := selected pickZ used hit
  have e : 2098+2304*(h/8)=parent h := by unfold parent;omega
  rw [e] at s
  have tx : terminal h x := ⟨z,pickZ,ux,(show x≤b by omega).trans cap⟩
  have ty : terminal h y := ⟨z,pickZ,uy,(show y≤b by omega).trans cap⟩
  have stop := coowner i l price gd res five tx ty ex ey big
  have owners := owner_stock gd res five
  rcases s with ⟨bound,r⟩|⟨k,eh,eb⟩|⟨k,eh,eb⟩
  · have up : stock (parent h) ≤ 2^65*parent h := Row314BatchSiblingCircuits.fiveUpper gd ((residual_iff h).mp res).1 five
    exact (bad (stop r (by omega))).elim
  · rcases owners with ⟨_,cheap⟩|⟨no,md,charge⟩
    · exact (bad (stop (by omega) (by omega))).elim
    have m := md
    rw [eh] at m
    exact .inl ⟨no,md,charge,k,eh,eb,Row314RelayCatalog.middle m⟩
  · rcases owners with ⟨fl,cheap⟩|⟨_,_,charge⟩
    · have f := fl
      rw [eh] at f
      have no := denied i l bad price gd res five pickZ used hit eh eb fl
      exact .inr ⟨fl,cheap,k,eh,eb,narrow39 (Row314RelayCatalog.floor_cases f) no⟩
    change stock (parent h) ≤ stock b at limit
    rw [direct_stock img,charge] at limit
    omega

def Band (b : ℕ) : Prop :=
  (∃ t, b=11101833147538+9393093476352*t) ∨ (∃ t, b=14232864306322+9393093476352*t)

theorem split_price (i : Inv P) (l : Below old P b) (bad : ¬Q P b) (band : Band b) :
    Relay b 92056 ∨ Escape b := by
  classical
  rcases band with ⟨t,rfl⟩|⟨t,rfl⟩
  · have hit : DirectImages (11101833147538+9393093476352*t) := .ray38 t
    by_cases m : Discounted (11101833147538+9393093476352*t)
    · exact .inr (marked i l bad hit (by omega) (by simp only [In,origin];omega) m)
    exact .inl (.r38 t (Row314DirectRank.ordinary hit m))
  have hit : DirectImages (14232864306322+9393093476352*t) := .ray39 t
  by_cases m : Discounted (14232864306322+9393093476352*t)
  · exact .inr (marked i l bad hit (by omega) (by simp only [In,origin];omega) m)
  exact .inl (.r39 t (Row314DirectRank.ordinary hit m))

theorem residual (u : Escape b) :
    (∃ k, b=175530446532261010+230844665274826752*k ∧ On38 k) ∨
    (∃ k, b=549639192458386+1352605460594688*k ∧ Left39 k) := by
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := u
  rcases s with ⟨_,_,_,k,_,e⟩|⟨_,_,k,_,e⟩
  · exact .inl ⟨k,e⟩
  exact .inr ⟨k,e⟩

theorem actual (a : Active cost b) (band : Band b) : Escape b := by
  obtain ⟨_,P,i,l,bad⟩ := a
  have protectedB : b%144≠10 := by rcases band with ⟨t,rfl⟩|⟨t,rfl⟩ <;> omega
  have prior := Row314CommonSparse.earlier (Row314CommonSparse.protected_at protectedB) l
  exact (split_price i prior bad band).resolve_left (fun r => bad (Row314DirectRelays.paid r P i l))

theorem kept38 (t : ℕ) (a : Active cost (11101833147538+9393093476352*t)) :
    t%24576=18686 ∧ Escape (11101833147538+9393093476352*t) := by
  have e := actual a (.inl ⟨t,rfl⟩)
  exact ⟨by rcases residual e with ⟨k,h,_⟩|⟨k,h,_⟩ <;> omega,e⟩

theorem kept39 (t : ℕ) (a : Active cost (14232864306322+9393093476352*t)) :
    t%144=57 ∧ Escape (14232864306322+9393093476352*t) := by
  have e := actual a (.inr ⟨t,rfl⟩)
  exact ⟨by rcases residual e with ⟨k,h,_⟩|⟨k,h,_⟩ <;> omega,e⟩

theorem paid43 (t : ℕ) : Paid (1517127820522642+760840571584512*t) :=
  Row314DirectRelays.paid (true43 t)

/-- In the old order, a failure outside the two explicit exceptional
owner schedules must produce a much smaller genuinely moved comparison. -/
theorem moved (a : Active old b) (band : Band b) (no : ¬Escape b) :
    ∃! d, Link old b cost d ∧ Moved d ∧ 92056*d < 1729*b := by
  have w := a
  obtain ⟨_,P,i,l,bad⟩ := w
  exact Row314DirectRelays.first ((split_price i l bad band).resolve_right no) a

def Remaining (b : ℕ) : Prop :=
  Survives b ∧ (Band b → Escape b) ∧
    (∀ t, b=1517127820522642+760840571584512*t → False) ∧
    (∀ t, b=11101833147538+9393093476352*t → t%24576=18686) ∧
    (∀ t, b=14232864306322+9393093476352*t → t%144=57)

theorem remaining (a : Active cost b) : Remaining b := by
  refine ⟨Row314DirectRelays.survives a,actual a,?_,?_,?_⟩
  · rintro t rfl
    obtain ⟨_,P,i,l,bad⟩ := a
    exact bad (paid43 t P i l)
  · rintro t rfl
    exact (kept38 t a).1
  · rintro t rfl
    exact (kept39 t a).1

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ b, Valid b → Remaining b → Below cost ReachesOne b → Q ReachesOne b := by
  rw [Row314DirectRelays.open_steps_iff]
  refine ⟨fun h d v e => h d v e.1,?_⟩
  intro h d v _ l
  by_contra no
  exact no (h d v (remaining ⟨v,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
    l,no⟩) l)

#print axioms direct_stock
#print axioms owner_stock
#print axioms splice
#print axioms coowner
#print axioms address
#print axioms denied
#print axioms menu_test
#print axioms support
#print axioms nominal
#print axioms blocked43
#print axioms price43
#print axioms true43
#print axioms narrow39
#print axioms marked
#print axioms split_price
#print axioms actual
#print axioms kept38
#print axioms kept39
#print axioms paid43
#print axioms moved
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayPrice

namespace CollatzConjecture.Row314RelayWindow
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv Link Active Valid)
open Row314CommonRank (Below parent)
open Row314UnitContacts (Near fits room)
open Row314CycleBlock (Match labels)
open ThreeHeightSixGateCertificates (Form value upper)
open Row314FloorTable (sub subst_value)
open Row314RelayPermit (Access focus g3 g16 g22 g25 gate3 gate16 gate22 gate25)
open Row314RelayPrice (Band Escape)
open Row314RelayCatalog (Left39)
open Row314RelayOrigins (origin)
open Row314GraphModularAvoid (In)
open Row314MixedRank (W S Fast)
open Row314CommonSparse (cost)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 95000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {k b g d t : ℕ}

def Clearance (k : ℕ) : Prop :=
  ∀ P, Below old P (value focus k) → Access P k

private theorem endAt (i : Inv P) (p : Form) (t : ℕ) (x y : Form) (j : ℕ)
    (ok : Match (sub x p) y j 0) :
    P (value x (value p t)) ↔ P (value y t) := by
  have h := labels i ok t
  rw [subst_value] at h
  exact h

/-- Retain the exact two labels. Later valuation tests need their identity. -/
def Located (b x y : ℕ) : Prop :=
  Row314UnitContacts.Room b 1530808 x ∧ Row314UnitContacts.Room b 1530808 y ∧
    ∀ P, Row314CriticalTransfer.Inv P → Below old P b → (Q P b ↔ (P x ↔ P y))

theorem Located.near {x y : ℕ} (h : Located b x y) : Near b 1530808 := ⟨x,y,h⟩

private theorem bounds (p x y : Form) (l : fits (sub focus p) x 1530808)
    (r : fits (sub focus p) y 1530808) (t : ℕ)
    (eq : ∀ P, Row314CriticalTransfer.Inv P → Access P (value p t) →
      (P (value focus (value p t)) ↔ P (value x t)) ∧
      (P (value (upper focus) (value p t)) ↔ P (value y t)))
    (a : Clearance (value p t)) : Located (value focus (value p t)) (value x t) (value y t) := by
  have rx := room l t
  have ry := room r t
  rw [subst_value] at rx ry
  refine ⟨rx,ry,?_⟩
  intro P i low
  obtain ⟨left,right⟩ := eq P i (a P low)
  rw [upper_value focus _ (by decide +kernel)] at right
  exact iff_congr left right

theorem arm0 (t : ℕ) (a : Clearance (value ⟨29084,32768⟩ t)) :
    Located (value focus (value ⟨29084,32768⟩ t))
      (value ⟨250680401792,282429536481⟩ t) (value ⟨20305112545148,22876792454961⟩ t) := by
  refine bounds ⟨29084,32768⟩ ⟨250680401792,282429536481⟩ ⟨20305112545148,22876792454961⟩
    (by decide +kernel) (by decide +kernel) t ?_ a
  intro P i buy
  constructor
  · exact (Row314RelayPermit.move i ⟨29084,32768⟩ t focus g25 51 47 (by decide +kernel)).trans
      ((buy gate25).trans (endAt i ⟨29084,32768⟩ t (upper g25) ⟨250680401792,282429536481⟩ 47 (by decide +kernel)))
  · have step1 := (Row314RelayPermit.move i ⟨29084,32768⟩ t (upper focus) (upper g22)
      51 48 (by decide +kernel)).trans (buy gate22).symm
    have step2 := (Row314RelayPermit.move i ⟨29084,32768⟩ t g22 (upper g3)
      48 36 (by decide +kernel)).trans (buy gate3).symm
    exact (step1.trans step2).trans
      (endAt i ⟨29084,32768⟩ t g3 ⟨20305112545148,22876792454961⟩ 36 (by decide +kernel))

theorem arm1 (t : ℕ) (a : Clearance (value ⟨1009670,2097152⟩ t)) :
    Located (value focus (value ⟨1009670,2097152⟩ t))
      (value ⟨33041983128722,68630377364883⟩ t) (value ⟨892133544475414,1853020188851841⟩ t) := by
  refine bounds ⟨1009670,2097152⟩ ⟨33041983128722,68630377364883⟩ ⟨892133544475414,1853020188851841⟩
    (by decide +kernel) (by decide +kernel) t ?_ a
  intro P i buy
  constructor
  · exact (Row314RelayPermit.move i ⟨1009670,2097152⟩ t focus g25 57 53 (by decide +kernel)).trans
      ((buy gate25).trans (endAt i ⟨1009670,2097152⟩ t (upper g25) ⟨33041983128722,68630377364883⟩ 53 (by decide +kernel)))
  · have step1 := (Row314RelayPermit.move i ⟨1009670,2097152⟩ t (upper focus) (upper g22)
      57 54 (by decide +kernel)).trans (buy gate22).symm
    have step2 := (Row314RelayPermit.move i ⟨1009670,2097152⟩ t g22 (upper g3)
      54 42 (by decide +kernel)).trans (buy gate3).symm
    have last := (Row314RelayPermit.move i ⟨1009670,2097152⟩ t g3 (upper g16)
      42 56 (by decide +kernel)).trans (buy gate16).symm
    exact ((step1.trans step2).trans last).trans
      (endAt i ⟨1009670,2097152⟩ t g16 ⟨892133544475414,1853020188851841⟩ 56 (by decide +kernel))

theorem arm2 (t : ℕ) (a : Clearance (value ⟨2119142,8388608⟩ t)) :
    Located (value focus (value ⟨2119142,8388608⟩ t))
      (value ⟨156037555616285,617673396283947⟩ t) (value ⟨1404338000546527,5559060566555523⟩ t) := by
  refine bounds ⟨2119142,8388608⟩ ⟨156037555616285,617673396283947⟩ ⟨1404338000546527,5559060566555523⟩
    (by decide +kernel) (by decide +kernel) t ?_ a
  intro P i buy
  constructor
  · exact (Row314RelayPermit.move i ⟨2119142,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans
      ((buy gate25).trans (endAt i ⟨2119142,8388608⟩ t (upper g25) ⟨156037555616285,617673396283947⟩ 55 (by decide +kernel)))
  · have step1 := (Row314RelayPermit.move i ⟨2119142,8388608⟩ t (upper focus) (upper g22)
      59 56 (by decide +kernel)).trans (buy gate22).symm
    have step2 := (Row314RelayPermit.move i ⟨2119142,8388608⟩ t g22 (upper g3)
      56 44 (by decide +kernel)).trans (buy gate3).symm
    exact (step1.trans step2).trans
      (endAt i ⟨2119142,8388608⟩ t g3 ⟨1404338000546527,5559060566555523⟩ 44 (by decide +kernel))

theorem low39 (r : Left39 k) (a : Clearance k) : Near (value focus k) 1530808 := by
  rcases r with r|r|r
  · have eq : k=value ⟨29084,32768⟩ (k/32768) := by change k=29084+32768*(k/32768);omega
    rw [eq] at a ⊢
    exact (arm0 _ a).near
  · have eq : k=value ⟨1009670,2097152⟩ (k/2097152) := by change k=1009670+2097152*(k/2097152);omega
    rw [eq] at a ⊢
    exact (arm1 _ a).near
  · have eq : k=value ⟨2119142,8388608⟩ (k/8388608) := by change k=2119142+8388608*(k/8388608);omega
    rw [eq] at a ⊢
    exact (arm2 _ a).near

theorem low38 (k : ℕ) : Near (175530446532261010+230844665274826752*k) 72 :=
  Row314UnitContacts.connect ⟨175530446532261010,230844665274826752⟩ 45 72
    ⟨2437922868503623,3206175906594816⟩ 42 ⟨34790265480595,45753584909922⟩ 1
    (by decide +kernel) k

def Side38 (b : ℕ) := ∃ k, b=175530446532261010+230844665274826752*k

theorem affordable (e : Escape b) : (Side38 b ∧ Near b 72) ∨
    (¬Side38 b ∧ ∃ k, b=value focus k ∧ Left39 k ∧ Clearance k) := by
  obtain ⟨cash,_,h,gd,res,five,term,_,s⟩ := e
  rcases s with ⟨_,_,_,k,_,eq,_⟩|⟨fl,_,k,ph,eq,yes⟩
  · exact .inl ⟨⟨k,eq⟩,by rw [eq]; exact low38 k⟩
  refine .inr ⟨?_,?_⟩
  · rintro ⟨u,hb⟩
    omega
  obtain ⟨z,picked,used,_⟩ := term
  have hit : In origin b := by simp only [In,origin];omega
  obtain ⟨zi,zu⟩ := Row314RelayPrice.address five picked used hit ph eq
  have atOwner : Row314NestedSiblingRule.Owner Extra 2359 z.claim h k := by
    refine ⟨gd,res,five,?_⟩
    rw [picked,←zi,←zu] <;> rfl
  refine ⟨k,eq,yes,?_⟩
  subst b
  exact fun _ l => Row314RelayPermit.admitted atOwner fl cash l

theorem discounted (e : Escape b) :
    (Side38 b ∧ Near b 72) ∨ (¬Side38 b ∧ Near b 1530808) := by
  rcases affordable e with x|⟨n,k,rfl,s,l⟩
  · exact .inl x
  exact .inr ⟨n,low39 s l⟩

/-- This alternative only requires an original failure. No assumption on
the phase, price, selected sponsor, or the new price of a sparse partner. -/
theorem bound (a : Active old b) (r : Band b) :
    Near b 92056 ∨ (old b=b ∧ Side38 b ∧ Near b 72) ∨
    (old b=b ∧ ¬Side38 b ∧ Near b 1530808) := by
  obtain ⟨_,P,i,l,bad⟩ := a
  rcases Row314RelayPrice.split_price i l bad r with c|e
  · exact .inl (Row314DirectRelays.data c).2.2.2
  rcases discounted e with x|x
  · exact .inr (.inl ⟨e.1,x⟩)
  exact .inr (.inr ⟨e.1,x⟩)

/-- The sparse term is priced by W itself. This works even when the
original buyer has the terminal price b rather than L*b. -/
theorem limit (w : Near b g) (z : Link old b W d) : g*d < 1729*b := by
  obtain ⟨_,dc,_⟩ := Row314MixedRank.active z.flip.active
  obtain ⟨P,i,h,l,no⟩ := z.separated
  obtain ⟨x,y,⟨xp,_,u⟩,⟨yp,_,v⟩,eq⟩ := w
  by_contra! ge
  have atRoom (a : ℕ) (ap : 0 < a) (lt : g*a < b) : P a ↔ P 1 := by
    apply Row314MixedRank.interval i l ap
    rw [dc]
    by_contra! high
    have ordered := ge.trans (Nat.mul_le_mul_left g high.le)
    rw [mul_left_comm g] at ordered
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt (by decide : (0:ℕ)<1729))) ordered
  exact no ((eq _ i h).mpr ((atRoom x xp u).trans (atRoom y yp v).symm))

theorem exact39 (t : ℕ) (a : Active old (14232864306322+9393093476352*t)) :
    ∃! d, Link old (14232864306322+9393093476352*t) W d ∧ S d ∧ ¬Fast d ∧
      92056*d < 1729*(14232864306322+9393093476352*t) ∧
      (old (14232864306322+9393093476352*t)=14232864306322+9393093476352*t →
        1530808*d < 1729*(14232864306322+9393093476352*t)) := by
  obtain ⟨d,z,u⟩ := Row314CriticalTransfer.exists_link a Row314MixedRank.distinct
  obtain ⟨s,_,slow⟩ := Row314MixedRank.active z.flip.active
  refine ⟨d,⟨z,s,slow,?_⟩,fun y h => u y h.1⟩
  obtain ⟨_,P,i,l,bad⟩ := a
  rcases Row314RelayPrice.split_price i l bad (.inr ⟨t,rfl⟩) with r|e
  · obtain ⟨_,_,cash,w⟩ := Row314DirectRelays.data r
    refine ⟨limit w z,fun q => ?_⟩
    exact (Row314CriticalOriginal.cannot_mix
      (x:=14232864306322+9393093476352*t) (by omega) (q.symm.trans cash)).elim
  rcases discounted e with ⟨⟨k,h⟩,_⟩|⟨_,w⟩
  · omega
  have le := limit w z
  exact ⟨by omega,fun _ => le⟩

theorem exact38 (t : ℕ) (a : Active old (11101833147538+9393093476352*t)) :
    ∃! d, Link old (11101833147538+9393093476352*t) W d ∧ S d ∧ ¬Fast d ∧
      72*d < 1729*(11101833147538+9393093476352*t) ∧
      (¬Side38 (11101833147538+9393093476352*t) →
        92056*d < 1729*(11101833147538+9393093476352*t)) := by
  obtain ⟨d,z,u⟩ := Row314CriticalTransfer.exists_link a Row314MixedRank.distinct
  obtain ⟨s,_,slow⟩ := Row314MixedRank.active z.flip.active
  refine ⟨d,⟨z,s,slow,?_⟩,fun y h => u y h.1⟩
  rcases bound a (.inl ⟨t,rfl⟩) with w|⟨_,h,w⟩|⟨_,_,w⟩
  · have q := limit w z
    exact ⟨by omega,fun _ => q⟩
  · exact ⟨limit w z,fun no => (no h).elim⟩
  have q := limit w z
  exact ⟨by omega,fun _ => by omega⟩

#print axioms Located.near
#print axioms affordable
#print axioms arm0
#print axioms arm1
#print axioms arm2
#print axioms low39
#print axioms low38
#print axioms discounted
#print axioms bound
#print axioms limit
#print axioms exact39
#print axioms exact38
end CollatzConjecture.Row314RelayWindow

namespace CollatzConjecture.Row314RelayDrift
open Function
open Row314CriticalTransfer (Inv Active)
open Row314CriticalOriginal (old lp)
open Row314CommonRank (Below parent)
open Row314PositiveFloor (Pool line)
open ThreeLowPairRank (Q)
set_option exponentiation.threshold 8192
set_option maxHeartbeats 18000000
set_option maxRecDepth 55000

variable {P : ℕ → Prop} {x y b R g D A j m p z : ℕ}

def Entry (D A j m : ℕ) : Prop :=
  D%2=1 ∧ (shortcutRationalNumeratorStep (D:ℤ))^[j] (A:ℤ)=D ∧
    3^shortcutRationalOddCount D j A = D*m

instance (D A j m : ℕ) : Decidable (Entry D A j m) := by
  unfold Entry
  infer_instance

/-- A rational orbit reaches 1. The same clock on the integer lift leaves
an integral multiple of the translated input above 1. -/
theorem enter (e : Entry D A j m) (eq : D*x=A+2^j*z) :
    shortcutStep^[j] x=1+m*z := by
  obtain ⟨d,r,h⟩ := e
  have od : (D:ℤ)%2=1 := by omega
  have lift : (D:ℤ)*(x:ℤ)=A+2^j*(z:ℤ) := by exact_mod_cast eq
  have scale : (3:ℤ)^shortcutRationalOddCount D j A=(D:ℤ)*m := by exact_mod_cast h
  have goal : (D:ℤ)*(shortcutStep^[j] x:ℤ)=(D:ℤ)*(1+(m:ℤ)*z) := by
    rw [←shortcutRationalNumeratorIterate_mul_nat od,lift,
      shortcutRationalNumeratorIterate_add_pow,r,scale]
    ring
  exact_mod_cast mul_left_cancel₀ (show (D:ℤ)≠0 by omega) goal

theorem even_lift (i : Inv P) (n u : ℕ) : P (2^n*u) ↔ P u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Nat.mul_assoc]
    refine (i _).trans ?_
    have h : shortcutStep (2*(2^n*u))=2^n*u := by
      rw [shortcutStep,if_pos (show Even (2*(2^n*u)) by rw [Nat.even_iff];omega)]
      omega
    rw [h]
    exact ih

theorem turn (i : Inv P) (u : ℕ) : P (1+4*u) ↔ P (1+3*u) := by
  have h : shortcutStep (1+4*u)=2*(1+3*u) := by
    rw [shortcutStep,if_neg (show ¬Even (1+4*u) by rw [Nat.even_iff];omega)]
    omega
  refine (i _).trans ?_
  rw [h]
  simpa using even_lift i 1 (1+3*u)

theorem repeat_turn (i : Inv P) (p u : ℕ) : P (1+2^(2*p)*u) ↔ P (1+3^p*u) := by
  induction p generalizing u with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,pow_add,pow_succ (3:ℕ) p]
    have l : 2^(2*p)*2^2*u=4*(2^(2*p)*u) := by ring
    rw [l]
    refine (turn i _).trans ?_
    rw [mul_left_comm 3, Nat.mul_assoc (3^p)]
    exact ih (3*u)

def Budget (g j m p : ℕ) : Prop :=
  0 < m ∧ 2^1030*(3^p*m) ≤ g*2^(j+2*p)

instance (g j m p : ℕ) : Decidable (Budget g j m p) := by
  unfold Budget
  infer_instance

theorem enough (ok : Budget g j m p) (zp : 0<z) (cash : g*(2^(j+2*p)*z) ≤ R) :
    2^1029*(1+3^p*(m*z)) ≤ R ∧ 2^1029*z ≤ R := by
  obtain ⟨mp,h⟩ := ok
  have v := Nat.mul_le_mul_right z h
  rw [Nat.mul_assoc (2^1030),Nat.mul_assoc (3^p),Nat.mul_assoc g] at v
  have q : 0<3^p*(m*z) := by positivity
  have w : z≤3^p*(m*z) :=
    (Nat.le_mul_of_pos_left z mp).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have two : 2^1030*(3^p*(m*z))=2^1029*(2*(3^p*(m*z))) := by
    rw [←Nat.mul_assoc (2^1029),←pow_succ]
  rw [two] at v
  exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans (v.trans cash),
    (Nat.mul_le_mul_left _ (by omega)).trans (v.trans cash)⟩

/-- No fixed-clock equality between x and y is required. The two labels
can use different low iterates bought at the very same original price. -/
theorem pair (i : Inv P) (l : Pool P R) (e : Entry D A j m)
    (ok : Budget g j m p) (eq : D*x=A+y) (yp : 0<y) (cash : g*y≤R)
    (hit : 2^(j+2*p) ∣ y) : P x ↔ P y := by
  obtain ⟨z,rfl⟩ := hit
  have zp : 0<z := Nat.pos_of_ne_zero (by intro r;rw [r,mul_zero] at yp;omega)
  obtain ⟨xlow,ylow⟩ := enough ok zp cash
  rw [pow_add,Nat.mul_assoc] at eq
  have front := line i j x
  rw [enter e eq,mul_left_comm m] at front
  exact ((front.trans (repeat_turn i p (m*z))).trans
    (Row314SignBudget.small i l (by omega) xlow)).trans
    ((even_lift i _ z).trans (Row314SignBudget.small i l zp ylow)).symm

theorem budget_of_active (a : Active old b) : b ≤ old b := by
  rcases (Row314CriticalOriginal.two_original a).2 with one|full
  · exact one.ge
  rw [full]
  exact Nat.le_mul_of_pos_left _ lp

def Saved (b : ℕ) : Prop :=
  ∃ x y D A j m g p, Entry D A j m ∧ Budget g j m p ∧ D*x=A+y ∧
    0<y ∧ g*y≤b ∧ 2^(j+2*p) ∣ y ∧
    ∀ P, Row314CriticalTransfer.Inv P → Below old P b → (Q P b ↔ (P x ↔ P y))

theorem exclude (s : Saved b) : ¬Active old b := by
  intro a
  have pay := budget_of_active a
  obtain ⟨_,P,i,l,no⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,e,ok,eq,yp,cash,d,link⟩ := s
  exact no ((link _ i l).mpr (pair i l e ok eq yp (cash.trans pay) d))

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h, Row314CriticalHead.Head h → ¬Saved (parent h) → ¬Active old (parent h) := by
  rw [Row314CriticalHead.head_iff]
  refine ⟨fun h j v _ => h j v,?_⟩
  intro h j v a
  exact h j v (fun s => exclude s a) a

#print axioms enter
#print axioms even_lift
#print axioms turn
#print axioms repeat_turn
#print axioms enough
#print axioms pair
#print axioms budget_of_active
#print axioms exclude
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayDrift

namespace CollatzConjecture.Row314RelayValuation
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv Valid Active)
open Row314CommonRank (Below parent)
open Row314CommonSparse (cost Paid)
open Row314RelayPermit (focus)
open Row314RelayWindow (Clearance Located arm0 arm1 arm2 affordable)
open Row314RelayDrift (Entry Budget Saved exclude)
open Row314RelayPrice (Escape Band)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 8192

variable {b k x y D A j m p : ℕ}

private theorem save (w : Located b x y) (e : Entry D A j m)
    (cash : Budget 1530808 j m p) (eq : D*x=A+y) (v : 2^(j+2*p) ∣ y) :
    Saved b :=
  ⟨x,y,D,A,j,m,1530808,p,e,cash,eq,w.2.1.1,w.2.1.2.2.le,v,w.2.2⟩

/-- In each block the right label has odd slope, so this specifies
one infinite residue class of the free parameter. -/
inductive Deep : ℕ → Prop where
  | slot0 (t : ℕ) (h : 2^4823 ∣ value ⟨20305112545148,22876792454961⟩ t) :
      Deep (value ⟨29084,32768⟩ t)
  | slot1 (t : ℕ) (h : 2^4834 ∣ value ⟨892133544475414,1853020188851841⟩ t) :
      Deep (value ⟨1009670,2097152⟩ t)
  | slot2 (t : ℕ) (h : 2^4847 ∣ value ⟨1404338000546527,5559060566555523⟩ t) :
      Deep (value ⟨2119142,8388608⟩ t)

theorem saved (d : Deep k) (buy : Clearance k) : Saved (value focus k) := by
  cases d with
  | slot0 t v =>
    exact save (arm0 t buy) (show Entry 81 4 11 1 by decide +kernel)
      (show Budget 1530808 11 1 2406 by decide +kernel) (by simp only [value];omega) v
  | slot1 t v =>
    exact save (arm1 t buy) (show Entry 27 80 12 9 by decide +kernel)
      (show Budget 1530808 12 9 2411 by decide +kernel) (by simp only [value];omega) v
  | slot2 t v =>
    exact save (arm2 t buy) (show Entry 9 38 9 9 by decide +kernel)
      (show Budget 1530808 9 9 2419 by decide +kernel) (by simp only [value];omega) v

theorem address (k : ℕ) :
    Valid (value focus k) ∧ (value focus k)%144≠10 ∧ (value focus k)%576=82 ∧
      Band (value focus k) := by
  refine ⟨⟨?_,?_⟩,?_,?_,.inr ⟨57+144*k,?_⟩⟩ <;> simp only [focus,value] <;> omega

theorem clearance (e : Escape (value focus k)) : Clearance k := by
  rcases affordable e with ⟨⟨t,h⟩,_⟩|⟨_,u,q,_,c⟩
  · simp only [value,focus] at h
    omega
  have ku : k=u := by simp only [value,focus] at q;omega
  exact ku.symm ▸ c

theorem escape_impossible (d : Deep k) (e : Escape (value focus k)) :
    ¬Active old (value focus k) :=
  exclude (saved d (clearance e))

theorem full (d : Deep k) (a : Active old (value focus k)) :
    old (value focus k)=L*value focus k := by
  have hold := a
  obtain ⟨_,P,i,l,no⟩ := a
  rcases Row314RelayPrice.split_price i l no (address k).2.2.2 with h|e
  · exact (Row314DirectRelays.data h).2.2.1
  exact (escape_impossible d e hold).elim

theorem original (d : Deep k) (q : old (value focus k)=value focus k) :
    ¬Active old (value focus k) :=
  fun a => Row314CriticalOriginal.cannot_mix (address k).2.2.1 (q.symm.trans (full d a))

theorem paid (d : Deep k) : Paid (value focus k) := by
  intro P i l
  by_contra no
  have v := (address k).1
  have active : Active cost (value focus k) := ⟨v,P,i,l,no⟩
  have low := Row314CommonSparse.earlier (Row314CommonSparse.protected_at (address k).2.1) l
  exact escape_impossible d (Row314RelayPrice.actual active (address k).2.2.2) ⟨v,P,i,low,no⟩

def Untested (b : ℕ) : Prop := ∀ k, b=value focus k → ¬Deep k

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ b, Valid b → Row314RelayPrice.Remaining b → Untested b →
      Below cost ReachesOne b → Q ReachesOne b := by
  rw [Row314RelayPrice.open_steps_iff]
  refine ⟨fun h b v e _ => h b v e,?_⟩
  intro h b v e low
  by_contra no
  apply no
  refine h b v e ?_ low
  rintro k rfl d
  exact no (paid d _ OneFamilyChainEndToEnd.reachesOne_shortcut_invariant low)

#print axioms saved
#print axioms address
#print axioms clearance
#print axioms escape_impossible
#print axioms full
#print axioms original
#print axioms paid
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayValuation
