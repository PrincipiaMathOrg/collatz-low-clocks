import Collatz.Community.Ledger.Row314CriticalTransfer
import Collatz.Community.Ledger.Row314DirectRelays
import Collatz.Community.Ledger.Row314RelayOrigins
import Collatz.Community.Ledger.Row314RelayPermit
import Collatz.Community.Ledger.Row314BatchSiblingCircuits
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314FirstMeet
import Collatz.Community.Ledger.Row314RankCut
import Collatz.Community.Ledger.Row314CycleBlock

namespace CollatzConjecture.Row314RelayExchange
open Row314CriticalTransfer (Valid Active Inv Distinct)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

/-- E b c replaces comparison b by c. The equivalence only needs the
strictly earlier labels at b, and c originally costs strictly more. -/
structure Rule (E : ℕ → ℕ → Prop) (W : ℕ → ℕ) : Prop where
  fromValid : ∀ ⦃b c⦄, E b c → Valid b
  toValid : ∀ ⦃b c⦄, E b c → Valid c
  disjoint : ∀ ⦃x b c⦄, E x b → E b c → False
  forward : ∀ ⦃b c d⦄, E b c → E b d → c=d
  reverse : ∀ ⦃b c d⦄, E b d → E c d → b=c
  late : ∀ ⦃b c⦄, E b c → W b < W c
  agrees : ∀ ⦃b c⦄, E b c → ∀ P, Row314CriticalTransfer.Inv P →
    Below W P b → (Q P b ↔ Q P c)

def Out (E : ℕ → ℕ → Prop) (b : ℕ) := ∃ c, E b c

def Inbound (E : ℕ → ℕ → Prop) (c : ℕ) := ∃ b, E b c

noncomputable def price (E : ℕ → ℕ → Prop) (W : ℕ → ℕ) (x : ℕ) : ℕ := by
  classical
  exact if h : Inbound E x then 2*W h.choose else 2*W x+1

variable {E : ℕ → ℕ → Prop} {W : ℕ → ℕ} {b c x y : ℕ} {P : ℕ → Prop}

theorem ordinary (W : ℕ → ℕ) (off : ¬Inbound E x) : price E W x=2*W x+1 := by
  rw [price,dif_neg off]

theorem lower (r : Rule E W) (e : E b c) : price E W c=2*W b := by
  have h : Inbound E c := ⟨b,e⟩
  rw [price,dif_pos h,r.reverse h.choose_spec e]

theorem origin (r : Rule E W) (e : E b c) : price E W b=2*W b+1 :=
  ordinary W (fun ⟨_,u⟩ => r.disjoint u e)

theorem cap (r : Rule E W) (x : ℕ) : price E W x ≤ 2*W x+1 := by
  by_cases a : Inbound E x
  · obtain ⟨d,t⟩ := a
    rw [lower r t]
    have h := r.late t
    omega
  exact (ordinary W a).le

theorem keep (r : Rule E W) (l : Below (price E W) P x)
    (q : 2*W b ≤ price E W x) : Below W P b := by
  intro d p u lt
  have h := cap r d
  exact l d p u (by omega)

theorem old_paid (r : Rule E W) (e : E b c) : ¬Active W c := by
  rintro ⟨_,P,i,l,bad⟩
  have t := r.late e
  exact bad ((r.agrees e P i (fun d p u h => l d p u (h.trans t))).mp
    (l b (r.fromValid e).1 (r.fromValid e).2 t))

theorem new_paid (r : Rule E W) (e : E b c) (i : Inv P)
    (l : Below (price E W) P b) : Q P b := by
  have eb := origin r e
  have ec := lower r e
  exact (r.agrees e P i (keep r l (by omega))).mpr
    (l c (r.toValid e).1 (r.toValid e).2 (by omega))

/-- The new incoming comparison has exactly the old lower budget.
Earlier replacements are expanded one at a time at their own old price. -/
theorem budget (r : Rule E W) (e : E b c) (i : Inv P) :
    Below (price E W) P c ↔ Below W P b := by
  refine ⟨fun l => keep r l (lower r e).ge,?_⟩
  intro l d dp a lt
  rw [lower r e] at lt
  by_cases h : Inbound E d
  · obtain ⟨x,v⟩ := h
    rw [lower r v] at lt
    have sm : W x<W b := by omega
    exact (r.agrees v P i (fun y p u w => l y p u (w.trans sm))).mp
      (l x (r.fromValid v).1 (r.fromValid v).2 sm)
  rw [ordinary W h] at lt
  exact l d dp a (by omega)

theorem replacement (r : Rule E W) (e : E b c) :
    Active (price E W) c ↔ Active W b := by
  constructor
  · rintro ⟨_,P,i,l,bad⟩
    have u := (budget r e i).mp l
    exact ⟨r.fromValid e,P,i,u,fun h => bad ((r.agrees e P i u).mp h)⟩
  rintro ⟨_,P,i,l,bad⟩
  exact ⟨r.toValid e,P,i,(budget r e i).mpr l,fun h => bad ((r.agrees e P i l).mpr h)⟩

theorem unchanged (r : Rule E W) (s : Distinct W) (off : ¬Out E x)
    (inert : ¬Inbound E x) : Active (price E W) x ↔ Active W x := by
  have q := ordinary W inert
  constructor
  · rintro ⟨v,P,i,l,bad⟩
    exact ⟨v,P,i,keep r l (by omega),bad⟩
  intro ax
  have clone := ax
  obtain ⟨v,P,i,l,bad⟩ := ax
  refine ⟨v,P,i,?_,bad⟩
  intro d dp a lt
  rw [q] at lt
  by_cases h : Inbound E d
  · obtain ⟨y,u⟩ := h
    rw [lower r u] at lt
    have le : W y ≤ W x := by omega
    have ly : Below W P y := fun z p m g => l z p m (g.trans_le le)
    apply (r.agrees u P i ly).mp
    rcases le.eq_or_lt with eq|small
    · by_contra no
      have ay : Active W y := ⟨r.fromValid u,P,i,ly,no⟩
      have same := s ay clone eq
      exact off ⟨d,same ▸ u⟩
    exact l _ (r.fromValid u).1 (r.fromValid u).2 small
  rw [ordinary W h] at lt
  exact l d dp a (by omega)

theorem active_iff (r : Rule E W) (s : Distinct W) :
    Active (price E W) x ↔
      (Active W x ∧ ¬Out E x) ∨ ∃ b, E b x ∧ Active W b := by
  constructor
  · intro a
    by_cases h : Inbound E x
    · obtain ⟨d,e⟩ := h
      exact .inr ⟨d,e,(replacement r e).mp a⟩
    have off : ¬Out E x := by
      rintro ⟨y,e⟩
      obtain ⟨_,_,i,l,no⟩ := a
      exact no (new_paid r e i l)
    exact .inl ⟨(unchanged r s off h).mp a,off⟩
  rintro (⟨a,o⟩|⟨b,e,a⟩)
  · exact (unchanged r s o (fun ⟨_,f⟩ => old_paid r f a)).mpr a
  exact (replacement r e).mpr a

theorem distinct (r : Rule E W) (s : Distinct W) : Distinct (price E W) := by
  intro x y a b eq
  rcases (active_iff r s).mp a with ⟨u,_⟩|⟨j,e,u⟩
  · have l : ¬Inbound E x := fun ⟨_,f⟩ => old_paid r f u
    rw [ordinary W l] at eq
    rcases (active_iff r s).mp b with ⟨v,_⟩|⟨k,t,v⟩
    · have h : ¬Inbound E y := fun ⟨_,f⟩ => old_paid r f v
      rw [ordinary W h] at eq
      exact s u v (by omega)
    rw [lower r t] at eq
    omega
  rw [lower r e] at eq
  rcases (active_iff r s).mp b with ⟨v,_⟩|⟨k,t,v⟩
  · have h : ¬Inbound E y := fun ⟨_,f⟩ => old_paid r f v
    rw [ordinary W h] at eq
    omega
  rw [lower r t] at eq
  have equal := s u v (by omega)
  subst k
  exact r.forward e t

#print axioms new_paid
#print axioms old_paid
#print axioms budget
#print axioms replacement
#print axioms unchanged
#print axioms active_iff
#print axioms distinct
end CollatzConjecture.Row314RelayExchange

namespace CollatzConjecture.Row314RelayCoupon
open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Inv Valid Active Link)
open Row314CommonRank (Below parent Guard)
open Row314RepriceLower (DirectImages)
open Row314CommonSparse (cost Paid Moved)
open Row314DirectRelays (Relay Survives)
open Row314RelayPermit (focus g25 move)
open Row314RelayExchange (Rule price Out)
open Row314CostedPointed (K)
open Row314OrbitSource (Orbit self invariant)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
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

variable {b c p h x k t : ℕ} {P : ℕ → Prop} {W : ℕ → ℕ}

abbrev ticket : Form := ⟨40714014255922,100192997081088⟩
abbrev B (k : ℕ) := 549639192458386+1352605460594688*k
abbrev X (k : ℕ) := 309172045757842+760840571584512*k
abbrev C (k : ℕ) := 40714014255922+100192997081088*k

theorem physical (k : ℕ) : 27*C k+6878=2*B k ∧ 0<C k ∧ 27*C k<2*B k ∧ B k<14*C k := by
  unfold C B
  omega

theorem directB (k : ℕ) : DirectImages (B k) := by
  rw [show B k=14232864306322+9393093476352*(57+144*k) by unfold B;omega]
  exact .ray39 _

theorem directX (k : ℕ) : DirectImages (X k) := by
  rw [show X k=8005986172306+5283615080448*(57+144*k) by unfold X;omega]
  exact .ray35 _

theorem feeC (k : ℕ) : stock (C k)=C k ∧ old (C k)=K*C k := by
  classical
  have low : Row314PositiveFloor.Ticket (C k) := by
    exact Row314FloorTable.interior (x:=ticket) (rs:=Row314JointInterior.b41472_13490)
      (r:=Row314JointInterior.b41472_13490[1]'(by decide +kernel))
      .b41472_13490Path (List.getElem_mem (by decide +kernel))
      (by decide +kernel) (by decide +kernel) k
  have st : stock (C k)=C k := stock_floor low.1 low.2.1 low.2.2
  have off : ¬Discounted (C k) := fun d => by
    have r := d.1.1
    change C k%576=82 at r
    unfold C at r
    omega
  have rate : old (C k)=K*stock (C k) := Row314CostlyTerminalLift.at_retained off
  exact ⟨st,rate.trans (congrArg (K*·) st)⟩

private theorem direct_stock (img : DirectImages b) : stock b=2^30*b := by
  have one := Row314DirectRank.one img
  have live : Live b := by
    obtain ⟨k,eq,ev⟩ : ∃ k, b=parent k ∧ k%2=0 := ⟨b/288,by unfold parent; omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have eq : stock b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  rw [eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one (Row314CarrySixShield.direct img)]
  <;> rfl

private theorem owner_stock (gd : Guard h) (res : Residual h) (five : h%8=7) :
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


/-- On this entire chart, however it was selected, a discounted buyer
also discounts the strictly smaller X at the same physical owner. -/
theorem inheritX (m : Discounted (B k)) : Discounted (X k) := by
  obtain ⟨_,h,g,r,ph,⟨z,picked,mem,cap⟩,u⟩ := m
  have hit : In origin (B k) := by
    change B k%3131031158784=11101833147538%3131031158784
    unfold B
    omega
  obtain ⟨sh,x,y,l,_,e,_⟩ := selected picked mem hit
  have ex : x=X k := by unfold B at e;unfold X;omega
  subst x
  have low : X k<B k := by unfold X B;omega
  have a : 2098+2304*(h/8)=parent h := by unfold parent;omega
  rw [a] at sh
  have row := Row314DirectRank.one (directX k)
  have own : OwnOne (X k) := by
    refine ⟨row,?_⟩
    change X k%147456≠65170
    unfold X
    omega
  refine ⟨own,h,g,r,ph,⟨z,picked,l,low.le.trans cap⟩,?_⟩
  change stock (parent h) ≤ stock (X k)
  change stock (parent h) ≤ stock (B k) at u
  rw [direct_stock (directB k)] at u
  rw [direct_stock (directX k)]
  unfold B at sh u
  unfold X
  rcases owner_stock g r ph with ⟨_,f⟩|⟨_,_,f⟩ <;>
    rcases sh with ⟨z,_⟩|⟨j,s,t⟩|⟨j,s,t⟩ <;> omega

def Rates (W : ℕ → ℕ) : Prop :=
  ∀ k, W (X k)<W (B k) ∧
    (old (B k)=B k → W (B k)<W (C k)) ∧
    (old (B k)≠B k → W (C k)<W (B k))

theorem original : Rates old := by
  classical
  intro k
  have c := (feeC k).2
  have sx : X k<B k := by unfold X B;omega
  have lm := (physical k).2.2.2
  have gt := Nat.mul_le_mul_right (C k) (show 14≤K by decide +kernel)
  by_cases m : Discounted (B k)
  · have b : old (B k)=B k := Row314CostlyTerminalLift.at_discount m
    have y : old (X k)=X k := Row314CostlyTerminalLift.at_discount (inheritX m)
    exact ⟨by omega,fun _ => by omega,fun n => (n b).elim⟩
  have z := Row314DirectRank.ordinary (directB k) m
  have dx := directX k
  have xl := Row314CriticalOriginal.cap_shield (Row314DirectRank.one dx)
    (Row314CarrySixShield.direct dx)
  have small := Nat.mul_lt_mul_of_pos_left sx lp
  have cc : C k < B k := by unfold C B;omega
  have c1 := Nat.mul_lt_mul_of_pos_left cc (show 0<K by exact Nat.succ_pos _)
  have rate : K ≤ L := Nat.le_mul_of_pos_right _ (show 0<2^30 by decide +kernel)
  have c2 := Nat.mul_le_mul_right (B k) rate
  exact ⟨xl.trans_lt (small.trans_eq z.symm),fun _ => by omega,fun _ => by omega⟩

theorem sparse : Rates cost := by
  intro k
  rw [Row314CommonSparse.protected_at (show X k%144≠10 by unfold X;omega),
    Row314CommonSparse.protected_at (show B k%144≠10 by unfold B;omega),
    Row314CommonSparse.protected_at (show C k%144≠10 by unfold C;omega)]
  obtain ⟨a,l,u⟩ := original k
  exact ⟨by omega,fun h => by have := l h;omega,fun h => by have := u h;omega⟩

def Join (k : ℕ) : Prop := Orbit (9*B k-1) (C k)

theorem firstJoin (t : ℕ) : Join (2054+4096*t) := by
  have q := move (invariant (9*B (2054+4096*t)-1)) ⟨2054,4096⟩ t
    (upper focus) ticket 48 49 (by decide +kernel)
  rw [upper_value focus _ (by decide +kernel)] at q
  exact q.mp (self _)

theorem secondJoin (t : ℕ) : Join (5606+16384*t) := by
  have q := move (invariant (9*B (5606+16384*t)-1)) ⟨5606,16384⟩ t
    (upper focus) ticket 50 51 (by decide +kernel)
  rw [upper_value focus _ (by decide +kernel)] at q
  exact q.mp (self _)

theorem joins (k : ℕ) (h : k%4096=2054 ∨ k%16384=5606) : Join k := by
  rcases h with a|a
  · rw [show k=2054+4096*(k/4096) by omega]
    exact firstJoin _
  rw [show k=5606+16384*(k/16384) by omega]
  exact secondJoin _

theorem covered (k : ℕ) (h : k%2097152=1009670 ∨ k%8388608=2119142) : Join k :=
  joins k (by omega)

theorem swap (r : Rates W) (h : Join k) (i : Inv P) (l : Below W P (B k)) :
    Q P (B k) ↔ Q P (C k) := by
  have x := l (X k) (by unfold X;omega) (by unfold X;omega) (r k).1
  have a := labels i (show Match focus g25 36 32 by decide +kernel) k
  have m := labels i (show Match (upper g25) (upper ticket) 32 37 by decide +kernel) k
  rw [upper_value g25 k (by decide +kernel),upper_value ticket k (by decide +kernel)] at m
  have f : P (B k) ↔ P (9*C k-1) := a.trans (x.trans m)
  have q : Orbit (9*B k-1) (C k) := h
  exact (iff_congr f (q.labels i)).trans iff_comm

def Change (b c : ℕ) : Prop :=
  ∃ k, b=B k ∧ c=C k ∧ Join k ∧ old b=b

theorem legal (r : Rates W) : Rule Change W := by
  constructor
  · rintro _ _ ⟨k,rfl,_⟩
    unfold Valid B
    omega
  · rintro _ _ ⟨k,_,rfl,_⟩
    unfold Valid C
    omega
  · rintro _ _ _ ⟨k,_,rfl,_⟩ ⟨j,e,_⟩
    unfold C B at e
    omega
  · rintro _ _ _ ⟨k,rfl,rfl,_⟩ ⟨j,e,rfl,_⟩
    unfold B at e
    unfold C
    omega
  · rintro _ _ _ ⟨k,rfl,rfl,_⟩ ⟨j,rfl,e,_⟩
    unfold C at e
    unfold B
    omega
  · rintro _ _ ⟨k,rfl,rfl,_,eq⟩
    exact (r k).2.1 eq
  · rintro _ _ ⟨k,rfl,rfl,j,_⟩ _ i l
    exact swap r j i l

noncomputable abbrev regular := price Change old
noncomputable abbrev narrow := price Change cost

/-- If the buyer is full-price the ordinary ticket is already affordable.
Otherwise the new price brings the one matching comparison forward. -/
theorem paid (r : Rates W) (j : Join k) (i : Inv P)
    (l : Below (price Change W) P (B k)) : Q P (B k) := by
  by_cases h : old (B k)=B k
  · exact Row314RelayExchange.new_paid (legal r) (c:=C k) ⟨k,rfl,rfl,j,h⟩ i l
  have absent : ¬Row314RelayExchange.Inbound Change (B k) := by
    rintro ⟨b,y,_,e,_⟩
    unfold B C at e
    omega
  have e := Row314RelayExchange.ordinary W absent
  have prior : Below W P (B k) := Row314RelayExchange.keep (legal r) l (by omega)
  exact (swap r j i prior).mpr (prior _ (by unfold C;omega) (by unfold C;omega) ((r k).2.2 h))

theorem removed (r : Rates W) (j : Join k) : ¬Active (price Change W) (B k) := by
  rintro ⟨_,_,i,l,no⟩
  exact no (paid r j i l)

theorem shifted (e : Change b c) :
    (Active regular c ↔ Active old b) ∧
    (Active narrow c ↔ Active cost b) ∧
    regular c=27*c+6878 ∧ narrow c=1729*(27*c+6878) ∧ 27*c<2*b := by
  refine ⟨Row314RelayExchange.replacement (legal original) e,
    Row314RelayExchange.replacement (legal sparse) e,?_⟩
  change price Change old c=27*c+6878 ∧ price Change cost c=1729*(27*c+6878) ∧ 27*c<2*b
  rw [Row314RelayExchange.lower (legal original) e,Row314RelayExchange.lower (legal sparse) e]
  obtain ⟨k,rfl,rfl,_,fee⟩ := e
  have eq := (physical k).1
  rw [Row314CommonSparse.protected_at (show B k%144 ≠ 10 by unfold B;omega),fee]
  omega

theorem step (e : Change b c) (i : Inv P) :
    (Below regular P c → Q P c) ↔ (Below old P b → Q P b) := by
  have h := Row314RelayExchange.budget (legal original) e i
  have v := (legal original).agrees e P i
  exact ⟨fun solve l => (v l).mpr (solve (h.mpr l)),
    fun solve l => (v (h.mp l)).mp (solve (h.mp l))⟩

theorem inherit_rank (e : Change b c) (i : Inv P) :
    (Below regular P c → Q P c) ↔ (Below Row314ResidualBuyerRank.rank P b → Q P b) :=
  (step e i).trans (Row314CriticalHead.step i b)

theorem earlier (e : Change b c) (v : Change p x) (lt : x<c) :
    regular x<regular c ∧ narrow x<narrow c := by
  obtain ⟨_,_,f,g,_⟩ := shifted e
  obtain ⟨_,_,j,h,_⟩ := shifted v
  omega

def Need (W : ℕ → ℕ) (x : ℕ) : Prop :=
  (Active W x ∧ ¬Out Change x) ∨ ∃ b, Change b x ∧ Active W b

theorem original_iff : Active regular x ↔ Need old x :=
  Row314RelayExchange.active_iff (legal original) Row314CriticalOriginal.original_distinct

theorem sparse_iff : Active narrow x ↔ Need cost x :=
  Row314RelayExchange.active_iff (legal sparse) Row314CommonSparse.distinct

theorem rule (r : Rates W) (s : Row314CriticalTransfer.Distinct W) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314FirstMeet.Remaining (price Change W) (Need W) :=
  Row314FirstMeet.criterion (fun _ a => (Row314RelayExchange.active_iff (legal r) s).mp a)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining regular (Need old) :=
  rule original Row314CriticalOriginal.original_distinct

theorem sparse_open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining narrow (Need cost) :=
  rule sparse Row314CommonSparse.distinct

#print axioms physical
#print axioms feeC
#print axioms inheritX
#print axioms original
#print axioms sparse
#print axioms firstJoin
#print axioms secondJoin
#print axioms covered
#print axioms swap
#print axioms legal
#print axioms paid
#print axioms removed
#print axioms shifted
#print axioms step
#print axioms inherit_rank
#print axioms earlier
#print axioms original_iff
#print axioms sparse_iff
#print axioms open_steps_iff
#print axioms sparse_open_steps_iff
end CollatzConjecture.Row314RelayCoupon

namespace CollatzConjecture.Row314RelayMinimum
open Row314CriticalTransfer (Inv Active Valid Distinct)
open Row314CommonRank (Below)
open Row314RelayExchange (Rule Inbound Out price)
open Row314RankCut (mix together one_side both)
open ThreeLowPairRank (Q)
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

variable {W : ℕ → ℕ} {b c x y d : ℕ} {P : ℕ → Prop}

/-- Test a proposed address at the actual caller b. -/
def Test (W : ℕ → ℕ) (b c : ℕ) : Prop :=
  ∀ P, Row314CriticalTransfer.Inv P → Below W P b → (Q P c → Q P b)

def Best (W : ℕ → ℕ) (b x : ℕ) : Prop :=
  Active W b ∧ Valid x ∧ Test W b x ∧ ∀ d, Valid d → Test W b d → x ≤ d

def Move (W : ℕ → ℕ) (b x : ℕ) : Prop := Best W b x ∧ x<b
noncomputable abbrev rank (W : ℕ → ℕ) := price (Move W) W

theorem refl (W : ℕ → ℕ) (d : ℕ) : Test W d d := fun _ _ _ h => h

/-- If one comparison suffices, it is equivalent at this budget.
Mixing is legitimate only for witnesses at the same lower set. -/
theorem agrees (a : Active W b) (ok : Test W b x) (i : Inv P) (l : Below W P b) :
    Q P b ↔ Q P x := by
  refine ⟨fun qb => ?_,ok P i l⟩
  by_contra nx
  obtain ⟨_,R,j,h,nb⟩ := a
  have rx : ¬Q R x := fun q => nb (ok R j h q)
  have inv : Inv (mix R P) := fun z => iff_congr (j z) (i z)
  have low : Below W (mix R P) b := fun d p u t => together (h d p u t) (l d p u t)
  exact one_side nb qb (ok _ inv low (both rx nx))

theorem Best.limit (e : Best W b x) : x≤b := e.2.2.2 b e.1.1 (refl W b)

theorem Best.unique (e : Best W b x) (g : Best W b y) : x=y :=
  (e.2.2.2 y g.2.1 g.2.2.1).antisymm (g.2.2.2 x e.2.1 e.2.2.1)

theorem exists_best (a : Active W b) : ∃! x, Best W b x := by
  classical
  have ex : ∃ x, Valid x ∧ Test W b x := ⟨b,a.1,refl W b⟩
  have hit : Best W b (Nat.find ex) :=
    ⟨a,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
      fun d v t => Nat.find_min' ex ⟨v,t⟩⟩
  exact ⟨_,hit,fun _ z => z.unique hit⟩

theorem Best.identifies (s : Distinct W) (e : Best W b x) (f : Best W c x) : b=c := by
  apply s e.1 f.1
  have order {y z : ℕ} (u : Best W y x) (v : Best W z x) : W y ≤ W z := by
    by_contra! lt
    obtain ⟨_,P,i,l,no⟩ := u.1
    have r : Below W P z := fun d p t h => l d p t (h.trans lt)
    exact no (u.2.2.1 P i l ((agrees v.1 v.2.2.1 i r).mp
      (l z v.1.1.1 v.1.1.2 lt)))
  exact (order e f).antisymm (order f e)

theorem late (s : Distinct W) (m : Move W b x) : W b < W x := by
  have a := m.1.1
  obtain ⟨_,P,i,h,no⟩ := a
  have fail : ¬Q P x := fun q => no (m.1.2.2.1 P i h q)
  have v := m.1.2.1
  rcases lt_trichotomy (W b) (W x) with lt|eq|lt
  · exact lt
  · have ax : Active W x :=
      ⟨v,P,i,fun d p r t => h d p r (t.trans_eq eq.symm),fail⟩
    exact (m.2.ne (s ax m.1.1 eq.symm)).elim
  exact (fail (h _ v.1 v.2 lt)).elim

theorem passive (s : Distinct W) (m : Move W b x) : ¬Active W x := by
  rintro ⟨_,P,i,l,nq⟩
  have t := late s m
  have h : Below W P b := fun d p u q => l d p u (q.trans t)
  exact nq ((agrees m.1.1 m.1.2.2.1 i h).mp (l _ m.1.1.1.1 m.1.1.1.2 t))

theorem legal (s : Distinct W) : Rule (Move W) W := by
  constructor
  · intro _ _ m
    exact m.1.1.1
  · intro _ _ m
    exact m.1.2.1
  · intro _ _ _ m n
    exact passive s m n.1.1
  · intro _ _ _ m n
    exact m.1.unique n.1
  · intro _ _ _ m n
    exact Best.identifies s m.1 n.1
  · intro _ _ m
    exact late s m
  intro _ _ m _ i l
  exact agrees m.1.1 m.1.2.2.1 i l

theorem active_iff (s : Distinct W) : Active (rank W) x ↔ ∃ b, Best W b x := by
  rw [rank,Row314RelayExchange.active_iff (legal s) s]
  constructor
  · rintro (⟨a,o⟩|⟨b,m,_⟩)
    · obtain ⟨c,e,_⟩ := exists_best a
      rcases e.limit.eq_or_lt with eq|lt
      · subst c
        exact ⟨x,e⟩
      exact (o ⟨c,e,lt⟩).elim
    exact ⟨b,m.1⟩
  rintro ⟨b,e⟩
  rcases e.limit.eq_or_lt with eq|lt
  · subst b
    refine .inl ⟨e.1,?_⟩
    rintro ⟨d,h,l⟩
    exact l.ne (h.unique e)
  exact .inr ⟨b,⟨e,lt⟩,e.1⟩

theorem distinct (s : Distinct W) : Distinct (rank W) :=
  Row314RelayExchange.distinct (legal s) s

theorem slots (s : Distinct W) (e : Best W b x) :
    (x=b ∧ rank W x=2*W b+1) ∨ (x<b ∧ rank W x=2*W b) := by
  rcases e.limit.eq_or_lt with eq|lt
  · subst x
    have off : ¬Inbound (Move W) b := fun ⟨_,m⟩ => passive s m e.1
    exact .inl ⟨rfl,Row314RelayExchange.ordinary W off⟩
  exact .inr ⟨lt,Row314RelayExchange.lower (legal s) (show Move W b x from ⟨e,lt⟩)⟩

theorem budget (s : Distinct W) (e : Best W b x) (i : Inv P) :
    Below (rank W) P x ↔ Below W P b := by
  rcases slots s e with ⟨same,eq⟩|⟨lt,_⟩
  · subst b
    refine ⟨fun l => Row314RelayExchange.keep (legal s) l (by change 2*W x ≤ rank W x; omega),?_⟩
    intro l d p u t
    rw [eq] at t
    by_cases hit : Inbound (Move W) d
    · obtain ⟨j,z⟩ := hit
      have fee : rank W d=2*W j := Row314RelayExchange.lower (legal s) z
      have small : W j<W x := by
        have le : W j≤W x := by omega
        refine lt_of_le_of_ne le ?_
        intro h
        have same := s z.1.1 e.1 h
        subst j
        exact z.2.ne (z.1.unique e)
      have earlier : Below W P j := fun y a r f => l y a r (f.trans small)
      exact (agrees z.1.1 z.1.2.2.1 i earlier).mp (l j z.1.1.1.1 z.1.1.1.2 small)
    have fee : rank W d=2*W d+1 := Row314RelayExchange.ordinary W hit
    exact l _ p u (by omega)
  exact Row314RelayExchange.budget (legal s) (show Move W b x from ⟨e,lt⟩) i

theorem step (s : Distinct W) (e : Best W b x) (i : Inv P) :
    (Below (rank W) P x → Q P x) ↔ (Below W P b → Q P b) := by
  have p := budget s e i
  have g := agrees e.1 e.2.2.1 i
  exact ⟨fun solve l => (g l).mpr (solve (p.mpr l)),
    fun solve l => (g (p.mp l)).mp (solve (p.mp l))⟩

def Minimal (V : ℕ → ℕ) (x : ℕ) := ∀ c, Valid c → Test V x c → x ≤ c

theorem minimal (s : Distinct W) (a : Active (rank W) x) : Minimal (rank W) x := by
  obtain ⟨b,e⟩ := (active_iff s).mp a
  intro d v t
  apply e.2.2.2 d v
  intro P i l q
  exact e.2.2.1 P i l (t P i ((budget s e i).mpr l) q)

theorem fixed (s : Distinct W) (a : Active (rank W) x) : Best (rank W) x x :=
  ⟨a,a.1,refl _ _,minimal s a⟩

theorem unique (s : Distinct W) (a : Active (rank W) x) : ∃! b, Best W b x := by
  obtain ⟨b,e⟩ := (active_iff s).mp a
  exact ⟨b,e,fun _ h => Best.identifies s h e⟩

theorem both_directions (s : Distinct W) (a : Active W b) :
    ∃! x, Active (rank W) x ∧ Best W b x := by
  obtain ⟨x,e,h⟩ := exists_best a
  exact ⟨x,⟨(active_iff s).mpr ⟨b,e⟩,e⟩,fun y d => h y d.2⟩

theorem open_steps_iff (s : Distinct W) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314FirstMeet.Remaining (rank W) (Minimal (rank W)) :=
  Row314FirstMeet.criterion (fun _ a => minimal s a)

#print axioms agrees
#print axioms exists_best
#print axioms Best.identifies
#print axioms late
#print axioms passive
#print axioms legal
#print axioms active_iff
#print axioms distinct
#print axioms slots
#print axioms budget
#print axioms step
#print axioms minimal
#print axioms fixed
#print axioms unique
#print axioms both_directions
#print axioms open_steps_iff
end CollatzConjecture.Row314RelayMinimum

namespace CollatzConjecture.Row314RelayDirect
open Row314CriticalTransfer (Active Inv Valid Distinct)
open Row314CommonRank (Below)
open Row314RelayMinimum (Best Minimal Test rank)
open Row314CycleBlock (Match labels)
open ThreeHeightSixGateCertificates (Form value upper)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000

variable {P : ℕ → Prop} {W : ℕ → ℕ} {b c d x : ℕ}

def Lower (b : ℕ) : Prop :=
  ∃ c, Valid c ∧ c<b ∧ ∀ P, Row314CriticalTransfer.Inv P → (Q P b ↔ Q P c)

theorem exclusion (s : Distinct W) (l : Lower b) : ¬Active (rank W) b := by
  intro h
  obtain ⟨c,v,t,e⟩ := l
  exact t.not_ge (Row314RelayMinimum.minimal s h c v (fun _ i _ => (e _ i).mpr))

abbrev axis : Form := ⟨7932621970,38654705664⟩
abbrev drop : Form := ⟨251276527,1224440064⟩

theorem physical (t : ℕ) :
    Valid (value drop t) ∧ 31*value drop t < value axis t ∧
      16777216*value drop t=531441*value axis t+16850062 := by
  change Valid (251276527+1224440064*t) ∧
    31*(251276527+1224440064*t)<7932621970+38654705664*t ∧
    16777216*(251276527+1224440064*t)=531441*(7932621970+38654705664*t)+16850062
  unfold Valid
  omega

theorem contacts (t : ℕ) (i : Inv P) : Q P (value axis t) ↔ Q P (value drop t) := by
  have lo := labels i (show Match axis drop 24 0 by decide +kernel) t
  have hi := labels i (show Match (upper axis) (upper drop) 32 8 by decide +kernel) t
  rw [upper_value axis t (by decide +kernel),upper_value drop t (by decide +kernel)] at hi
  exact iff_congr lo hi

theorem lower (t : ℕ) : Lower (value axis t) := by
  obtain ⟨v,p,_⟩ := physical t
  exact ⟨_,v,by omega,fun _ i => contacts t i⟩

theorem limit (t : ℕ) (e : Best W (value axis t) x) : 31*x < value axis t := by
  obtain ⟨v,p,_⟩ := physical t
  have u := e.2.2.2 _ v (fun _ i _ => (contacts t i).mpr)
  omega

theorem first (s : Distinct W) (t : ℕ) : ¬Active (rank W) (value axis t) :=
  exclusion s (lower t)

theorem line (s : Distinct W) (t : ℕ) :
    ¬Active (rank W) (11101833147538+3131031158784*t) := by
  rw [show 11101833147538+3131031158784*t=value axis (287+81*t) by
    change 11101833147538+3131031158784*t=7932621970+38654705664*(287+81*t)
    omega]
  exact first s _

theorem row38 (s : Distinct W) (t : ℕ) :
    ¬Active (rank W) (11101833147538+9393093476352*t) := by
  rw [show 9393093476352*t=3131031158784*(3*t) by omega]
  exact line s _

theorem row39 (s : Distinct W) (t : ℕ) :
    ¬Active (rank W) (14232864306322+9393093476352*t) := by
  rw [show 14232864306322+9393093476352*t=11101833147538+3131031158784*(1+3*t) by omega]
  exact line s _

theorem row43 (s : Distinct W) (t : ℕ) :
    ¬Active (rank W) (1517127820522642+760840571584512*t) := by
  rw [show 1517127820522642+760840571584512*t=11101833147538+3131031158784*(481+243*t) by omega]
  exact line s _

def Source (W : ℕ → ℕ) (x : ℕ) : Prop :=
  Minimal (rank W) x ∧ ¬Lower x ∧ ∃! b, Best W b x

theorem source (s : Distinct W) (a : Active (rank W) x) : Source W x :=
  ⟨Row314RelayMinimum.minimal s a,fun l => exclusion s l a,Row314RelayMinimum.unique s a⟩

theorem open_steps_iff (s : Distinct W) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314FirstMeet.Remaining (rank W) (Source W) :=
  Row314FirstMeet.criterion (fun _ a => source s a)

theorem original : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank Row314CriticalOriginal.old) (Source Row314CriticalOriginal.old) :=
  open_steps_iff Row314CriticalOriginal.original_distinct

theorem sparse : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314FirstMeet.Remaining (rank Row314CommonSparse.cost) (Source Row314CommonSparse.cost) :=
  open_steps_iff Row314CommonSparse.distinct

#print axioms exclusion
#print axioms physical
#print axioms contacts
#print axioms lower
#print axioms limit
#print axioms first
#print axioms line
#print axioms row38
#print axioms row39
#print axioms row43
#print axioms source
#print axioms open_steps_iff
#print axioms original
#print axioms sparse
end CollatzConjecture.Row314RelayDirect
