import Collatz.Ledger.PowerDepth13Single

/-!
# Turning height-one receipts into purchases at a companion-five owner

The argument recomputes the two clocks at the owner, with the two gate
arms in either order. The other end is a real Shield value. A congruence
to a retired gate may prove Foot but does not prove a current Shield
charge. A current carry and a CheapSix receipt at its input are required.
-/
namespace CollatzConjecture.PowerDepth13ShieldPaid
open ThreeHeightSixGateCertificates (Form Gate value upper)
open PowerThreadTernary (Aligned align sub sub_value)
open PowerGate504Fast (fast)
open PowerGate504Price (Pair)
open Row314BatchRetainedShield (stock)
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open Row314FootRank (Foot CompanionBook)
open Row314FootOne (Ticket)
open Row314CarrySix (Book Edge)
open PowerDepth13Single (Cheaper meet Sound)
open private mod_val upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

variable {f g : Form} {t k j z : ℕ}

theorem shield_stock {b : ℕ} (one : b%576=82) (held : Shield b) : stock b=2^30*b := by
  have live : Live b := by
    obtain ⟨h,eq,ev⟩ : ∃ h, b=parent h ∧ h%2=0 := ⟨b/288,by unfold parent;omega,by omega⟩
    rw [eq]
    exact Row314OwnOneTwinVariableClock.own1_live ev
  have eq : stock b=fee b*b := ThreeRow314Price.at_open314 live (by omega)
  rw [eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_low grade one held]
  rfl

structure Origin where
  form : Form
  credit : ∀ x, x%form.slope=form.constant%form.slope → Foot x

def foot {gs : List Gate} (p : CompanionBook gs) (i : ℕ)
    (hi : i<gs.length := by decide) : Origin :=
  ⟨(gs[i]'hi).form,fun _ eq => ⟨gs,p,_,List.getElem_mem ..,eq⟩⟩

structure Carry where
  input : Form
  output : Form
  supply : ∀ u, value output u%576=82 → Foot (value output u) →
    CheapSix (value input u) → Shield (value output u)

def legacy {f : Form} {gs : List Gate} (p : Book f gs) (b : CompanionBook gs)
    (i : ℕ) (hi : i<gs.length := by decide)
    (hne : Row314RebookCompSix.seeds gs≠Row314RebookCompSix.seeds Row314FootRank.b81_28 :=
      by decide +kernel) : Carry := by
  refine ⟨f,(gs[i]'hi).form,?_⟩
  intro u one _ cheap
  have edge : Edge (value f u) (value (gs[i]'hi).form u) :=
    ⟨f,gs,p,_,List.getElem_mem hi,u,rfl,rfl⟩
  refine .seed (.seed (.inl ⟨one,gs,b,hne,_,List.getElem_mem hi,?_⟩))
    (.inr ⟨_,cheap,edge⟩)
  exact Nat.add_mul_mod_self_left _ _ _

def wide {f : Form} {gs : List Gate} (p : Book f gs) (b : Row314WideSix.Chosen gs)
    (i : ℕ) (hi : i<gs.length := by decide) : Carry := by
  refine ⟨f,(gs[i]'hi).form,?_⟩
  intro u one first cheap
  have edge : Edge (value f u) (value (gs[i]'hi).form u) :=
    ⟨f,gs,p,_,List.getElem_mem hi,u,rfl,rfl⟩
  have needed : Row314WideSix.Needed (value (gs[i]'hi).form u) :=
    ⟨one,first,gs,b,_,List.getElem_mem hi,u,rfl⟩
  exact .seed (.seed (.inr (.inl needed))) (.inr ⟨_,cheap,edge⟩)

structure Donor where
  form : Form
  credit : ∀ s, value form s%4608=946 → CheapSix (value form s)

def ticket {rs : List Ticket} (p : Row314TwoFamilyIndependentOne.Used rs)
    (i : ℕ) (hi : i<rs.length := by decide) : Donor :=
  ⟨(rs[i]'hi).gate.form,fun s six => .inl ⟨six,rs,p,_,List.getElem_mem hi,s,rfl⟩⟩

def first : Donor :=
  ⟨⟨123919282,63700992⟩,fun s six => .inr (.inr (.ray0 s six))⟩

structure Tables where
  gate : ℕ → Carry
  seed : ℕ → Origin
  donor : ℕ → Donor

structure Row where
  gate : Carry
  seed : Origin
  donor : Donor
  fromGate : Form
  fromDonor : Form
  clock : ℕ
  swap : Bool

def Row.low (r : Row) : Form := sub r.gate.output r.fromGate
def Row.high (r : Row) : Form := sub r.gate.input r.fromGate

def Ready (r : Row) :=
  r.low.constant%576=82 ∧ r.low.slope%576=0 ∧ Aligned r.low r.seed.form ∧
  r.high.constant%4608=946 ∧ r.high.slope%4608=0 ∧
  r.high=sub r.donor.form r.fromDonor

instance (r : Row) : Decidable (Ready r) := by unfold Ready;infer_instance

theorem shield {r : Row} (pass : Ready r) (t : ℕ) :
    value r.low t%576=82 ∧ Shield (value r.low t) := by
  obtain ⟨a,b,c,d,e,eq⟩:=pass
  have one := mod_val _ t _ _ a b
  have orig := r.seed.credit _ (align c t)
  have six := mod_val _ t _ _ d e
  have cheap : CheapSix (value r.high t) := by
    rw [eq,sub_value] at six ⊢
    exact r.donor.credit _ six
  refine ⟨one,?_⟩
  unfold Row.low at one orig ⊢
  unfold Row.high at cheap
  rw [sub_value] at one orig cheap ⊢
  exact r.gate.supply _ one orig cheap

def Valid (f : Form) (k : ℕ) (r : Row) : Prop :=
  0<f.constant ∧ 2^k ∣ f.slope ∧ 0<r.low.constant ∧ 2^r.clock ∣ r.low.slope ∧
  r.low.constant<2^35*f.constant ∧ r.low.slope≤2^35*f.slope ∧ Ready r ∧
  if r.swap then
    fast f k = fast (upper r.low) r.clock ∧ fast (upper f) k = fast r.low r.clock
  else
    fast f k = fast r.low r.clock ∧ fast (upper f) k = fast (upper r.low) r.clock

instance (f : Form) (k : ℕ) (r : Row) : Decidable (Valid f k r) := by
  unfold Valid
  infer_instance

theorem cheaper {r : Row} (ok : Valid f k r) (t : ℕ) : Cheaper (value f t) := by
  obtain ⟨p,div,pos,dvd,lt,le,ok,eq⟩ := ok
  obtain ⟨one,held⟩:=shield ok t
  refine ⟨value r.low t,pos.trans_le (Nat.le_add_right ..),by omega,?_,?_⟩
  · rw [shield_stock one held,show (2:ℕ)^65=2^30*2^35 by decide,Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)
  have up : 2^k ∣ (upper f).slope := dvd_mul_of_dvd_right div _
  have ug : 2^r.clock ∣ (upper r.low).slope := dvd_mul_of_dvd_right dvd _
  unfold Pair
  rw [←upper_value _ _ p,←upper_value _ _ pos]
  split at eq
  · exact .inr ⟨meet div ug eq.1 t,meet up dvd eq.2 t⟩
  exact .inl ⟨meet div dvd eq.1 t,meet up ug eq.2 t⟩

def item (b : Tables) (z : ℕ) : Row :=
  ⟨b.gate ((z/2^55)%512),b.seed ((z/2^64)%256),b.donor ((z/2^72)%256),
    ⟨(z/2^80)%2^84,(z/2^164)%2^84⟩,⟨(z/2^248)%2^84,z/2^332⟩,
    (z/2^47)%128,(z/2^54)%2==1⟩

abbrev residue (z : ℕ) := (z/2^5)%2^42
abbrev period (z : ℕ) := 3^(z%32)

def check (f : Form) (k : ℕ) (b : Tables) (z : ℕ) : Bool :=
  decide (Valid (sub f ⟨residue z,period z⟩) k (item b z))

theorem discharge {b : Tables} (ok : check f k b z=true)
    (onRow : t%period z=residue z) : Cheaper (value f t) := by
  have eq : t=value ⟨residue z,period z⟩ (t/period z) := by
    conv_lhs => rw [←Nat.mod_add_div t (period z),onRow]
    rfl
  rw [eq,←sub_value]
  exact cheaper (of_decide_eq_true ok) _

def Hits (xs : List ℕ) (t : ℕ) : Prop := ∃ z∈xs, t%period z=residue z

theorem verify {xs : List ℕ} {b : Tables} (ok : xs.all (check f k b)=true) :
    Sound f (Hits xs) := by
  rintro t ⟨z,mem,eq⟩
  exact discharge (List.all_eq_true.mp ok z mem) eq

#print axioms shield_stock
#print axioms legacy
#print axioms wide
#print axioms shield
#print axioms cheaper
#print axioms verify
end CollatzConjecture.PowerDepth13ShieldPaid
