import Collatz.Community.Ledger.OriginalPrimitiveTerminalPartner
import Collatz.Community.Ledger.OriginalPrimitiveTwoMeetingBarrier

/-! # A third ordinary two-arm comparison after two primitive returns

The new edge shifts the lower and upper clocks by nineteen. Its lower
arms already meet at 54 and 73. Thirteen ordinary ticks later their
common value fits strictly inside the smallest label's own wallet.
-/
namespace CollatzConjecture.OriginalPrimitiveThirdContact
open Function FullHorizonOccupancy
open OriginalPrimitiveTwoContacts (B C D common)
open OriginalRowZeroInheritedCallback (rowSource affordable_of_forward)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSinglePairReduction (upper Coupled Q Invariant)
open TriplingMersenneSupport (S)
open OriginalTwoDonorInterval (Affordable)
open OneFamilyChainEndToEnd (V)
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000

def Balance (v E : ℕ) : Prop := 531441*E+138854=524288*D v

def index (t : ℕ) := 13326+59049*t
def child (t : ℕ) := 17460910603394527128542522+2^86*t
private abbrev parentSeed : ℕ := 17699134429890805991591962
private abbrev childSeed : ℕ := 17460910603394527128542522

theorem balanced (t : ℕ) : Balance (index t) (child t) := by
  unfold Balance D index child OriginalPrimitiveTwoContacts.d₀
  omega

theorem coordinates {v E : ℕ} (balance : Balance v E) :
    ∃ t, v=index t ∧ E=child t := by
  have raw : 2^86*v+32335956699293514=59049*E := by
    unfold Balance D OriginalPrimitiveTwoContacts.d₀ at balance
    nlinarith only [balance]
  have zero : 2^86*v+32335956699293514 ≡ 0 [MOD 59049] := Nat.modEq_zero_iff_dvd.mpr ⟨E,raw⟩
  have residue : v ≡ 13326 [MOD 59049] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 59049 (2^86))
      (Nat.ModEq.add_right_cancel' 32335956699293514 (zero.trans
        (show 2^86*13326+32335956699293514 ≡ 0 [MOD 59049] by decide +kernel).symm))
  change v%59049=13326%59049 at residue
  have full:=Nat.mod_add_div v 59049
  rw [residue] at full
  have which : v=index (v/59049) := full.symm
  refine ⟨v/59049,which,?_⟩
  let t:=v/59049
  change E=child t
  have form : v=13326+59049*t := which
  rw [form] at raw
  unfold child
  nlinarith only [raw]

theorem admitted_iff {v E : ℕ} (balance : Balance v E) :
    E%9=1 ↔ v ≡ 308571 [MOD 531441] := by
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  have root : index t ≡ 308571 [MOD 531441] ↔ t ≡ 5 [MOD 9] := by
    change 13326+59049*t ≡ 13326+59049*5 [MOD 59049*9] ↔ t ≡ 5 [MOD 9]
    exact ⟨fun h=>Nat.ModEq.mul_left_cancel' (by decide) (Nat.ModEq.add_left_cancel' 13326 h),
      fun h=>(h.mul_left' 59049).add_left 13326⟩
  have mod9 : child t ≡ 8+4*t [MOD 9] :=
    (show childSeed ≡ 8 [MOD 9] by decide +kernel).add
      ((show 2^86 ≡ 4 [MOD 9] by decide +kernel).mul_right t)
  rw [root]
  change child t%9=1 ↔ t%9=5%9
  rw [show child t%9=(8+4*t)%9 from mod9]
  omega

theorem exists_at {v : ℕ} (phase : v ≡ 308571 [MOD 531441]) :
    ∃ E, Balance v E ∧ E%9=1 := by
  let t:=5+9*(v/531441)
  have dec:=Nat.mod_add_div v 531441
  rw [show v%531441=308571 from phase] at dec
  have eq : v=index t := by
    calc v=308571+531441*(v/531441) := dec.symm
         _=index t := by dsimp only [index,t];ring
  have bal : Balance v (child t) := by rw [eq];exact balanced t
  exact ⟨child t,bal,(admitted_iff bal).mpr phase⟩

private theorem parent_line (t : ℕ) : D (index t)=parentSeed+(2^67*3^12)*t := by
  unfold D index OriginalPrimitiveTwoContacts.d₀ parentSeed;omega

private theorem lower_at (t : ℕ) : T^[54] (D (index t))=T^[73] (child t) := by
  have left : D (index t)=parentSeed+2^54*((2^13*3^12)*t) := by rw [parent_line];omega
  have right : child t=childSeed+2^73*(2^13*t) := by unfold child childSeed;omega
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[54] parentSeed=T^[73] childSeed by decide +kernel,
    show shortcutSlope 54 parentSeed=3^27 by decide +kernel,
    show shortcutSlope 73 childSeed=3^39 by decide +kernel]
  omega

open private lower head_bound from Collatz.Community.Ledger.OriginalPrimitiveTwoMeetingBarrier in
set_option maxHeartbeats 1800000 in
private theorem old_lower {m v i : ℕ} (clock : i≤1251*m)
    (tail : 2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1) : T^[i] (D v)≤3*D v := by
  have near : 2^(1000*m+64) ∣ OriginalPrimitiveTwoMeetingBarrier.high v+1 := by
    rwa [show 47=45+2 by decide,iterate_add_apply,OriginalRowZeroInheritedCallback.source_upper] at tail
  have dp : ∀ i≤67, T^[i] (D v)≤D v := by
    intro j hj
    simpa only [D,Nat.mul_assoc] using head_bound (b:=OriginalPrimitiveTwoContacts.d₀) (k:=67)
      (by decide +kernel) (9*v) j hj
  exact lower (p:=67) (P:=D v) (v:=v) (i:=i) (OriginalPrimitiveTwoContacts.clocks v).2.2 dp
    (OriginalPrimitiveTwoContacts.smallest_wallet v).2 near clock

theorem lower {v E : ℕ} (balance : Balance v E) : T^[54] (D v)=T^[73] E := by
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  exact lower_at t

private theorem source_lines (t : ℕ) :
    rowSource (D (index t))=rowSource parentSeed+2^5*((2^64*3^12)*t) ∧
    rowSource (child t)=rowSource childSeed+2^24*(2^64*t) := by
  rw [parent_line]
  unfold rowSource child parentSeed childSeed
  constructor <;> omega

theorem source_return {v E : ℕ} (balance : Balance v E) :
    T^[24] (rowSource E)=T^[5] (rowSource (D v)) := by
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  obtain ⟨p,c⟩:=source_lines t
  rw [p,c,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[24] (rowSource childSeed)=T^[5] (rowSource parentSeed) by decide +kernel,
    show shortcutSlope 24 (rowSource childSeed)=3^16 by decide +kernel,
    show shortcutSlope 5 (rowSource parentSeed)=3^4 by decide +kernel]
  omega

theorem upper_meeting {v E : ℕ} (balance : Balance v E) :
    T^[3] (upper (D v))=T^[22] (upper E) := by
  rw [←OriginalRowZeroInheritedCallback.source_upper (D v),
    ←OriginalRowZeroInheritedCallback.source_upper E,←iterate_add_apply,←iterate_add_apply]
  exact (source_return balance).symm

/-- The fourth upper arm reaches the original literal upper arm after
41 ordinary ticks, with no occupancy hypothesis. -/
theorem upper41 {v E : ℕ} (balance : Balance v E) : T^[41] (upper E)=upper (B v) := by
  have p : upper (D v)=4995751366889+2^22*((2^45*81)*v) := by
    unfold upper D OriginalPrimitiveTwoContacts.d₀;omega
  have d : T^[22] (upper (D v))=upper (B v) := by
    rw [p,shortcutIterate_add_pow,
      show T^[22] 4995751366889=5696898441209 by decide +kernel,
      show shortcutSlope 22 4995751366889=3^14 by decide +kernel]
    unfold upper B OriginalPrimitiveTwoContacts.b₀;omega
  calc
    _ = T^[19] (T^[22] (upper E)) := (iterate_add_apply ..)
    _ = T^[19] (T^[3] (upper (D v))) := by rw [upper_meeting balance]
    _ = upper (B v) := by rw [←iterate_add_apply];exact d

theorem coupled {v E : ℕ} (balance : Balance v E) : Coupled (D v) E :=
  .inl ⟨⟨54,73,lower balance⟩,3,22,upper_meeting balance⟩

theorem smaller {v E : ℕ} (balance : Balance v E) : 154≤E ∧ E<D v := by
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  rw [parent_line]
  unfold child parentSeed
  constructor <;> omega

set_option maxHeartbeats 1800000 in
private theorem prefix_table : ∀ i : Fin 87, i.val≠19 →
    T^[i.val] childSeed≤childSeed ∧ shortcutSlope i.val childSeed≤2^i.val := by decide +kernel

/-- Clock 19 is the unique excursion above the initial label through
clock 86. Its excess above the predecessor is exactly sixteen. -/
theorem peak {v E : ℕ} (balance : Balance v E) :
    T^[19] E=D v+16 ∧ ∀ i≤86, i≠19 → T^[i] E≤E := by
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  constructor
  · have c : child t=childSeed+2^19*(2^67*t) := by unfold child childSeed;omega
    rw [c,shortcutIterate_add_pow,parent_line,
      show T^[19] childSeed=parentSeed+16 by decide +kernel,
      show shortcutSlope 19 childSeed=3^12 by decide +kernel]
    omega
  · intro i hi except
    have scale : 2^86*t=2^i*(2^(86-i)*t) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hi]
    obtain ⟨value,rate⟩:=prefix_table ⟨i,by omega⟩ except
    change T^[i] (childSeed+2^86*t)≤childSeed+2^86*t
    rw [scale,shortcutIterate_add_pow]
    exact Nat.add_le_add value (Nat.mul_le_mul_right _ rate)

theorem wallet {v E : ℕ} (balance : Balance v E) :
    T^[67] (D v)=common v ∧ T^[86] E=common v ∧ 0<common v ∧ 196609*common v<E := by
  have parent:=(OriginalPrimitiveTwoContacts.clocks v).2.2
  have next:=congrArg (T^[13]) (lower balance)
  change T^[13] (T^[54] (D v))=T^[13] (T^[73] E) at next
  rw [←iterate_add_apply,←iterate_add_apply] at next
  refine ⟨parent,next.symm.trans parent,(OriginalPrimitiveTwoContacts.smallest_wallet v).1,?_⟩
  obtain ⟨t,rfl,rfl⟩:=coordinates balance
  unfold common index child
  omega

/-- All four lower components have one ordinary wallet strictly below E. -/
theorem wallets {v E : ℕ} (balance : Balance v E) :
    Affordable E (B v) ∧ Affordable E (C v) ∧ Affordable E (D v) ∧ Affordable E E := by
  obtain ⟨d,e,p,cost⟩:=wallet balance
  obtain ⟨b,c,_⟩:=OriginalPrimitiveTwoContacts.clocks v
  exact ⟨affordable_of_forward b p cost.le,affordable_of_forward c p cost.le,
    affordable_of_forward d p cost.le,affordable_of_forward e p cost.le⟩

private theorem head_table : ∀ i : Fin 25, 2^i.val≤ shortcutSlope i.val (rowSource childSeed) := by
  decide +kernel

/-- The fourth source inherits its full binary horizon from D for every
balanced child, before its ternary admission is tested. -/
theorem inherit {v E : ℕ} (balance : Balance v E) (old : RowLive (D v)) : RowLive E := by
  have pair:=smaller balance
  have ordered : rowSource E<rowSource (D v) := by unfold rowSource;omega
  apply OriginalRowZeroInheritedCallback.inherited ordered old (source_return balance)
  · intro i hi
    obtain ⟨t,rfl,rfl⟩:=coordinates balance
    have shape:=(source_lines t).2
    have base : rowSource (child t) ≡ rowSource childSeed [MOD 2^24] := by
      rw [shape]
      exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    exact prefix_no_drop (base.of_dvd (pow_dvd_pow 2 hi)) (head_table ⟨i,by omega⟩)
  · have size:=Nat.size_le_size ordered.le
    omega

structure Edge (v E : ℕ) : Prop where
  balance : Balance v E
  smaller : E<D v
  admitted : E%9=1
  parent_live : RowLive (D v)
  child_live : RowLive E
  parent_sparse : S (D v)
  child_sparse : S E
  lower_meeting : T^[54] (D v)=T^[73] E
  upper_meeting : T^[3] (upper (D v))=T^[22] (upper E)
  wallet : T^[67] (D v)=common v ∧ T^[86] E=common v ∧ 0<common v ∧ 196609*common v<E

private theorem child_phase {v E : ℕ} (balance : Balance v E) (admitted : E%9=1) : E%144=10 := by
  have binary : E%16=10 := by
    obtain ⟨t,rfl,rfl⟩:=coordinates balance
    unfold child;omega
  omega

theorem physical {v E : ℕ} (balance : Balance v E) (old : RowLive (D v)) (admitted : E%9=1) : Edge v E := by
  have young:=inherit balance old
  obtain ⟨low,order⟩:=smaller balance
  have ph:=child_phase balance admitted
  have parent : (D v)%144=10 := by unfold D OriginalPrimitiveTwoContacts.d₀;omega
  exact ⟨balance,order,admitted,old,young,membership (low.trans order.le) parent old,
    membership low ph young,lower balance,upper_meeting balance,wallet balance⟩

theorem Edge.coupled {v E : ℕ} (edge : Edge v E) : Coupled (D v) E := OriginalPrimitiveThirdContact.coupled edge.balance

theorem Edge.rank {v E : ℕ} (edge : Edge v E) : V E < V (D v) := by
  have cv : V E=E := TriplingOneFamilySparseRequests.rank_at_sparse edge.child_sparse
  have pv : V (D v)=D v := TriplingOneFamilySparseRequests.rank_at_sparse edge.parent_sparse
  rw [cv,pv]
  exact edge.smaller

theorem third {v : ℕ} (old : RowLive (D v)) (phase : v ≡ 308571 [MOD 531441]) :
    ∃ E, Edge v E := by
  obtain ⟨E,bal,admitted⟩:=exists_at phase
  exact ⟨E,physical bal old admitted⟩

theorem Edge.callback {v E : ℕ} (edge : Edge v E) {P : ℕ→Prop} (inv : Invariant P)
    (below : TriplingAgreementBelowWith V P (D v)) : Q P (D v) := by
  have low:=(OriginalPrimitiveThirdContact.smaller edge.balance).1
  exact (edge.coupled.agreement inv).mpr (below E (by omega) edge.admitted edge.rank)

theorem descent {v E : ℕ} (old : RowLive (B v)) (edge : Edge v E) :
    Coupled (B v) E ∧ V E < V (D v) ∧ V (D v) < V (C v) ∧ V (C v) < V (B v) := by
  obtain ⟨first,second⟩:=OriginalPrimitiveTwoContacts.edges v old
  exact ⟨(first.coupled.trans second.coupled).trans edge.coupled,edge.rank,second.rank,first.rank⟩

theorem original_gate {v E : ℕ} (old : RowLive (B v)) (edge : Edge v E)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P (B v)) : Q P (B v) := by
  obtain ⟨links,ed,dc,cb⟩:=descent old edge
  have low:=(OriginalPrimitiveThirdContact.smaller edge.balance).1
  exact (links.agreement inv).mpr (below E (by omega) edge.admitted (ed.trans (dc.trans cb)))

/-- On the same physical odd-tail block the fourth upper arm stays
strictly above the lower arm at all independent binary-horizon clocks. -/
theorem separated {m v E : ℕ} (edge : Edge v E) (cap : E.log2+1≤1251*m)
    (tail : 2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1) :
    OriginalPrimitiveTwoMeetingBarrier.Separated E := by
  intro i hi j hj
  obtain ⟨low,below⟩:=smaller edge.balance
  have floor:=OriginalRowZeroInheritedCallback.upper_floor low
    (child_phase edge.balance edge.admitted) edge.child_live hj
  have margin : D v+16 < rowSource E ∧ 3*D v < rowSource E := by
    obtain ⟨t,rfl,rfl⟩:=coordinates edge.balance
    rw [parent_line]
    unfold child rowSource parentSeed
    constructor <;> omega
  unfold rowSource at floor margin
  by_cases early : i≤86
  · obtain ⟨at19,rest⟩:=peak edge.balance
    by_cases jump : i=19
    · rw [jump,at19];omega
    · have bound:=rest i early jump;omega
  · have old:=old_lower (v:=v) (m:=m) (i:=i-19) (by omega) tail
    have joined:=congrArg (T^[i-73]) edge.lower_meeting
    change T^[i-73] (T^[54] (D v))=T^[i-73] (T^[73] E) at joined
    rw [←iterate_add_apply,←iterate_add_apply,show i-73+54=i-19 by omega,
      Nat.sub_add_cancel (by omega : 73≤ i)] at joined
    omega

/-- The terminal-partner source equation recovers exactly this label. -/
theorem of_source {v z : ℕ} (eq : 531441*z+562569=524288*rowSource (D v)) :
    ∃ E, z=rowSource E ∧ Balance v E := by
  have pos : 0<D v := by unfold D OriginalPrimitiveTwoContacts.d₀;positivity
  have zero : 531441*z+562569 ≡ 0 [MOD 4] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨131072*rowSource (D v),by rw [eq];ring⟩
  have residue : 531441*z+562569 ≡ z+1 [MOD 4] := by
    simpa only [one_mul] using ((by decide : 531441 ≡ 1 [MOD 4]).mul_right z).add
      (by decide : 562569 ≡ 1 [MOD 4])
  obtain ⟨E,raw⟩:=Nat.modEq_zero_iff_dvd.mp (residue.symm.trans zero)
  have lift : rowSource (D v)+1=4*D v := Nat.sub_add_cancel (by positivity : 0<4*D v)
  refine ⟨E,by unfold rowSource;rw [←raw,Nat.add_sub_cancel],?_⟩
  unfold Balance
  nlinarith only [eq,lift,raw]

theorem at_D {v : ℕ} (near : D v ≡ OriginalPrimitiveTerminalPartner.terminal [MOD 3^12]) :
    ∃ E, Balance v E ∧ Coupled (D v) E := by
  obtain ⟨z,_,_,eq,_⟩:=OriginalPrimitiveTerminalPartner.at_D near
  obtain ⟨E,_,balance⟩:=of_source eq
  exact ⟨E,balance,coupled balance⟩

/-- An unconditional fourth physical label on the admitted progression. -/
theorem sample : RowLive (B 27943503) ∧ Edge 27943503 36614063321977448903833902394 := by
  have live : RowLive (B 27943503) := by decide +kernel
  exact ⟨live,physical (by unfold Balance;decide +kernel)
    (OriginalPrimitiveTwoContacts.edges _ live).2.child_live (by decide +kernel)⟩

#print axioms lower
#print axioms upper41
#print axioms peak
#print axioms wallet
#print axioms inherit
#print axioms third
#print axioms original_gate
#print axioms separated
#print axioms at_D
#print axioms sample
end CollatzConjecture.OriginalPrimitiveThirdContact
