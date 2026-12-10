import Collatz.Community.Ledger.OriginalRowZeroTwelveReturn

/-! # Iterating the primitive twelve-step row-zero return

A fixed binary class funds each lower arm at clock 118. The original row-zero
source has noncontracting slopes on the forced binary prefix. Full-horizon
occupancy gives cofinal live starting parents at every prescribed ternary
depth, and the twelve-to-one source return passes genuine membership to
every child. The terminal upper arm is an ordinary ancestor of the initial
upper arm, with an explicit price at the initial parent.
-/
namespace CollatzConjecture.OriginalRowZeroPrimitiveChains

open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalTwoDonorInterval (Affordable)
open TriplingOneFamilySparseRequests (drops)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 30000

def mass (B : ℕ) := 139*B+482
abbrev Primitive (B C : ℕ) := 2187*C+482=2048*B
abbrev RowLive (B : ℕ) := drops (rowSource B) (rowSource B).size (rowSource B)=false

private abbrev seed : ℕ := 98018611199966817965928218473910298
private abbrev modulus : ℕ := 2^118
private abbrev Binary (B : ℕ) := B ≡ seed [MOD modulus]
private def Reserve (r B : ℕ) : Prop := ∃ t, ¬3∣t ∧ mass B=3^(7*r+2)*t

private theorem binary_iff (B : ℕ) : Binary B ↔ modulus∣mass B := by
  have zero : mass seed ≡ 0 [MOD modulus] := by decide +kernel
  rw [←Nat.modEq_zero_iff_dvd]
  exact ⟨fun h=>((h.mul_left 139).add_right 482).trans zero,fun h=>
    Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 139).pow_left 118)
      (Nat.ModEq.add_right_cancel' 482 (h.trans zero.symm))⟩

private theorem expand {B : ℕ} (phase : Binary B) : B=seed+modulus*(B/modulus) := by
  have h:=Nat.mod_add_div B modulus
  have rep : B%modulus=seed :=
    Eq.trans (show B%modulus=seed%modulus from phase) (Nat.mod_eq_of_lt (by decide +kernel))
  rwa [rep,eq_comm] at h

private theorem low {B : ℕ} (phase : Binary B) : 154 ≤ B := by
  have base : 154 ≤ seed := by decide
  calc 154 ≤ seed := base
       _ ≤ seed+modulus*(B/modulus) := Nat.le_add_right _ _
       _=B := (expand phase).symm

private theorem profile {r B : ℕ} (phase : Binary B) (reserve : Reserve r B) : B%144=10 := by
  have binary : B%16=10 := (phase.of_dvd (by decide +kernel : 16∣modulus)).trans (by decide +kernel : seed ≡ 10 [MOD 16])
  obtain ⟨t,_,eq⟩:=reserve
  have div : 9∣mass B := eq ▸ (pow_dvd_pow 3 (by omega : 2 ≤ 7*r+2)).trans (dvd_mul_right _ t)
  unfold mass at div
  omega

private theorem source_line (t : ℕ) :
    rowSource (seed+modulus*t)=rowSource seed+2^120*t := by
  have sub (x y : ℕ) (hx : 0 < x) : x+y-1=x-1+y := by omega
  unfold rowSource
  calc 4*(seed+modulus*t)-1=4*seed-1+4*(modulus*t) := by
         rw [Nat.mul_add]
         exact sub _ _ (by decide +kernel)
       _=4*seed-1+2^120*t := by rw [←Nat.mul_assoc,show 4*modulus=2^120 by decide +kernel]

private theorem source_phase {B : ℕ} (h : Binary B) : rowSource B ≡ rowSource seed [MOD 2^120] := by
  have eq:=congrArg rowSource (expand h)
  rw [source_line] at eq
  rw [eq,Nat.mul_comm (2^120) (B/modulus)]
  exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)

set_option maxHeartbeats 5000000 in
private theorem source_slopes : ∀ i : Fin 121, 2^i.val ≤ shortcutSlope i.val (rowSource seed) := by decide +kernel

private theorem lower_wallet {B : ℕ} (h : Binary B) :
    0 < T^[118] B ∧ 196609*T^[118] B < B := by
  have walk:=congrArg (T^[118]) (expand h)
  rw [shortcutIterate_add_pow,
    show T^[118] seed=337604404393268613599452788155 by decide +kernel,
    show shortcutSlope 118 seed=3^63 by decide +kernel] at walk
  have floor : 196609*337604404393268613599452788155 < seed := by decide +kernel
  have rate := Nat.mul_le_mul_right (B/modulus) (by decide +kernel : 196609*3^63 ≤ modulus)
  rw [walk]
  constructor
  · positivity
  · rw [Nat.mul_add,←Nat.mul_assoc]
    exact (Nat.add_lt_add_of_lt_of_le floor rate).trans_eq (expand h).symm

private theorem first_source {B : ℕ} (pos : 0 < B) : T^[1] (rowSource B)=6*B-1 := by
  rw [iterate_one]
  unfold rowSource shortcutStep
  split <;> rename_i even <;> rw [Nat.even_iff] at even <;> omega

private theorem source_return {B C : ℕ} (p : Primitive B C) (parent : 0 < B) (phase : Binary C) :
    T^[12] (rowSource C)=T^[1] (rowSource B) := by
  have rem : C%1024=26 := (phase.of_dvd (by decide +kernel : 1024∣modulus)).trans (by decide +kernel : seed ≡ 26 [MOD 1024])
  let t:=C/1024
  have form : C=26+1024*t := by
    have h:=Nat.mod_add_div C 1024
    rwa [rem,eq_comm] at h
  have s : rowSource C=103+2^12*t := by unfold rowSource;omega
  rw [s,shortcutIterate_add_pow,show T^[12] 103=167 by decide +kernel,
    show shortcutSlope 12 103=6561 by decide +kernel,first_source parent]
  change 2187*C+482=2048*B at p
  omega

private theorem factor_two (a : ℕ) : (2^120*3^a).factorization 2=120 := by
  have odd:=Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow (n:=a))
  have no : ¬2∣3^a := by omega
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no,Nat.add_zero]

private theorem reserve_of_phase {r B : ℕ}
    (h : mass B ≡ 3^(7*r+2) [MOD 3^(7*r+3)]) : Reserve r B := by
  let q:=3^(7*r+2)
  have qp : 0 < q := by dsimp [q];positivity
  have top : 3^(7*r+3)=q*3 := by dsimp [q];rw [show 7*r+3=(7*r+2)+1 by omega,pow_succ]
  rw [top] at h
  obtain ⟨t,eq⟩:=Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (dvd_mul_right q 3)).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨t,?_,eq⟩
  have scaled : q*t ≡ q*1 [MOD q*3] := by simpa only [Nat.mul_one,←eq] using h
  have one := Nat.ModEq.mul_left_cancel' qp.ne' scaled
  change t%3=1%3 at one
  omega

private theorem cofinal_start (r N : ℕ) :
    ∃ B>N, Binary B ∧ Reserve r B ∧ RowLive B := by
  let m:=3^(7*r+3)
  let q:=2^120*m
  have mp : 0 < m := by dsimp [m];positivity
  have qp : 0 < q := by dsimp [q];positivity
  have cop : m.Coprime (139*modulus) := ((by decide : Nat.Coprime 3 139).pow_left _).mul_right
    ((by decide : Nat.Coprime 3 2).pow _ _)
  obtain ⟨a,_,pick⟩:=linear_class (p:=m) (a:=139*modulus) (b:=mass seed) (t:=3^(7*r+2)) mp cop
  let n:=rowSource (seed+modulus*a)
  have src : n ≡ rowSource seed [MOD 2^120] := by
    dsimp only [n];rw [source_line,Nat.mul_comm (2^120) a]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have pre : ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i n := by
    intro i lim
    have small : i ≤ 120 := lim.trans_eq (factor_two _)
    rw [slope_eq_of_modEq (src.of_dvd (pow_dvd_pow 2 small))]
    exact source_slopes ⟨i,by omega⟩
  obtain ⟨k,above,growth⟩:=exists_odd_tail_length (Nat.log2 (n+2*q)+1) N
  obtain ⟨t,large,_,live⟩:=witness_window n q k qp pre growth
  let v:=a+m*t
  let B:=seed+modulus*v
  have phase : Binary B := by
    dsimp only [B];rw [Nat.mul_comm modulus v]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have vp : v ≡ a [MOD m] := by dsimp only [v];rw [Nat.mul_comm m t];exact Nat.add_mul_modulus_modEq_iff.mpr rfl
  have ter := (pick v).mpr vp
  have massB : mass B=mass seed+(139*modulus)*v := by dsimp only [mass,B];ring
  have reserve:=reserve_of_phase (r:=r) (massB ▸ ter)
  have actual : rowSource B=n+q*t := by
    dsimp only [B,n,q,v];rw [source_line,source_line];ring
  have physical : Live (rowSource B) := actual ▸ live
  have old:=(live_iff_drops physical.1).mp physical
  rw [←size_pos physical.1] at old
  have tv : t ≤ v := (Nat.le_mul_of_pos_left t mp).trans (Nat.le_add_left _ _)
  have vB : v ≤ B := (Nat.le_mul_of_pos_left v (by decide +kernel : 0 < modulus)).trans (Nat.le_add_left _ _)
  exact ⟨B,above.trans ((Nat.lt_two_pow_self.trans_le large).trans_le (tv.trans vB)),phase,reserve,old⟩

/-- The hierarchy uses the actual sparse source and each label's own wallet. -/
structure Node (B : ℕ) : Prop where
  large : 154 ≤ B
  profile : B%144=10
  live : RowLive B
  sparse : S B
  lower : 0 < T^[118] B ∧ 196609*T^[118] B < B

structure Step (B C : ℕ) : Prop where
  equation : Primitive B C
  smaller : C < B
  upper_return : T^[11] (upper C)=upper B

/-- Every edge of a realized chain is a strictly cheaper original callback. -/
theorem Step.rank {B C : ℕ} (step : Step B C) (b : Node B) (c : Node C) : V C < V B := by
  have p : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse b.sparse
  have q : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse c.sparse
  simpa only [p,q] using step.smaller

theorem Step.callback {B C : ℕ} (step : Step B C) (b : Node B) (c : Node C)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  have cb := OriginalRowZeroInheritedCallback.affordable_of_forward (B:=B) (X:=C) (i:=118) rfl
    c.lower.1 (c.lower.2.trans step.smaller).le
  have bb := OriginalRowZeroInheritedCallback.affordable_of_forward (B:=B) (X:=B) (i:=118) rfl
    b.lower.1 b.lower.2.le
  exact OriginalRowZeroInheritedCallback.affordable_step b.sparse c.sparse step.smaller
    (by have:=c.large;omega) (by have:=c.profile;omega) ⟨11,0,step.upper_return⟩ cb bb inv below

inductive Chain : ℕ→ℕ→ℕ→Prop where
  | zero {Z} (node : Node Z) : Chain 0 Z Z
  | succ {r B C Z} (node : Node B) (step : Step B C) (tail : Chain r C Z) : Chain (r+1) B Z

private theorem next {r B : ℕ} (bin : Binary B) (reserve : Reserve (r+1) B) :
    ∃ C, Primitive B C ∧ C < B ∧ Binary C ∧ Reserve r C := by
  obtain ⟨v,unit,form⟩:=reserve
  let t:=3^(7*r+2)*v
  have h : mass B=2187*t := by
    rw [form,show 7*(r+1)+2=7+(7*r+2) by omega,pow_add]
    dsimp only [t];ring
  have bl:=low bin
  have ht : t < B := by unfold mass at h;omega
  let C:=B-t
  have step : Primitive B C := by dsimp only [Primitive,C];unfold mass at h;omega
  have strict : C < B := by dsimp only [C];unfold mass at h;omega
  have cform : mass C=2048*t := by dsimp only [mass,C];unfold mass at h;omega
  have tdiv : modulus∣t := by
    have div := (binary_iff B).mp bin
    rw [h] at div
    exact ((by decide : Nat.Coprime 2 2187).pow_left 118).dvd_of_dvd_mul_left div
  have cbin := (binary_iff C).mpr (cform ▸ dvd_mul_of_dvd_right tdiv 2048)
  have cu : ¬3∣2048*v := by
    intro h;exact unit ((by decide : Nat.Coprime 3 2048).dvd_of_dvd_mul_left h)
  exact ⟨C,step,strict,cbin,2048*v,cu,by rw [cform];dsimp only [t];ring⟩

private theorem nodal {r B} (bin : Binary B) (reserve : Reserve r B) (live : RowLive B) : Node B := by
  have bp:=profile bin reserve
  exact ⟨low bin,bp,live,membership (low bin) bp live,lower_wallet bin⟩

private theorem build {r B : ℕ} (bin : Binary B) (reserve : Reserve r B) (live : RowLive B) :
    ∃ Z, Chain r B Z ∧ ∀ W, ¬Primitive Z W := by
  induction r generalizing B with
  | zero =>
    refine ⟨B,.zero (nodal bin reserve live),?_⟩
    obtain ⟨t,unit,h⟩:=reserve
    change 139*B+482=9*t at h
    intro W step
    change 2187*W+482=2048*B at step
    apply unit
    refine ⟨81*(B-W),?_⟩
    omega
  | succ r ih =>
    obtain ⟨C,edge,less,phase,rest⟩:=next bin reserve
    have bn:=nodal bin reserve live
    have cp:=source_phase phase
    have path:=source_return edge (by have:=bn.large;omega) phase
    have head (i : ℕ) (small : i ≤ 12) : rowSource C ≤ T^[i] (rowSource C) :=
      prefix_no_drop (cp.of_dvd (pow_dvd_pow 2 (by omega : i ≤ 120))) (source_slopes ⟨i,by omega⟩)
    have width : (rowSource C).size ≤ (rowSource B).size :=
      Nat.size_le_size (by unfold rowSource;omega)
    obtain ⟨childLive,_,_,_⟩:=OriginalRowZeroInheritedCallback.row_zero (low phase) less bn.profile
      (profile phase rest) live path head (by omega)
    obtain ⟨Z,tail,stop⟩:=ih phase rest childLive
    exact ⟨Z,.succ bn ⟨edge,less,OriginalRowZeroInheritedCallback.direct_upper (by decide) path⟩ tail,stop⟩

theorem Chain.first {r B Z : ℕ} (h : Chain r B Z) : Node B := by cases h <;> assumption

theorem Chain.last {r B Z : ℕ} (h : Chain r B Z) : Node Z := by induction h <;> assumption

/-- The last upper arm reaches the first upper arm after exactly 11r
specified ordinary steps. The statement does not assert first contact. -/
theorem Chain.upper_return {r B Z : ℕ} (h : Chain r B Z) : T^[11*r] (upper Z)=upper B := by
  induction h with
  | zero => rfl
  | succ root step tail ih => rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,step.upper_return]

/-- The terminal row-zero source visits the initial upper arm itself. -/
theorem Chain.source_upper {r B Z : ℕ} (h : Chain r B Z) :
    T^[11*r+2] (rowSource Z)=upper B := by
  rw [iterate_add_apply,OriginalRowZeroInheritedCallback.source_upper,h.upper_return]

/-- Denominator-free centered balance over the whole primitive chain. -/
theorem Chain.balance {r B Z : ℕ} (h : Chain r B Z) :
    2187^r*mass Z=2048^r*mass B := by
  induction h with
  | zero => simp
  | @succ r B C Z _ step tail ih =>
    have e:=step.equation
    change 2187*C+482=2048*B at e
    have edge : 2187*mass C=2048*mass B := by unfold mass;omega
    calc
      2187^(r+1)*mass Z=2187*(2187^r*mass Z) := by rw [pow_succ];ac_rfl
      _=2187*(2048^r*mass C) := by rw [ih]
      _=2048^r*(2187*mass C) := by ac_rfl
      _=2048^(r+1)*mass B := by rw [edge,pow_succ];ac_rfl

theorem Chain.rates {r B Z : ℕ} (h : Chain r B Z) : 2187^r*Z ≤ 2048^r*B ∧ B ≤ 2^r*Z := by
  induction h with
  | zero => simp
  | @succ r B C Z _ edge tail ih =>
    have e:=edge.equation
    change 2187*C+482=2048*B at e
    have high:=tail.first.large
    have one : 2187*C ≤ 2048*B := by omega
    have two : B ≤ 2*C := by omega
    constructor
    · calc
        2187^(r+1)*Z=2187*(2187^r*Z) := by rw [pow_succ];ac_rfl
        _ ≤ 2187*(2048^r*C) := Nat.mul_le_mul_left _ ih.1
        _=2048^r*(2187*C) := by ac_rfl
        _ ≤ 2048^r*(2048*B) := Nat.mul_le_mul_left _ one
        _=2048^(r+1)*B := by rw [pow_succ];ac_rfl
    · calc B ≤ 2*C := two
           _ ≤ 2*(2^r*Z) := Nat.mul_le_mul_left _ ih.2
           _=2^(r+1)*Z := by rw [pow_succ];ac_rfl

/-- The last parent can exceed any prescribed cutoff and admits no further
integral primitive step. Every displayed node is genuinely row-zero sparse. -/
theorem cofinal (r N : ℕ) : ∃ B Z, N < B ∧ N < Z ∧ Chain r B Z ∧ ∀ W, ¬Primitive Z W := by
  obtain ⟨B,big,phase,res,old⟩:=cofinal_start r (2^r*N)
  obtain ⟨Z,h,stop⟩:=build phase res old
  have np:=(Nat.le_mul_of_pos_left N (by positivity : 0 < (2:ℕ)^r)).trans_lt big
  have last:=Nat.lt_of_mul_lt_mul_left (big.trans_le h.rates.2)
  exact ⟨B,Z,np,last,h,stop⟩

/-- Any price proof for the terminal row source gives a literal paid
ancestor of the initial upper arm at the indicated ordinary clock. -/
theorem Chain.source_wallet {r B Z : ℕ} (h : Chain r B Z) (price : 196609*rowSource Z ≤ B) :
    Affordable B (upper B) := by
  have positive : 0 < rowSource Z := by have:=h.last.large;unfold rowSource;omega
  exact ⟨rowSource Z,positive,price,11*r+2,0,h.source_upper⟩

/-- The terminal upper itself is a paid ordinary ancestor at the initial
parent's exact numerical interval. -/
theorem Chain.terminal_wallet {r B Z : ℕ} (h : Chain r B Z)
    (price : 196609*9*2048^r ≤ 2187^r) : 0 < upper Z ∧ 196609*(upper Z) ≤ B ∧ Affordable B (upper B) := by
  have paid : 196609*(9*Z) ≤ B := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2048:ℕ)^r)
    calc 2048^r*(196609*(9*Z))=(196609*9*2048^r)*Z := by ac_rfl
         _ ≤ 2187^r*Z := Nat.mul_le_mul_right _ price
         _ ≤ 2048^r*B := h.rates.1
  have positive : 0 < upper Z := by have:=h.last.large;unfold upper;omega
  have fee := (Nat.mul_le_mul_left 196609 (Nat.sub_le (9*Z) 1)).trans paid
  exact ⟨positive,fee,upper Z,positive,fee,11*r,0,h.upper_return⟩

theorem Chain.wallets {r B Z : ℕ} (h : Chain r B Z) (price : 196609*9*2048^r ≤ 2187^r) :
    Affordable B B ∧ Affordable B (upper B) :=
  ⟨OriginalRowZeroInheritedCallback.affordable_of_forward (X:=B) (i:=118) rfl h.first.lower.1 h.first.lower.2.le,
    (h.terminal_wallet price).2.2⟩

theorem Chain.callback {r B Z : ℕ} (h : Chain r B Z) (price : 196609*9*2048^r ≤ 2187^r)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨low,high⟩:=h.wallets price
  exact (low.label h.first.sparse inv below).trans (high.label h.first.sparse inv below).symm

/-- Fable's original sampled child ray carries two remaining ternary
factors; the additional trit in that parametrization prevents a second step. -/
theorem sampled_stops (u W : ℕ) : ¬Primitive (OriginalRowZeroTwelveReturn.C u) W := by
  intro e
  change 2187*W+482=2048*(1003546+884736*u) at e
  omega

#print axioms cofinal
#print axioms Chain.balance
#print axioms Chain.source_upper
#print axioms Chain.source_wallet
#print axioms Chain.terminal_wallet
#print axioms Chain.wallets
#print axioms Step.rank
#print axioms Step.callback
#print axioms Chain.callback
#print axioms sampled_stops

end CollatzConjecture.OriginalRowZeroPrimitiveChains
