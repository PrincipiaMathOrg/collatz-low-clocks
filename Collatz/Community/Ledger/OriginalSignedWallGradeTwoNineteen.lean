import Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass

/-! # A strict original-pair descent from the second grade-two sector

The relation 512Y − 89 = 3^h t turns a four-step entrance, an all-odd
tower and a nine-step exit into a direct crossed return from the smaller
parent. The height is arbitrary, with one ternary input class per height.
-/
namespace CollatzConjecture.OriginalSignedWallGradeTwoNineteen

open Function
open OriginalSinglePairReduction (Coupled Invariant upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private line from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private cost from Collatz.Community.Ledger.OriginalSignedWallExitIteration
local notation "T" => shortcutStep

def Address (h Y : ℕ) : Prop :=
  2^h*(512*Y) ≡ 2^h*89+8*3^h [MOD 3^(h+3)]

theorem address_class (h : ℕ) :
    ∃ b<3^(h+3), ∀ Y, Address h Y ↔ Y ≡ b [MOD 3^(h+3)] := by
  have cp : Nat.Coprime 3 (2^h*512) :=
    ((by decide : Nat.Coprime 3 2).pow_right h).mul_right (by decide)
  obtain ⟨b,small,select⟩:=linear_class (p:=3^(h+3)) (a:=2^h*512) (b:=0)
    (t:=2^h*89+8*3^h) (by positivity) (cp.pow_left _)
  exact ⟨b,small,fun Y=>by simpa only [Address,zero_add,Nat.mul_assoc] using select Y⟩

private theorem unit {h Y : ℕ} (a : Address h Y) : 512*Y ≡ 89 [MOD 3^h] := by
  have z : 8*3^h ≡ 0 [MOD 3^h] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have down:=a.of_dvd (pow_dvd_pow 3 (show h≤h+3 by omega))
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow h h)
  exact down.trans (by simpa only [Nat.add_zero] using z.add_left (2^h*89))

theorem sector {h Y : ℕ} (room : 3≤h) (a : Address h Y) : Y%27=19 := by
  have r : 512*Y ≡ 512*19 [MOD 27] :=
    ((unit a).of_dvd (pow_dvd_pow 3 room)).trans (by decide +kernel)
  exact Nat.ModEq.cancel_left_of_coprime (by decide : (27:ℕ).Coprime 512) r

private theorem unpack {h Y : ℕ} (room : 3≤h) (a : Address h Y) :
    ∃ t>0, 512*Y=3^h*t+89 ∧ 2^h*t ≡ 8 [MOD 27] := by
  have rem:=sector room a
  have val : (512*Y-89)+89=512*Y := Nat.sub_add_cancel (by omega)
  have u : (512*Y-89)+89 ≡ 0+89 [MOD 3^h] := by rw [val,zero_add];exact unit a
  obtain ⟨t,eqn⟩:=Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 89 u)
  have y : 512*Y=3^h*t+89 := by rw [←eqn,val]
  have loc : 3^h*(2^h*t)+2^h*89 ≡ 3^h*8+2^h*89 [MOD 3^h*27] := by
    unfold Address at a
    rw [y,pow_add (3:ℕ) h 3,show 2^h*(3^h*t+89)=3^h*(2^h*t)+2^h*89 by ring,
      show 2^h*89+8*3^h=3^h*8+2^h*89 by ring] at a
    exact a
  have p : 2^h*t ≡ 8 [MOD 27] := Nat.ModEq.mul_left_cancel' (by positivity : 3^h≠0)
    (Nat.ModEq.add_right_cancel' (2^h*89) loc)
  have tp : 0<t := by
    rcases Nat.eq_zero_or_pos t with z|good
    · rw [z,Nat.mul_zero,Nat.zero_add] at y
      omega
    · exact good
  exact ⟨t,tp,y,p⟩

private theorem first_four {W u : ℕ} (form : 3*W+5=16*u) :
    T^[4] W=9*u-1 ∧ T^[4] (upper W)=3*u-1 := by
  let k:=W/16
  have w : W=9+16*k := by dsimp only [k];omega
  have p : u=2+3*k := by omega
  rw [w,p]
  constructor
  · rw [line (by decide : 2^4∣16),show T^[4] 9=17 by decide +kernel,
      show shortcutSlope 4 9*(16/2^4)=27 by decide +kernel];omega
  · change T^[4] (9*(9+16*k)-1)=_
    rw [show 9*(9+16*k)-1=80+144*k by omega,line (by decide : 2^4∣144),
      show T^[4] 80=5 by decide +kernel,show shortcutSlope 4 80*(144/2^4)=9 by decide +kernel];omega

private theorem last_nine {a Y : ℕ} (form : 27*a+89=512*Y) :
    T^[9] (3*a-1)=upper Y ∧ T^[9] (a-1)=Y := by
  have z : 27*a+89 ≡ 0 [MOD 512] := Nat.modEq_zero_iff_dvd.mpr ⟨Y,form⟩
  have equal := z.trans (by decide +kernel : 0 ≡ 27*357+89 [MOD 512])
  have rem : a%512=357 := Nat.ModEq.cancel_left_of_coprime (by decide : (512:ℕ).Coprime 27)
    (Nat.ModEq.add_right_cancel' 89 equal)
  let k:=a/512
  have repr : a=357+512*k := by dsimp only [k];omega
  have y : Y=19+27*k := by omega
  rw [repr,y]
  constructor
  · unfold upper
    rw [show 3*(357+512*k)-1=1070+1536*k by omega,line (by decide : 2^9∣1536),
      show T^[9] 1070=170 by decide +kernel,show shortcutSlope 9 1070*(1536/2^9)=243 by decide +kernel];omega
  · rw [show 357+512*k-1=356+512*k by omega,line (by decide : 2^9∣512),
      show T^[9] 356=19 by decide +kernel,show shortcutSlope 9 356*(512/2^9)=27 by decide +kernel]

/-- Both arms reach the opposite original starts at the same clock. -/
theorem crossed {h W Y t : ℕ} (enough : 4≤h) (pos : 0<t)
    (w : 3*W+5=2^h*t) (y : 512*Y=3^h*t+89) :
    T^[h+9] W=upper Y ∧ T^[h+9] (upper W)=Y := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le enough
  have w' : 3*W+5=16*(2^n*t) := by rw [w,pow_add];ring
  obtain ⟨l,r⟩:=first_four w'
  let a:=3^n*(3*t)
  have y' : 27*a+89=512*Y := by rw [y,pow_add];dsimp only [a];ring
  obtain ⟨ll,rr⟩:=last_nine y'
  have lift (x j : ℕ) (jp : 0<j) (head : T^[4] x=j*(2^n*t)-1) :
      T^[n+4] x=3^n*(j*t)-1 := by
    rw [iterate_add_apply,head,show j*(2^n*t)=2^n*(j*t) by ring,
      TriplingProfile214ThickOriginalS.odd_run_endpoint n (j*t) (by positivity)]
  have left : T^[n+4] W=3*a-1 := (lift W 9 (by decide) l).trans (by dsimp only [a];ring_nf)
  have right : T^[n+4] (upper W)=a-1 := lift (upper W) 3 (by decide) r
  rw [show 4+n+9=9+(n+4) by omega,iterate_add_apply T 9 (n+4) W,
    iterate_add_apply T 9 (n+4) (upper W),left,right]
  exact ⟨ll,rr⟩

private theorem rate {h : ℕ} (deep : 13≤h) : 512*2^h<3*3^h := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le deep
  calc _=(512*2^13)*2^n := by rw [pow_add];ring
       _<(3*3^13)*2^n := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
       _≤(3*3^13)*3^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
       _=_ := by rw [pow_add];ring

structure Child (h Y W : ℕ) : Prop where
  control : ∃ t>0, 512*Y=3^h*t+89 ∧ 3*W+5=2^h*t ∧ 2^h*t ≡ 8 [MOD 27]
  smaller : W<Y
  profile : W%144=73
  lower : T^[h+9] W=upper Y
  upper_arm : T^[h+9] (upper W)=Y

theorem Child.coupled {h Y W : ℕ} (e : Child h Y W) : Coupled Y W :=
  .inr ⟨⟨0,h+9,e.upper_arm.symm⟩,⟨0,h+9,e.lower.symm⟩⟩

theorem Child.balance {h Y W : ℕ} (e : Child h Y W) :
    3^(h+1)*W+(5*3^h+89*2^h)=2^(h+9)*Y := by
  obtain ⟨t,_,y,w,_⟩:=e.control
  calc _=3^h*(3*W+5)+89*2^h := by rw [pow_succ];ring
       _=2^h*(3^h*t+89) := by rw [w];ring
       _=_ := by rw [←y,pow_add];ring

theorem of_address {h Y : ℕ} (deep : 13≤h) (a : Address h Y) : ∃ W, Child h Y W := by
  obtain ⟨t,tp,y,rem⟩:=unpack (by omega) a
  have eqn:=Nat.mod_add_div (2^h*t) 27
  have ph : (2^h*t)%27=8 := rem
  rw [ph] at eqn
  let W:=1+9*((2^h*t)/27)
  have w : 3*W+5=2^h*t := by dsimp only [W];omega
  have small : W<Y := by
    have sharp : 512*(3*W+5)<3*(3^h*t) := calc
      _=(512*2^h)*t := by rw [w];ring
      _<(3*3^h)*t := Nat.mul_lt_mul_of_pos_right (rate deep) tp
      _=_ := by ring
    omega
  have div : 16∣2^h*t := (pow_dvd_pow 2 (show 4≤h by omega)).trans (dvd_mul_right _ _)
  have mod16 : W%16=9 := by obtain ⟨v,vv⟩:=div;omega
  have mod9 : W%9=1 := by dsimp only [W];omega
  obtain ⟨l,r⟩:=crossed (by omega) tp w y
  exact ⟨W,⟨⟨t,tp,y,w,rem⟩,small,by omega,l,r⟩⟩

/-- For an admitted proposed child, the cleared affine identity alone
supplies the ordinary crossed return and the strict numerical descent. -/
theorem of_balance {h Y W : ℕ} (deep : 13≤h) (admitted : W%9=1)
    (eqn : 3^(h+1)*W+(5*3^h+89*2^h)=2^(h+9)*Y) : Child h Y W := by
  have ph : 3*W+5 ≡ 8 [MOD 27] := ((show W ≡ 1 [MOD 9] from admitted).mul_left' 3).add_right 5
  have form : 2^h*(512*Y)=3^h*(3*W+5)+2^h*89 := calc
    _=2^(h+9)*Y := by rw [pow_add];ring
    _=_ := eqn.symm.trans (by rw [pow_succ];ring)
  have a : Address h Y := by
    unfold Address
    rw [form,pow_add (3:ℕ) h 3,show 2^h*89+8*3^h=3^h*8+2^h*89 by ring]
    exact (ph.mul_left' (3^h)).add_right _
  obtain ⟨u,e⟩:=of_address deep a
  have same : u=W := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^(h+1))
    (Nat.add_right_cancel (e.balance.trans eqn.symm))
  exact same ▸ e

theorem Child.valuations {h Y W : ℕ} (e : Child h Y W) :
    (512*Y-89).factorization 3=h ∧ (3*W+5).factorization 2=h := by
  obtain ⟨t,tp,y,w,ph⟩:=e.control
  have odd : ¬2∣t := by
    rintro ⟨v,eqn⟩
    have bad : 512*Y=2*(3^h*v)+89 := by rw [y,eqn];ring
    omega
  have unit3 : ¬3∣t := by
    intro div
    have z : 2^h*t ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr (div.trans (dvd_mul_left _ _))
    exact (by decide : ¬8 ≡ 0 [MOD 3]) ((ph.of_dvd (by decide : 3∣27)).symm.trans z)
  rw [y,Nat.add_sub_cancel,w,Nat.factorization_mul (by positivity) tp.ne',
    Nat.factorization_mul (by positivity) tp.ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_pow_self (by decide : Nat.Prime 3),Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd odd,Nat.factorization_eq_zero_of_not_dvd unit3]
  simp

theorem Child.original_rank {h Y W : ℕ} (e : Child h Y W) (odd : Y%16=15) :
    ¬S W ∧ V W=tariff*W ∧ V W<V Y := by
  have ns : ¬S W := by
    intro inside
    have a:=TriplingOneFamilySparseRequests.sparse_profile inside
    have b:=e.profile
    omega
  have val : V W=tariff*W := by unfold V TriplingOneFamilySparseRequests.rank;exact ite_eq_right ns
  exact ⟨ns,val,by rw [val,(OriginalSignedWallExitIteration.outside odd).2];exact Nat.mul_lt_mul_of_pos_left e.smaller (by decide)⟩

/-- At height 49 the new contraction by itself pays the full original
tariff from the numerical input, independently of all previous lengths. -/
theorem Child.full_price {h Y W : ℕ} (e : Child h Y W) (room : 49≤h) : tariff*W<Y := by
  have price : tariff*2^(h+9)<3^(h+1) := by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le room
    calc _=(tariff*2^58)*2^n := by rw [show 49+n+9=58+n by omega,pow_add];ring
         _<3^50*2^n := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
         _≤3^50*3^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
         _=_ := by rw [show 49+n+1=50+n by omega,pow_add]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(h+9))
  calc _=(tariff*2^(h+9))*W := by ring
       _≤3^(h+1)*W := Nat.mul_le_mul_right _ price.le
       _<3^(h+1)*W+(5*3^h+89*2^h) := Nat.lt_add_of_pos_right (by positivity)
       _=_ := e.balance

theorem Child.outer_ranks {d k w B C Z Y W r h : ℕ} (e : Child h Y W)
    (first : ExactChain d k w B C Z) (second : TerminalRun r Z Y) (room : 49≤h) :
    V W<V B ∧ V W<V C := by
  have phase : Y%16=15 := by have := second.profile;omega
  have small : tariff*W<C :=
    ((e.full_price room).trans second.run.last.2.1).trans_le first.run.le
  have rb : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse first.first.parent_sparse
  have rc : V C=C := TriplingOneFamilySparseRequests.rank_at_sparse first.first.child_sparse
  rw [(e.original_rank phase).2.1,rb,rc]
  exact ⟨small.trans first.first.same_pair.smaller,small⟩

/-- One ordinary comparison at W discharges the original Below
callback even when the penultimate endpoint is too expensive. -/
theorem Child.callback {d k w B C Z Y W r h : ℕ} (e : Child h Y W)
    (first : ExactChain d k w B C Z) (second : TerminalRun r Z Y) (room : 49≤h)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P B) : P B ↔ P (upper B) := by
  have profile:=e.profile
  exact (((second.original first).1.trans e.coupled).agreement inv).mpr
    (below W (by omega) (by omega) (e.outer_ranks first second room).1)

private theorem grade_of_sector {Y : ℕ} (res : Y%27=19) : OriginalSignedWallExitIteration.grade Y=2 := by
  have mark : OriginalSignedWallExitIteration.centered Y ≡ 18 [MOD 27] :=
    (((show Y ≡ 19 [MOD 27] from res).mul_left 88519643).add_right 1355769307).trans (by decide +kernel)
  have le := (cost Y 2).mp (Nat.modEq_zero_iff_dvd.mp
    ((mark.of_dvd (by decide : 3^2∣27)).trans (by decide +kernel)))
  have hi : ¬3≤OriginalSignedWallExitIteration.grade Y := by
    intro fit
    exact (by decide : ¬18 ≡ 0 [MOD 27]) (mark.symm.trans (Nat.modEq_zero_iff_dvd.mpr ((cost Y 3).mpr fit)))
  omega

/-- The strict third descent occurs on genuine sparse inputs for any
previous pair of lengths, independently chosen third height and requested
outer meeting delay. The new child is strictly earlier at the full tariff. -/
theorem cofinal (d k r h N L : ℕ) (outer : 244≤d) (deep : 13≤h) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y W, L<B ∧ ExactChain d k w B C Z ∧ Apart B N ∧
      TerminalRun r Z Y ∧ Y%27=19 ∧ Child h Y W ∧ Coupled B W ∧ V W<V Y ∧ L<W := by
  obtain ⟨b,_,test⟩:=address_class h
  have gb:=grade_of_sector (sector (by omega) ((test b).mpr (Nat.ModEq.refl b)))
  let bound:=3^h*(3*L+5)+L+89
  have below : L≤bound := by dsimp only [bound];omega
  obtain ⟨w,large,odd,B,C,Z,Y,outerLarge,first,apart,tail,lastLarge,res⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k r (h+3) b N bound outer (by omega) gb
  have a:=(test Y).mpr res
  obtain ⟨W,e⟩:=of_address deep a
  have start : Y%16=15 := by have := tail.profile;omega
  have finalSize : L<W := by
    by_contra! bad
    obtain ⟨t,_,y,wf,_⟩:=e.control
    have small : t≤3*L+5 := calc
      _≤2^h*t := Nat.le_mul_of_pos_left _ (by positivity)
      _=3*W+5 := wf.symm
      _≤_ := by omega
    have scaled:=Nat.mul_le_mul_left (3^h) small
    dsimp only [bound] at lastLarge
    omega
  exact ⟨w,below.trans_lt large,odd,B,C,Z,Y,W,below.trans_lt outerLarge,first,apart,tail,sector (by omega) a,e,
    (tail.original first).1.trans e.coupled,(e.original_rank start).2.2,finalSize⟩

#print axioms crossed
#print axioms Child.valuations
#print axioms Child.callback
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallGradeTwoNineteen
