import Collatz.Community.Ledger.OriginalPairDoublingTransfer
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff
import Collatz.Community.Ledger.TowerDescentPlacement

/-! # Three ordinary inverse returns with any number of common odd steps

Twelve steps from one of three child progressions give two values whose
successors after adding one have ratio 9 or 3. A common block of n odd
steps preserves this ratio. The last five steps reach the two actual
starting values of the parent, in opposite order. All conditions on the
parent reduce to one ternary digit string, with no binary restriction.
-/
namespace CollatzConjecture.OriginalElasticInversePair

open Function
open OriginalSinglePairReduction (Coupled upper Invariant)
open TriplingProfile214ThickOriginalS (T odd_run_endpoint)
open OneFamilyChainEndToEnd (V)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff

inductive Branch | one | two | three deriving DecidableEq

def base : Branch→ℕ | .one=>34975 | .two=>29935 | .three=>35497
def headMass : Branch→ℕ | .one=>1512675 | .two=>1294704 | .three=>1535274
def ratio : Branch→ℕ | .one=>9 | .two=>9 | .three=>3
def intercept : Branch→ℕ | .one=>200475 | .two=>212139 | .three=>295245
def child (b : Branch) (t : ℕ) := base b+36864*t

def Address (b : Branch) (n Y : ℕ) : Prop :=
  2^n*(32*Y) ≡ 2^n*5+3^n*headMass b [MOD 3^(n+13)]

/-- Each choice selects one, and only one, ternary class at its stated
precision. -/
theorem address_class (b : Branch) (n : ℕ) :
    ∃ a<3^(n+13), ∀ Y, Address b n Y ↔ Y≡a [MOD 3^(n+13)] := by
  obtain ⟨a,small,select⟩:=linear_class (p:=3^(n+13)) (a:=2^(n+5)) (b:=0)
    (t:=2^n*5+3^n*headMass b) (by positivity) ((by decide : Nat.Coprime 3 2).pow _ _)
  refine ⟨a,small,fun Y=>?_⟩
  simpa only [Address,pow_add (2:ℕ) n 5,show (2:ℕ)^5=32 by decide,Nat.zero_add,Nat.mul_assoc] using select Y

theorem Address.mod27 {b : Branch} {n Y : ℕ} (h : Address b n Y) : Y≡1 [MOD 27] := by
  have dh : 27∣headMass b := by cases b <;> decide
  have phase:=h.of_dvd (pow_dvd_pow 3 (by omega : 3≤n+13))
  have zero : 3^n*headMass b ≡ 0 [MOD 27] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dh _)
  have same : 2^n*(32*Y) ≡ 2^n*32 [MOD 27] := phase.trans <|
    ((Nat.ModEq.refl (2^n*5)).add zero).trans (by
      rw [Nat.add_zero];exact (show 5 ≡ 32 [MOD 27] by decide).mul_left _)
  have l:=Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 27 2).pow_right n) same
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 27 32) (by simpa using l)

private theorem select_index {b : Branch} {n Y : ℕ} (h : Address b n Y) :
    ∃ t, 2^n*(32*Y-5)=3^n*(headMass b+3^13*t) := by
  have phase:=h.mod27
  have pos : 5≤32*Y := by change Y%27=1 at phase;omega
  have exact : 2^n*(32*Y-5) ≡ 3^n*headMass b [MOD 3^(n+13)] := by
    apply Nat.ModEq.add_left_cancel' (2^n*5)
    rw [←Nat.mul_add,show 5+(32*Y-5)=32*Y by omega];exact h
  have small : 3^n*headMass b<3^(n+13) := by
    rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by cases b <;> decide) (by positivity)
  have rem : (2^n*(32*Y-5))%(3^(n+13))=3^n*headMass b := by
    change _=(3^n*headMass b)%(3^(n+13)) at exact
    simpa only [Nat.mod_eq_of_lt small] using exact
  obtain ⟨t,ht⟩ : ∃ t,2^n*(32*Y-5)=3^n*headMass b+3^(n+13)*t :=
    ⟨_,by simpa only [rem] using (Nat.mod_add_div (2^n*(32*Y-5)) (3^(n+13))).symm⟩
  exact ⟨t,by rw [ht,pow_add (3:ℕ) n 13];ring⟩

private theorem heads (b : Branch) (t : ℕ) :
    T^[12] (child b t)+1=headMass b+3^13*t ∧
    ratio b*(T^[12] (upper (child b t))+1)=headMass b+3^13*t := by
  have bp : 0<base b := by cases b <;> decide
  unfold child upper
  rw [positive_upper bp,line (by decide : 2^12∣36864),line (by decide : 2^12∣9*36864)]
  have nums : T^[12] (base b)+1=headMass b ∧
      ratio b*(T^[12] (9*base b-1)+1)=headMass b ∧
      shortcutSlope 12 (base b)*(36864/2^12)=3^13 ∧
      ratio b*(shortcutSlope 12 (9*base b-1)*(9*36864/2^12))=3^13 := by cases b <;> decide +kernel
  obtain ⟨lo,hi,sl,su⟩:=nums
  constructor
  · rw [sl,←lo];ring
  · calc _=ratio b*(T^[12] (9*base b-1)+1)+
          (ratio b*(shortcutSlope 12 (9*base b-1)*(9*36864/2^12)))*t := by ring
         _=_ := by rw [hi,su]

private theorem finish {b : Branch} {Y v : ℕ} (phase : Y≡1 [MOD 9]) (eqn : ratio b*v+5=32*Y) :
    T^[5] (ratio b*v-1)=upper Y ∧ T^[5] (v-1)=Y := by
  let a:=Y/9
  have pos : Y=1+9*a := by change Y%9=1 at phase;dsimp only [a];omega
  have L : ratio b*v-1=26+288*a := by omega
  have low : T^[5] (ratio b*v-1)=upper Y := by
    rw [L,line (by decide : 2^5∣288),show T^[5] 26=8 by decide,
      show shortcutSlope 5 26*(288/2^5)=81 by decide];unfold upper;omega
  refine ⟨low,?_⟩
  rcases (show ratio b=9 ∨ ratio b=3 by cases b <;> decide) with nine|three
  · rw [nine] at eqn
    rw [show v-1=2+32*a by omega,line (by decide : 2^5∣32),show T^[5] 2=1 by decide,
      show shortcutSlope 5 2*(32/2^5)=9 by decide,pos]
  · rw [three] at eqn
    rw [show v-1=8+96*a by omega,line (by decide : 2^5∣96),show T^[5] 8=1 by decide,
      show shortcutSlope 5 8*(96/2^5)=9 by decide,pos]

/-- A literal return from both arms of the one smaller parent, with
the same clock on both arms and no advance at the larger parent. -/
structure Return (n Y C : ℕ) : Prop where
  positive : 0<C
  admitted : C%9=1
  smaller : C<Y
  rate : (3^(n+11))*C<(2^(n+17))*Y
  lower : T^[n+17] C=upper Y
  upper_arm : T^[n+17] (upper C)=Y

theorem Return.coupled {n Y C : ℕ} (p : Return n Y C) : Coupled Y C :=
  .inr ⟨⟨0,n+17,p.upper_arm.symm⟩,⟨0,n+17,p.lower.symm⟩⟩

theorem at_index {b : Branch} {n Y t : ℕ} (address : Address b n Y)
    (eqn : 2^n*(32*Y-5)=3^n*(headMass b+3^13*t)) : Return n Y (child b t) := by
  obtain ⟨lo,hi⟩:=heads b t
  let S:=T^[12] (upper (child b t))+1
  have mult : (3^n*ratio b)*S=2^n*(32*Y-5) := by
    rw [Nat.mul_assoc,show ratio b*S=headMass b+3^13*t from hi,eqn]
  have cop : (2^n).Coprime (3^n*ratio b) := ((by decide : Nat.Coprime 2 3).pow n n).mul_right
    ((show Nat.Coprime 2 (ratio b) by cases b <;> decide).pow_left n)
  obtain ⟨w,ew⟩:=cop.dvd_of_dvd_mul_left (show 2^n∣(3^n*ratio b)*S from ⟨_,mult⟩)
  have wp : 0<w := by
    by_contra! zero
    have bad : S=0 := by rw [ew,show w=0 by omega,Nat.mul_zero]
    dsimp only [S] at bad
    omega
  have lowHead : T^[12] (child b t)=2^n*(ratio b*w)-1 := by
    have same:=lo.trans hi.symm
    change T^[12] (child b t)+1=ratio b*S at same
    rw [ew,show ratio b*(2^n*w)=2^n*(ratio b*w) by ring] at same;omega
  have highHead : T^[12] (upper (child b t))=2^n*w-1 := by dsimp only [S] at ew;omega
  have source : ratio b*(3^n*w)=32*Y-5 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^n) <| calc
    _=(3^n*ratio b)*S := by rw [ew];ring
    _=_ := mult
  have phase:=address.mod27
  have yPos : 5≤32*Y := by change Y%27=1 at phase;omega
  have endWord:=finish (b:=b) (phase.of_dvd (by decide : 9∣27)) (by omega : ratio b*(3^n*w)+5=32*Y)
  have rpos : 0<ratio b := by cases b <;> decide
  have ordinary : T^[n+17] (child b t)=upper Y ∧ T^[n+17] (upper (child b t))=Y := by
    rw [show n+17=5+(n+12) by omega]
    simpa only [iterate_add_apply T 5 (n+12),iterate_add_apply T n 12,lowHead,highHead,
      odd_run_endpoint _ _ (Nat.mul_pos rpos wp),odd_run_endpoint _ _ wp,
      show 3^n*(ratio b*w)=ratio b*(3^n*w) by ring] using endWord
  have form : 3^11*child b t+intercept b=2^12*(headMass b+3^13*t) := by
    cases b <;> dsimp only [child,base,intercept,headMass] <;> ring
  have rate : 3^(n+11)*child b t<2^(n+17)*Y := calc
    _=3^n*(3^11*child b t) := by rw [pow_add];ring
    _<3^n*(3^11*child b t+intercept b) := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_add_of_pos_right (by cases b <;> decide)) (by positivity)
    _=2^12*(3^n*(headMass b+3^13*t)) := by rw [form];ring
    _=2^12*(2^n*(32*Y-5)) := by rw [eqn]
    _≤2^(n+17)*Y := by rw [pow_add];calc
      _≤2^12*(2^n*(32*Y)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _=_ := by ring
  have contract : 2^(n+17)≤3^(n+11) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) _) (by decide)
  refine ⟨?_,?_,Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ contract).trans_lt rate),rate,ordinary.1,ordinary.2⟩
  · unfold child;exact Nat.add_pos_left (by cases b <;> decide) _
  · unfold child;rw [Nat.add_mod,Nat.mul_mod,show 36864%9=0 by decide,Nat.zero_mul];cases b <;> rfl

theorem descend {b : Branch} {n Y : ℕ} (address : Address b n Y) :
    ∃ t, Return n Y (child b t) := by
  obtain ⟨t,eqn⟩:=select_index address
  exact ⟨t,at_index address eqn⟩

/-- Thirty-five common odd steps pay the full paper tariff even when
the larger parent is sparse. -/
theorem Return.full_cost {n Y C : ℕ} (p : Return n Y C) (long : 35≤n) : 1769481*C<Y := by
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le long
  have shrink : 1769481*2^(n+17)≤3^(n+11) := by
    rw [er,show 35+r+17=52+r by omega,show 35+r+11=46+r by omega,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)
  exact Nat.lt_of_mul_lt_mul_left (a:=2^(n+17)) <| calc
    _=(1769481*2^(n+17))*C := by ring
    _≤3^(n+11)*C := Nat.mul_le_mul_right _ shrink
    _<_ := p.rate

theorem Return.full_price {n Y C : ℕ} (p : Return n Y C) (long : 35≤n) : V C<V Y :=
  (rank_bounds C).2.trans_lt ((p.full_cost long).trans_le (rank_bounds Y).1)

#print axioms descend
#print axioms Return.full_price
end CollatzConjecture.OriginalElasticInversePair
