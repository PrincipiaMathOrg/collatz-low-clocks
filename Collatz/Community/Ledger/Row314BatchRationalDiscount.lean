import Collatz.Community.Ledger.Row314BatchRationalPhase

namespace CollatzConjecture.Row314BatchRationalDiscount

open Row314BatchRationalReturns (Returns arm)
open Row314BatchRetainedShield (stock K)
open Row314BatchShieldCrossed (cost)
open Row314TwoFamilyIndependentPointed (fee)
open Row314CommonRank (Paid parent)
open ThreeRow224Closed (scale)
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private start from Collatz.Community.Ledger.Row314BatchRationalPhase

set_option exponentiation.threshold 3000
set_option maxHeartbeats 2000000

abbrev cap : ℕ := 2^1137

/-- A uniform ceiling for the helper on every physical height-one ray. -/
theorem upper_price (extra : ℕ → Prop) {x : ℕ} (one : x%576=82) :
    cost extra x ≤ cap*x := by
  have addr : x=parent (2*(x/576)) := by unfold parent; omega
  have live : ThreeRow224Price.Live x := by
    rw [addr]
    exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  have value : stock x=fee x*x := ThreeRow314Price.at_open314 live (by omega)
  have price : fee x ≤ 2^807 := (tariff.bounded _).trans (by decide +kernel)
  have reserve : K ≤ 2^330 := by decide +kernel
  apply (Row314BatchMixedPrice.ceiling extra x).trans
  rw [value,←Nat.mul_assoc,show cap=2^330*2^807 by decide +kernel]
  exact Nat.mul_le_mul_right x (Nat.mul_le_mul reserve price)

/-- Any start and slopes with a strict fee margin have an affordable tail. -/
private theorem tail {b c db dc : ℕ} (gap : cap*dc<db) :
    ∃ n : ℕ, ∀ z : ℕ, cap*(c+dc*(n+z))<b+db*(n+z) := by
  refine ⟨cap*c+1,?_⟩
  intro z
  let t := cap*c+1+z
  have slope := Nat.mul_le_mul_right t (show cap*dc+1≤db from gap)
  rw [Nat.add_mul,Nat.one_mul] at slope
  change cap*(c+dc*t)<b+db*t
  rw [Nat.mul_add,←Nat.mul_assoc]
  have head : cap*c<t := by dsimp only [t]; omega
  omega

/-- A rational return with enough contraction absorbs every possible price
    change between two height-one points. Only the physical phase is needed. -/
theorem of_margin {a s j p o : ℕ} {d k : ℤ}
    (odd : d%2=1) (pos : 0<d) (slope : d=(2:ℤ)^p-3^o)
    (margin : cap*3^o<2^p)
    (lower : Returns d (d*(a:ℤ)+(s:ℤ)*k) j p o)
    (upper : Returns d (9*(d*(a:ℤ)+(s:ℤ)*k)-d) j p o)
    (apos : 0<a) (step : 0<s) (ray : ∀ t, (a+s*t)%576=82) :
    ∃ u : ℕ, ∀ z h : ℕ, parent h=a+s*(u+2^(j+p)*z) →
      ∀ extra : ℕ → Prop, Paid (cost extra) h := by
  obtain ⟨u,w,wp,bounded,eq⟩ := start (k:=k) (j:=j) odd pos slope
  let v := u-2^j*w
  have split : v+2^j*w=u := Nat.sub_add_cancel bounded
  let A := d*(a:ℤ)+(s:ℤ)*k
  let lo := 2^j*3^o
  let hi := 2^(j+p)
  have scaled : cap*(s*lo)<s*hi := by
    dsimp only [lo,hi]
    rw [pow_add]
    calc
      cap*(s*(2^j*3^o)) = (s*2^j)*(cap*3^o) := by ring
      _ < (s*2^j)*2^p := Nat.mul_lt_mul_of_pos_left margin (by positivity)
      _ = _ := by ring
  obtain ⟨n,price⟩ := tail (b:=a+s*u) (c:=a+s*v) scaled
  refine ⟨u+hi*n,?_⟩
  intro z h atH extra
  let t := n+z
  let b := a+s*(u+hi*t)
  let c := a+s*(v+lo*t)
  let y : ℤ := (s:ℤ)*((w:ℤ)+d*(t:ℤ))
  have addr : parent h=b := by rw [atH]; dsimp only [b,hi,t]; ring
  have cheaper : cost extra c<cost extra b := by
    have fit : cap*c<b := by
      dsimp only [b,c,t]
      convert price z using 1 <;> ring
    exact ((upper_price extra (ray _)).trans_lt fit).trans_le
      (Row314BatchMixedPrice.physical extra (ray _))
  have vcast : (v:ℤ)+(2:ℤ)^j*(w:ℤ)=(u:ℤ) := by exact_mod_cast split
  have B : d*(b:ℤ)=A+2^(j+p)*y := by
    dsimp only [A,b,y,hi]; push_cast
    linear_combination (s:ℤ)*eq
  have C : d*(c:ℤ)=A+2^j*(3^o*y) := by
    dsimp only [A,c,y,lo]; push_cast
    rw [pow_add] at eq
    linear_combination (s:ℤ)*eq + (s:ℤ)*d*vcast - (s:ℤ)*(2:ℤ)^j*(w:ℤ)*slope
  have cp : 0<c := Nat.add_pos_left apos _
  have bp : 0<b := Nat.add_pos_left apos _
  have upper_cast (x : ℕ) (hx : 0<x) : ((9*x-1:ℕ):ℤ)=9*(x:ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have right : Row314SmallerTransfers.Meets (9*b-1) (9*c-1) := by
    apply arm (t:=9*y) odd upper
    · rw [upper_cast b bp]; linear_combination 9*B
    · rw [upper_cast c cp]; linear_combination 9*C
  have phase : c%9=1 := by
    have hc : c%576=82 := ray _
    omega
  refine Or.inr (Or.inr (Or.inl ⟨c,cp,phase,?_,?_,?_⟩))
  · exact addr ▸ cheaper
  · exact addr ▸ arm odd lower B C
  · exact addr ▸ right

#print axioms upper_price
#print axioms of_margin
end CollatzConjecture.Row314BatchRationalDiscount
