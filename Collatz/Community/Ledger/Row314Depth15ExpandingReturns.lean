import Collatz.Community.Ledger.Row314Depth15ReverseSquare

set_option maxRecDepth 60000
set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15ExpandingReturns

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open Row314BatchRationalReturns (Returns)
open Row314RationalOrbitSquare (Contacts contacts)
open Row314SmallerTransfers (Meets)
open private padded_arm from Collatz.Community.Ledger.Row314RationalOrbitSquare
open Row314Depth15ReverseSquareContacts (base parentStep physical)
open Row314Depth15ReverseSquare (unit_and_pos price_mono)

abbrev signedBase (a : ℕ) : ℤ := (base:ℤ)-(parentStep:ℤ)*a
abbrev index (v : ℕ) := 440167633289216+641959232274432*v

private theorem address (a n t : ℕ) (fit : a≤n*t) :
    (physical (n*t-a):ℤ)=signedBase a+(parentStep:ℤ)*n*t := by
  unfold physical signedBase
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub fit,Nat.cast_mul]
  ring

/-- Both expanding signed returns can be reversed on the original Shield
ray. Each of the other three corners is compared to the same original buyer. -/
theorem no_source_of_expanding_returns {a e j k p r o s t : ℕ}
    (lower : Returns 1 (signedBase a) j p o)
    (upper : Returns 1 (9*signedBase a-1) k r s)
    (hj : j≤32+e) (hk : k≤32+e)
    (expL : 2^p<(3:ℕ)^o) (expU : 2^r<(3:ℕ)^s)
    (tpos : 0<t) (fit : a≤2^e*2^p*2^r*t) :
    ¬Source (index (2^e*3^o*3^s*t-a)) := by
  let d : ℕ := 2^e
  let T : ℕ := d*2^p*2^r
  let C : ℕ := d*3^o*2^r
  let E : ℕ := d*2^p*3^s
  let F : ℕ := d*3^o*3^s
  let b : ℕ → ℕ := fun n => physical (n*t-a)
  let w : ℤ := 43046721*(t:ℤ)
  have tc : T<C := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left expL (by positivity))
      (by positivity)
  have te : T<E := Nat.mul_lt_mul_of_pos_left expU (by dsimp [d]; positivity)
  have cf : C<F := Nat.mul_lt_mul_of_pos_left expU (by dsimp [d]; positivity)
  have ef : E<F := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left expL (by positivity))
      (by positivity)
  have tf := tc.trans cf
  have fitC : a≤C*t := fit.trans (Nat.mul_le_mul_right t tc.le)
  have fitE : a≤E*t := fit.trans (Nat.mul_le_mul_right t te.le)
  have fitF : a≤F*t := fit.trans (Nat.mul_le_mul_right t tf.le)
  have bp (n : ℕ) : 0<b n := (unit_and_pos (n*t-a)).1
  have bm (n : ℕ) : b n%9=1 := (unit_and_pos (n*t-a)).2
  have X : 1*(b T:ℤ)=signedBase a+2^(32+e+p+r)*w := by
    dsimp only [b]
    rw [address a T t fit]
    simp only [T,d,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have Y : 1*(b C:ℤ)=signedBase a+2^(32+e+r)*3^o*w := by
    dsimp only [b]
    rw [address a C t fitC]
    simp only [C,d,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have Z : 1*(b E:ℤ)=signedBase a+2^(32+e+p)*3^s*w := by
    dsimp only [b]
    rw [address a E t fitE]
    simp only [E,d,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have W : 1*(b F:ℤ)=signedBase a+2^(32+e)*3^(o+s)*w := by
    dsimp only [b]
    rw [address a F t fitF]
    simp only [F,d,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  obtain ⟨⟨i1,i2,lo⟩,⟨j1,j2,hi⟩,⟨k1,k2,hi'⟩,⟨l1,l2,lo'⟩⟩ :=
    contacts (by decide : (1:ℤ)%2=1) lower upper hj hk (bp T) (bp C) (bp E) (bp F)
      X Y Z W
  have reverse : Contacts (b F) (b E) (b C) (b T) :=
    ⟨⟨l2,l1,lo'.symm⟩,⟨k2,k1,hi'.symm⟩,⟨j2,j1,hi.symm⟩,⟨i2,i1,lo.symm⟩⟩
  have cheaper {n : ℕ} (fitN : a≤n*t) (small : n<F) : old (b n)<old (b F) := by
    have mul := Nat.mul_lt_mul_of_pos_right small tpos
    have param : n*t-a<F*t-a := by omega
    apply price_mono
    unfold physical
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left param (by decide)) _
  have done : Row314BatchRationalSquare.Covered old (b F) :=
    ⟨b E,b C,b T,reverse,⟨bp E,bm E,cheaper fitE ef⟩,
      ⟨bp C,bm C,cheaper fitC cf⟩,⟨bp T,bm T,cheaper fit tf⟩⟩
  intro source
  apply source.square
  have eq : parent (index (F*t-a))=b F := by
    unfold parent index b physical base parentStep
    ring
  rw [eq]
  exact done

/-- When both returns have the same period and odd count, a single
smaller retained helper suffices even if their entry clocks differ. -/
theorem no_source_of_equal_expanding_returns {a e j k p o t : ℕ}
    (lower : Returns 1 (signedBase a) j p o)
    (upper : Returns 1 (9*signedBase a-1) k p o)
    (hj : j≤32+e) (hk : k≤32+e)
    (gain : 2^p<(3:ℕ)^o) (tpos : 0<t) (fit : a≤2^e*2^p*t) :
    ¬Source (index (2^e*3^o*t-a)) := by
  let small := 2^e*2^p
  let big := 2^e*3^o
  let c := physical (small*t-a)
  let b := physical (big*t-a)
  let w : ℤ := 43046721*(t:ℤ)
  have scales : small<big := Nat.mul_lt_mul_of_pos_left gain (by positivity)
  have fitB : a≤big*t := fit.trans (Nat.mul_le_mul_right t scales.le)
  have C : 1*(c:ℤ)=signedBase a+2^(32+e+p)*w := by
    dsimp only [c]
    rw [address a small t fit]
    simp only [small,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have B : 1*(b:ℤ)=signedBase a+2^(32+e)*3^o*w := by
    dsimp only [b]
    rw [address a big t fitB]
    simp only [big,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  obtain ⟨pc,uc⟩ := unit_and_pos (small*t-a)
  obtain ⟨pb,_⟩ := unit_and_pos (big*t-a)
  have make_upper {x : ℕ} (pos : 0<x) {q : ℤ}
      (on : 1*(x:ℤ)=signedBase a+q) :
      1*((9*x-1:ℕ):ℤ)=(9*signedBase a-1)+9*q := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linear_combination 9*on
  have cu : 1*((9*c-1:ℕ):ℤ)=(9*signedBase a-1)+2^(32+e+p)*(9*w) := by
    convert make_upper pc C using 1
    ring
  have bu : 1*((9*b-1:ℕ):ℤ)=(9*signedBase a-1)+2^(32+e)*3^o*(9*w) := by
    convert make_upper pb B using 1
    ring
  obtain ⟨i,i',lo⟩ : Meets c b :=
    padded_arm (by decide : (1:ℤ)%2=1) lower hj C B
  obtain ⟨j',k',hi⟩ : Meets (9*c-1) (9*b-1) :=
    padded_arm (by decide : (1:ℤ)%2=1) upper hk cu bu
  have delta : small*t<big*t := Nat.mul_lt_mul_of_pos_right scales tpos
  have fitSmall : a ≤ small*t := fit
  have params : small*t-a<big*t-a := by omega
  have cPrice : old c<old b := price_mono
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left params (by decide : 0<parentStep)) _)
  intro source
  apply source.crossed
  left
  right
  right
  left
  have atBuyer : parent (index (big*t-a))=b := by
    unfold parent index b physical base parentStep
    ring
  rw [atBuyer]
  exact ⟨c,pc,uc,cPrice,⟨i',i,lo.symm⟩,⟨k',j',hi.symm⟩⟩

#print axioms no_source_of_expanding_returns
#print axioms no_source_of_equal_expanding_returns
end CollatzConjecture.Row314Depth15ExpandingReturns
