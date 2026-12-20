import Collatz.Community.Ledger.Row314Depth15ExpandingReturns

set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace CollatzConjecture.Row314Depth15CancelledReturns

open Function
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open Row314BatchRationalReturns (Returns)
open Row314SmallerTransfers (Meets)
open Row314Depth15ReverseSquareContacts (base parentStep physical)
open Row314Depth15ReverseSquare (unit_and_pos price_mono)
open Row314Depth15ExpandingReturns (signedBase index)
open private padded_arm upper_eq from Collatz.Community.Ledger.Row314RationalOrbitSquare
open private address from Collatz.Community.Ledger.Row314Depth15ExpandingReturns

private theorem chain {x y z : ℕ} : Meets x y → Meets y z → Meets x z := by
  rintro ⟨i,j,xy⟩ ⟨k,l,yz⟩
  refine ⟨k+i,j+l,?_⟩
  have first : shortcutStep^[k+i] x=shortcutStep^[k+j] y := by
    rw [iterate_add_apply,xy,←iterate_add_apply]
  have second : shortcutStep^[k+j] y=shortcutStep^[j+l] z := by
    rw [Nat.add_comm k j,iterate_add_apply,yz,←iterate_add_apply]
  exact first.trans second

abbrev offset (a e q p : ℕ) := a+2^p*2^e*q
abbrev shiftedCenter (a e q o : ℕ) := a+3^o*2^e*q

/-- A forward expanding transfer and a reverse expanding transfer cancel
their common odd multiplier. The intermediate price is not needed. -/
theorem no_source_of_cancelled_returns {a e f q p r o j k l m t : ℕ}
    (l₁ : Returns 1 (signedBase a) j p o)
    (u₁ : Returns 1 (9*signedBase a-1) k p o)
    (l₂ : Returns 1 (signedBase (shiftedCenter a e q o)) l r o)
    (u₂ : Returns 1 (9*signedBase (shiftedCenter a e q o)-1) m r o)
    (hj : j≤32+e) (hk : k≤32+e) (hl : l≤32+f) (hm : m≤32+f)
    (precision : e≤f) (less : r<p) (expanding : 2^p≤(3:ℕ)^o)
    (tpos : 0<t) (fit : shiftedCenter a e q o≤2^f*2^r*t) :
    ¬Source (index (2^f*2^p*t-offset a e q p)) := by
  let a' := shiftedCenter a e q o
  let a₀ := offset a e q p
  let L := 2^f*2^p
  let M := 2^f*3^o
  let R := 2^f*2^r
  let b := physical (L*t-a₀)
  let mid := physical (M*t-a')
  let c := physical (R*t-a')
  let wL : ℤ := 43046721*(2^(f-e)*(t:ℤ)-(q:ℤ))
  let wR : ℤ := 43046721*(t:ℤ)
  have scaleLR : R<L := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide) less) (Nat.two_pow_pos f)
  have scaleLM : L≤M := Nat.mul_le_mul_left _ expanding
  have off : a₀≤a' := by
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ expanding)) _
  have fitC : a'≤R*t := fit
  have steps : R*t<L*t := Nat.mul_lt_mul_of_pos_right scaleLR tpos
  have fitB : a₀≤L*t := off.trans (fitC.trans steps.le)
  have fitMid : a'≤M*t := fitC.trans (steps.le.trans (Nat.mul_le_mul_right _ scaleLM))
  have delta : R*t-a'<L*t-a₀ := by omega
  have power : 2^e*(2:ℤ)^(f-e)=2^f := by
    rw [←pow_add,Nat.add_sub_of_le precision]
  have bStart : 1*(b:ℤ)=signedBase a+2^(32+e+p)*wL := by
    dsimp only [b]
    rw [address a₀ L t fitB]
    simp only [signedBase,a₀,offset,L,wL,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      pow_add]
    calc
      _ = (base:ℤ)-parentStep*a+
          2^32*43046721*2^p*(2^f*(t:ℤ)-2^e*(q:ℤ)) := by ring
      _ = _ := by rw [←power]; ring
  have midLeft : 1*(mid:ℤ)=signedBase a+2^(32+e)*3^o*wL := by
    dsimp only [mid]
    rw [address a' M t fitMid]
    simp only [signedBase,a',shiftedCenter,M,wL,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,pow_add]
    calc
      _ = (base:ℤ)-parentStep*a+
          2^32*43046721*3^o*(2^f*(t:ℤ)-2^e*(q:ℤ)) := by ring
      _ = _ := by rw [←power]; ring
  have midRight : 1*(mid:ℤ)=signedBase a'+2^(32+f)*3^o*wR := by
    dsimp only [mid]
    rw [address a' M t fitMid]
    simp only [M,wR,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  have cStart : 1*(c:ℤ)=signedBase a'+2^(32+f+r)*wR := by
    dsimp only [c]
    rw [address a' R t fitC]
    simp only [R,wR,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    ring
  obtain ⟨bp,_⟩ := unit_and_pos (L*t-a₀)
  obtain ⟨mp,_⟩ := unit_and_pos (M*t-a')
  obtain ⟨cp,cm⟩ := unit_and_pos (R*t-a')
  have loA := padded_arm (by decide : (1:ℤ)%2=1) l₁ hj bStart midLeft
  have loB := padded_arm (by decide : (1:ℤ)%2=1) l₂ hl cStart midRight
  have make_upper {x : ℕ} (pos : 0<x) {a₁ w : ℤ}
      (hit : 1*(x:ℤ)=a₁+w) :
      1*((9*x-1:ℕ):ℤ)=(9*a₁-1)+9*w := by
    simpa only [one_mul] using upper_eq (d:=1) pos hit
  have bUp : 1*((9*b-1:ℕ):ℤ)=(9*signedBase a-1)+2^(32+e+p)*(9*wL) := by
    convert make_upper bp bStart using 1
    ring
  have midUpL : 1*((9*mid-1:ℕ):ℤ)=(9*signedBase a-1)+2^(32+e)*3^o*(9*wL) := by
    convert make_upper mp midLeft using 1
    ring
  have midUpR : 1*((9*mid-1:ℕ):ℤ)=(9*signedBase a'-1)+2^(32+f)*3^o*(9*wR) := by
    convert make_upper mp midRight using 1
    ring
  have cUp : 1*((9*c-1:ℕ):ℤ)=(9*signedBase a'-1)+2^(32+f+r)*(9*wR) := by
    convert make_upper cp cStart using 1
    ring
  have hiA := padded_arm (by decide : (1:ℤ)%2=1) u₁ hk bUp midUpL
  have hiB := padded_arm (by decide : (1:ℤ)%2=1) u₂ hm cUp midUpR
  obtain ⟨i,j',lo⟩ := loB
  obtain ⟨k',l',hi⟩ := hiB
  have cPrice : old c<old b := price_mono
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left delta (by decide : 0<parentStep)) _)
  intro source
  apply source.crossed
  left
  right
  right
  left
  have atBuyer : parent (index (L*t-a₀))=b := by
    unfold parent index b physical base parentStep
    ring
  rw [atBuyer]
  exact ⟨c,cp,cm,cPrice,chain loA ⟨j',i,lo.symm⟩,chain hiA ⟨l',k',hi.symm⟩⟩

#print axioms no_source_of_cancelled_returns
end CollatzConjecture.Row314Depth15CancelledReturns
