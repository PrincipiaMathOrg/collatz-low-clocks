import Collatz.Community.Ledger.OriginalInverseOddStretchNow

namespace CollatzConjecture.OriginalDirectSixRowsNow
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open UniversalIntegerRelay (W)
open OriginalInverseOddStretchNow (contact ratio)
open CofactorTerminalPaymentNow (cost_value)
open private affine sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 4000000

def C (sameRow : Bool) (z : ℕ) : ℕ := if sameRow then 244+576*z else 379+576*z
def X (sameRow : Bool) (z : ℕ) : ℕ := if sameRow then 35+81*z else 481+729*z
def row (sameRow : Bool) : ℕ := if sameRow then 244 else 379
def s (sameRow : Bool) : ℕ := if sameRow then 3 else 0

/-- Both fixed six-tick prefixes, including the parent's own exact row.
No smooth-height or relay assumption in either case. -/
theorem six_prefix (sameRow : Bool) (z : ℕ) :
    0<C sameRow z ∧ C sameRow z%576=row sameRow ∧ C sameRow z%9=1 ∧
      W (C sameRow z)=81000*C sameRow z ∧
      shortcutStep^[6] (C sameRow z)=X sameRow z := by
  cases sameRow
  · change 0<379+576*z ∧ (379+576*z)%576=379 ∧ (379+576*z)%9=1 ∧
       W (379+576*z)=81000*(379+576*z) ∧ shortcutStep^[6] (379+576*z)=481+729*z
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · apply MersenneAdjacentPrice.exact_fee
      unfold MersenneFiveWords.normal
      right;refine ⟨by omega,?_,by omega⟩
      rintro ⟨j,hj⟩
      norm_num at hj
      omega
    · have h := affine 6 379 9 481 729 (by decide +kernel) (by decide +kernel) z
      rw [show (2:ℕ)^6*(9*z)=576*z by ring] at h
      simpa using h
  · change 0<244+576*z ∧ (244+576*z)%576=244 ∧ (244+576*z)%9=1 ∧
       W (244+576*z)=81000*(244+576*z) ∧ shortcutStep^[6] (244+576*z)=35+81*z
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · apply MersenneAdjacentPrice.exact_fee
      unfold MersenneFiveWords.normal
      left;refine ⟨by omega,?_,by omega⟩
      rintro ⟨j,hj⟩
      norm_num at hj
      omega
    · have h := affine 6 244 9 35 81 (by decide +kernel) (by decide +kernel) z
      rw [show (2:ℕ)^6*(9*z)=576*z by ring] at h
      simpa using h

theorem geom (sameRow : Bool) (z : ℕ) :
    C sameRow z+2≤2^s sameRow*(X sameRow z+2) ∧ X sameRow z≤2*C sameRow z := by
  cases sameRow <;> simp [C,X,s] <;> omega

/-- Size estimate for the six-prefix donor, from the cleared inverse
stretch identity alone. -/
theorem shrink_of_lead (sameRow : Bool) (t y z n m d L : ℕ) (hd : 3≤d) (hL : L≤16)
    (hs : 2*(m+d+5+s sameRow)≤n)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*y+1))
    (lead : 2^m*y+1≤(2^m*L)*2^a t) :
    2^d*C sameRow z<B t := by
  have rr := ratio n (m+d+5+s sameRow) hs
  have coef : (2:ℕ)^(d+s sameRow)*(2^(n+1)*(2^m*L))≤3^n := calc
    _ ≤ 2^(d+s sameRow)*(2^(n+1)*(2^m*16)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hL))
    _ = 2^(n+(m+d+5+s sameRow)) := by
      rw [show (16:ℕ)=2^4 by decide]
      simp only [←pow_add]
      congr 1 <;> omega
    _ ≤ _ := rr
  have h : (2^(d+s sameRow)*(X sameRow z+2))*3^n≤2^a t*3^n := calc
    _ = 2^(d+s sameRow)*(3^n*(X sameRow z+2)) := by ring
    _ = _ := congrArg (fun k : ℕ => 2^(d+s sameRow)*k) shape
    _ ≤ 2^(d+s sameRow)*(2^(n+1)*((2^m*L)*2^a t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lead)
    _ = (2^(d+s sameRow)*(2^(n+1)*(2^m*L)))*2^a t := by ring
    _ ≤ 3^n*2^a t := Nat.mul_le_mul_right _ coef
    _ = _ := by ring
  have bu : 2^(d+s sameRow)*(X sameRow z+2)≤2^a t := by
    by_contra! bad
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad (by positivity))) h
  have p2 : (2:ℕ)^d≥8 := by
    simpa only [show (2:ℕ)^3=8 by decide] using
      Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hd
  have u := Nat.mul_le_mul_left ((2:ℕ)^d) (geom sameRow z).1
  rw [←mul_assoc,←pow_add,Nat.mul_add] at u
  unfold B
  omega

/-- The actual caller clock is zero. Its label is paid directly by
small_label at the unchanged W1 parent budget, not by a relay tail. -/
theorem physical (sameRow : Bool) (t y z n m d L : ℕ) (hd : 101≤d) (hL : L≤16)
    (hs : 2*(m+d+5+s sameRow)≤n)
    (shape : 3^n*(X sameRow z+2)=2^(n+1)*(2^m*y+1))
    (lead : 2^m*y+1≤(2^m*L)*2^a t) :
    0<C sameRow z ∧ C sameRow z%576=row sameRow ∧ C sameRow z%9=1 ∧ W (C sameRow z)=81000*C sameRow z ∧
      2^d*C sameRow z<B t ∧ shortcutStep^[7+n+m] (C sameRow z)=y ∧
      ∀ P : ℕ → Prop, (∀ j,P j ↔ P (shortcutStep j)) →
        TriplingAgreementBelowWith W P (B t) → (P y ↔ P 1) := by
  obtain ⟨pos,res,unit,fee,pre⟩ := six_prefix sameRow z
  have sh := shrink_of_lead sameRow t y z n m d L (by omega) hL hs shape lead
  have eq : 3^n*((X sameRow z+1)*3^0+1)=2^(n+1)*(2^m*y+1) := by simpa using shape
  have rest := contact y (X sameRow z+1) 0 n m (by omega) eq
  have rest' : shortcutStep^[n+1+m] (X sameRow z)=y := by simpa using rest
  have full : shortcutStep^[7+n+m] (C sameRow z)=y := by
    rw [show 7+n+m=(n+1+m)+6 by omega,iterate_add_apply,pre,rest']
  refine ⟨pos,res,unit,fee,sh,full,?_⟩
  intro P inv below
  have co : EvenCoverActualParent.cost≤81000*2^d := by
    calc
      _ ≤ 81000*2^101 := by rw [cost_value];decide +kernel
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
  have fc : EvenCoverActualParent.cost*C sameRow z≤W (B t) := calc
    _ ≤ (81000*2^d)*C sameRow z := Nat.mul_le_mul_right _ co
    _ = 81000*(2^d*C sameRow z) := by ring
    _ ≤ 81000*B t := Nat.mul_le_mul_left _ sh.le
    _ = _ := (parent_fee t).symm
  exact (sameLabel inv (j:=0) full).symm.trans
    (EvenCoverActualParent.small_label inv below pos fc)

#print axioms six_prefix
#print axioms geom
#print axioms shrink_of_lead
#print axioms physical
end CollatzConjecture.OriginalDirectSixRowsNow
