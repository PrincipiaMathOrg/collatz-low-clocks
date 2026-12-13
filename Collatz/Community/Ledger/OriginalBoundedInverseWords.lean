import Collatz.Community.Ledger.OriginalPositiveCenterExcursion

/-! # Local classification of ordinary inverse paths with a bound on their peaks

At any positive ternary center, there is a finite set of words that
describes exactly when a sufficiently large nearby integer can be reached
from an affordable source without exceeding a fixed multiple of the target.
The price of a word and all the peak constraints are tests on its slopes.
-/
namespace CollatzConjecture.OriginalBoundedInverseWords

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset odds_le itinerary route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open private route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private offset_small from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep

/-- Every suffix starts at the corresponding intermediate ordinary state. -/
def Capped (K M X : ℕ) : Prop := ∃ w c, 0<c ∧ Route w c X ∧ K*c≤X ∧
  ∀ u v z, w=u++v → Route v z X → z≤M*X

def CenterWord (K M a : ℕ) (w : List Bool) : Prop :=
  (∃ c>0, Route w c a) ∧ K*2^w.length≤3^odds w ∧
    ∀ u v, w=u++v → 2^v.length≤M*3^odds v

private theorem slope_price {L F c X : ℕ} {w : List Bool} (path : Route w c X)
    (rate : L*2^w.length≤F*3^odds w) : L*c≤F*X := by
  have eqn := (route_iff w c X).mp path
  have source : 3^odds w*c≤2^w.length*X := eqn ▸ Nat.le_add_right ..
  have scaled : 3^odds w*(L*c) ≤ 3^odds w*(F*X) := calc
    _ = L*(3^odds w*c) := by ring
    _ ≤ L*(2^w.length*X) := Nat.mul_le_mul_left _ source
    _ = (L*2^w.length)*X := by ring
    _ ≤ (F*3^odds w)*X := Nat.mul_le_mul_right _ rate
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

private theorem rate_of_price {L F c X : ℕ} {w : List Bool} (path : Route w c X)
    (budget : L*c≤F*X) (big : L*offset w<X) : L*2^w.length≤F*3^odds w := by
  by_contra! steep
  have eqn := (route_iff w c X).mp path
  have lower := Nat.mul_le_mul_right X (by omega : F*3^odds w+1≤L*2^w.length)
  have upper : (L*2^w.length)*X≤(F*3^odds w)*X+L*offset w := calc
    _ = 3^odds w*(L*c)+L*offset w := by rw [Nat.mul_assoc,eqn];ring
    _ ≤ 3^odds w*(F*X)+L*offset w := Nat.add_le_add_right (Nat.mul_le_mul_left _ budget) _
    _ = _ := by ring
  rw [Nat.add_mul,Nat.one_mul] at lower
  omega

private theorem source_pos {w : List Bool} {z X : ℕ} (xp : 0<X) (path : Route w z X) : 0<z := by
  by_contra! nonpos
  have fixed (i : ℕ) : T^[i] 0=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply',ih];decide
  have eqn := (itinerary path).1
  rw [show z=0 by omega,fixed] at eqn
  omega

/-- Both directions hold on the whole tail of a single neighborhood of
every positive center, including centers with unknown forward dynamics. -/
theorem local_iff (K M a : ℕ) (ap : 0<a) :
    ∃ J, ∀ X, 2*a≤X → (K+1)*3^J<X → X ≡ a [MOD 3^(J+2)] →
      (Capped K M X ↔ ∃ w, w.length<J ∧ CenterWord K M a w) := by
  obtain ⟨J,levels⟩ := OriginalPositiveCenterExcursion.inverse_levels M a ap
  refine ⟨J,?_⟩
  intro X wide big near
  have xp : 0<X := by omega
  have tiny {v : List Bool} (length : v.length≤J) :
      K*offset v<X ∧ 1*offset v<X := by
    have cap := (offset_small v).le.trans (Nat.pow_le_pow_right (by decide) length)
    exact ⟨(Nat.mul_le_mul (by omega) cap).trans_lt big,
      (Nat.mul_le_mul (by omega) cap).trans_lt big⟩
  constructor
  · rintro ⟨w,c,cp,path,fee,peaks⟩
    have length : w.length<J := by
      by_contra! long
      let i:=w.length-J
      let u:=w.take i
      let v:=w.drop i
      have eqn : w=u++v := (List.take_append_drop i w).symm
      have len : v.length=J := by simp only [v,i,List.length_drop];omega
      obtain ⟨z,_,suffix⟩ := (route_append u v c X).mp (eqn ▸ path)
      have far := levels wide near le_rfl le_rfl (source_pos xp suffix) (len ▸ (itinerary suffix).1)
      exact far.not_ge (peaks u v z eqn suffix)
    obtain ⟨z,zp,center,_,_⟩ := OriginalGradeTwoInverseBarrier.pull ap (by omega) near cp path
      ((odds_le w).trans length.le)
    refine ⟨w,length,⟨z,zp,center⟩,?_,?_⟩
    · have rate := rate_of_price (F:=1) path (by simpa using fee) (tiny length.le).1
      simpa using rate
    · intro u v eqn
      obtain ⟨z,_,suffix⟩ := (route_append u v c X).mp (eqn ▸ path)
      have len : v.length≤J := by rw [eqn,List.length_append] at length;omega
      have rate := rate_of_price (L:=1) suffix (by simpa using peaks u v z eqn suffix) (tiny len).2
      simpa using rate
  · rintro ⟨w,length,⟨v,vp,center⟩,rate,peaks⟩
    have atCenter := (address_iff_source w ap).mpr ⟨v,vp,center⟩
    have close := near.of_dvd (pow_dvd_pow 3 ((odds_le w).trans (by omega : w.length≤J+2)))
    have address : Address w X := (close.mul_left (2^w.length)).trans atCenter
    obtain ⟨c,cp,path⟩ := positive_source w xp address
    have fee := slope_price (F:=1) path (by simpa using rate)
    refine ⟨w,c,cp,path,by simpa using fee,?_⟩
    intro u v z eqn suffix
    have fits := slope_price (L:=1) suffix (by simpa using peaks u v eqn)
    simpa using fits

#print axioms local_iff
end CollatzConjecture.OriginalBoundedInverseWords
