import Collatz.Community.Ledger.TriplingLowerFirstShortFrontier
import Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
import Collatz.Community.Ledger.TriplingLowerFirstMinusFiveDonor

/-! Four linear signed coordinates for the complete short-cofactor comparison.
The height-one coordinate follows by tracing the original minus-seventeen arm
to the minus-five cycle. -/
namespace CollatzConjecture.TriplingLowerFirstFourSignedCoordinates
open Function
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private geometry from Collatz.Community.Ledger.TriplingLowerFirstTernaryReturn
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour
open private join from Collatz.Community.Ledger.TriplingLowerFirstShortTwo

set_option maxRecDepth 4096 in
/-- The original signed arm hits the minus-five representative for every integral Y. -/
theorem signed_trace {v Y : ℕ} (axis : 65536*Y=3^36*v+18745) :
    shortcutStep^[56] (81*(2^40*v)-17)=9*Y-5 := by
  have vr : v%65536=47639 := residue (r:=47639) (by decide) axis.symm (by decide)
  let t:=v/65536
  have ve : v=47639+65536*t := by rw [←vr];exact (Nat.mod_add_div _ _).symm
  clear_value t
  have input : 81*(2^40*v)-17=4242750389285289967+2^56*(81*t) := by
    apply Nat.sub_eq_of_eq_add;linarith only [ve]
  rw [input,shortcutIterate_add_pow,
    show shortcutStep^[56] 4242750389285289967=981952285434321136 by decide,
    show shortcutSlope 56 4242750389285289967=3^34 by decide]
  symm;apply Nat.sub_eq_of_eq_add;linarith only [ve,axis]

/-- The fourth upper site represents the original comparison at every integral
height-one coordinate, with the original parent budget. -/
theorem upper {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (axis : 262144*d=3^36*v+18745) (below : TriplingAgreementBelowWith W P B) :
    (P B↔P (9*B-1)) ↔ (P (32*d-5)↔P 1) := by
  have ad : (2^40*v)%729=1 := by rw [physical];clear * -k;omega
  have orig:=geometry hp hw ad (dvd_mul_of_dvd_left (by decide : 16∣2^40) v)
    parent (Nat.le_refl _) below
  have walk:=label hp (signed_trace (v:=v) (Y:=4*d) (by linarith only [axis]))
  have dp : 0<d := by linarith only [axis]
  have rotate:=join hp (27,32) (31,36) 3 0 (by decide) (d-1)
  change P (27+32*(d-1))↔P (31+36*(d-1)) at rotate
  rw [show 27+32*(d-1)=32*d-5 by clear * -dp;omega,
      show 31+36*(d-1)=9*(4*d)-5 by clear * -dp;omega] at rotate
  exact orig.trans (iff_congr (walk.trans rotate.symm) Iff.rfl)

/-- On the hard phase the fourth lower site is also funded, so that the
original comparison is precisely the signed doubling at this coordinate. -/
theorem even_pair {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B d J u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (axis : 262144*d=3^36*v+18745) (depth : 2≤J) (fac : 4*d=2^J*u)
    (up : 0<u) (hard : (3^J*u)%4=3) (below : TriplingAgreementBelowWith W P B) :
    (P (16*d-5)↔P 1) ∧ ((P B↔P (9*B-1))↔(P (16*d-5)↔P (32*d-5))) := by
  have fund:=TriplingLowerFirstMinusFiveDonor.paid hp hw (by linarith only [physical])
    parent (Y:=4*d) (by linarith only [axis]) depth fac up hard below
  rw [show 4*(4*d)=16*d by ring] at fund
  have compare:=upper hp hw physical parent axis below
  exact ⟨fund,compare.trans ⟨fun h=>fund.trans h.symm,fun h=>h.symm.trans fund⟩⟩

/-- A single signed label suffices on the four linear coordinates of the
undivided short-cofactor progression. -/
theorem criterion {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n)) {k v B c : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    (P B↔P (9*B-1)) ↔ ∀ d : ℕ,
      (8*d=3*c+1 ∨ 16*d=9*c+2 ∨ 32*d=27*c+4 ∨ 512*d=243*c+20) →
        (P (32*d-5)↔P 1) := by
  have old:=TriplingLowerFirstShortFrontier.reduced hp physical parent cv below
  have fourth (d : ℕ) (coord : 512*d=243*c+20) :
      (P B↔P (9*B-1)) ↔ (P (32*d-5)↔P 1) :=
    upper hp shallowAdaptiveTriplingWeight_compatible physical parent (by linarith only [cv,coord]) below
  constructor
  · intro agree d row
    rcases row with h|h|h|h
    · exact (old.mp agree).1 d (Or.inl h)
    · exact (old.mp agree).1 d (Or.inr (Or.inl h))
    · exact (old.mp agree).1 d (Or.inr (Or.inr h))
    · exact (fourth d h).mp agree
  · intro signed
    apply old.mpr
    constructor
    · intro d row
      apply signed d
      rcases row with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · intro q Y J u gap odd sy fac ou deep hard
      obtain ⟨d,dy⟩ : 4∣Y := dvd_trans (by decide : 4∣2^40) deep
      have h : 512*d=243*c+20 := by linarith only [gap,sy,dy]
      have agree:=(fourth d h).mpr (signed d (Or.inr (Or.inr (Or.inr h))))
      exact (old.mp agree).2 q Y J u gap odd sy fac ou deep hard

#print axioms signed_trace
#print axioms upper
#print axioms even_pair
#print axioms criterion
end CollatzConjecture.TriplingLowerFirstFourSignedCoordinates
