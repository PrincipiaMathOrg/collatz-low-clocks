import Collatz.Community.Ledger.TriplingLowerFirstFourthClock
import Collatz.Community.Ledger.TriplingLowerFirstTwoClocks

namespace CollatzConjecture.TriplingSignedSixteenTransfer
open Function
set_option maxRecDepth 4096

/-- The unpaid tied-width-six endpoint is seven steps from the signed scalar
at D=X/4. The visit does not depend on the size of the binary valuation. -/
theorem tied_visit {X z : ℕ} (pos : 0<X) (depth : 32∣X) (chart : z+1=27*(X/32)) :
    shortcutStep^[7] (16*(X/4)-5)=9*z+2 := by
  obtain ⟨q,e⟩:=depth
  have qp : 0<q := by clear * -pos e;omega
  have zz : z+1=27*q := by clear * -e chart;omega
  have line : 16*(X/4)-5=123+2^7*(q-1) := by clear * -e qp;omega
  rw [line,shortcutIterate_add_pow,show shortcutStep^[7] 123=236 by decide,
      show shortcutSlope 7 123=243 by decide]
  clear * -zz qp;omega

/-- On the height-forty secondary-clock-two family, the same signed scalar
at D=2^40*v reaches the lower odd-run neighbour in precisely this fixed word. -/
theorem lower_visit {v m w : ℕ} (inner : 3^29*v=1+4*m) (clock : 9*m=1+4*w)
    (wo : Odd w) : shortcutStep^[49] (16*(2^40*v)-5)=(w-1)/2 := by
  have eqn : 3^31*v=13+16*w := by linarith only [inner,clock]
  obtain ⟨t,wt⟩:=wo
  have md : 3^31*v ≡ 3^31*23 [MOD 32] := by
    change _%32=29
    rw [eqn,wt,show 13+16*(2*t+1)=29+32*t by ring,Nat.add_mul_mod_self_left]
  have vr : v%32=23 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 32 (3^31)=1) md
  let q:=v/32
  have vw : v=23+32*q := by have e:=Nat.mod_add_div v 32;rw [vr] at e;exact e.symm
  clear_value q
  have line : 16*(2^40*v)-5=404620279021563+2^49*q := by rw [vw];clear * -q;omega
  rw [line,shortcutIterate_add_pow,show shortcutStep^[49] 404620279021563=443952753579086 by decide,
      show shortcutSlope 49 404620279021563=617673396283947 by decide]
  have wr : w=887905507158173+1235346792567894*q := by linarith only [eqn,vw]
  rw [wr];clear * -q;omega

private theorem stable {P : ℕ → Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply];exact (hp n).trans (ih _)

/-- The original height-forty ranked comparison has a single remaining
secondary clock. The neighbouring label on the right is already paid. -/
theorem heightForty_iff_second {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v : ℕ} (vp : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    ∀ m w : ℕ, Odd m → 3^29*v=1+4*m → m%4=1 → Odd w → 9*m=1+4*w → (P w ↔ P (2*w+1)) := by
  have red:=TriplingLowerFirstTwoClocks.heightForty hp hw vp height phase charge below
  have parent : 2048*(2^40*v)=81*(19+18432*s)+509 := by rw [←height];ring
  constructor
  · intro pt m w mo inner ph wo clock
    exact red.mp pt m 2 w mo inner ph wo clock (Or.inl rfl)
  intro h
  apply red.mpr
  intro m H w mo inner ph wo clock cases
  rcases cases with rfl|rfl
  · exact h m w mo inner ph wo clock
  · have p:=TriplingLowerFirstFourthClock.paid_of_admission hp hw
      (show (19+18432*s)%3=1 by clear * -s;omega) parent inner clock wo below
    exact p.trans (TriplingLowerFirstTwoClocks.sibling_paid hp hw vp height phase charge inner wo
      (H:=4) clock (Or.inr rfl) below).symm

/-- Paying the common signed scalar at the original lower-first parent
suffices on the entire charged height-forty family. -/
theorem lower_of_signed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {s v : ℕ} (vp : 0<v) (height : 1+729*s=2^40*v) (phase : v%4=3)
    (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s))
    (signedPaid : P (16*(2^40*v)-5) ↔ P 1) : P (9*(1+729*s)-1) ↔ P 1 := by
  apply (heightForty_iff_second hp hw vp height phase charge below).mpr
  intro m w _ inner _ wo clock
  have r:=TriplingLowerFirstTwoClocks.sibling_paid hp hw vp height phase charge inner wo
    (H:=2) clock (Or.inl rfl) below
  have left:=stable hp 49 (16*(2^40*v)-5)
  rw [lower_visit inner clock wo] at left
  exact (TriplingLowerFirstFourthClock.of_neighbours hp wo (left.symm.trans signedPaid) r).trans r.symm

#print axioms lower_visit
#print axioms tied_visit
#print axioms heightForty_iff_second
#print axioms lower_of_signed
end CollatzConjecture.TriplingSignedSixteenTransfer
