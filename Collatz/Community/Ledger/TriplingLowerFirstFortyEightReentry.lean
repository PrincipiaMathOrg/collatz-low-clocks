import Collatz.Community.Ledger.TriplingLowerFirstDeepSigned

namespace CollatzConjecture.TriplingLowerFirstFortyEightReentry
open Function
open private affine from Collatz.Community.Ledger.TriplingLowerFirstMiddleGate
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

-- This is the inverse of 3^48 modulo 2^54.
private abbrev u₀ : ℕ := 13808837608921665
private abbrev s₀ : ℕ := (3^48*u₀-1)/2^54
private abbrev c₀ : ℕ := (3^32*u₀-5)/4
private abbrev c₁ : ℕ := 3^32*2^52
private abbrev d₀ : ℕ := 1+3^14*s₀
private abbrev d₁ : ℕ := 3^62
private abbrev y₀ : ℕ := 243*2^43*u₀-7
private abbrev y₁ : ℕ := 243*2^97
private abbrev z₀ : ℕ := 27*2^24*s₀-1
private abbrev z₁ : ℕ := 27*2^24*3^48

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Sven Ullrich's height-48 helper pays the deep lower-first label using
54 aligned bits. Its upper arm meets the signed site after 28 and 73 steps.
Both the helper and its interval donor are paid at the original parent B. -/
theorem reentry {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {v k B m w u : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (inner : 3^29*v=1+4*m) (second : 9*m=1+4*w)
    (shape : w+1=3*(2^49*u)) (aligned : 3^48*u ≡ 1 [MOD 2^54])
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have vp : 0<v := by rw [physical];positivity
  have phys : 16*(2^49*u)=1+3^30*v := by linarith only [inner,second,shape]
  have cap : 32*(2^48*u)≤9*B+37 := by linarith only [phys,parent,vp]
  have signed := TriplingLowerFirstDeepSigned.bridge hp hw physical parent inner second shape
    (show 64∣2^49*u from ⟨2^43*u, by ring⟩) below
  have modU : u ≡ u₀ [MOD 2^54] := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow 54 48 (by decide : Nat.Coprime 2 3))
    (aligned.trans (by decide : 1 ≡ 3^48*u₀ [MOD 2^54]))
  let j:=u/2^54
  have rep : u=u₀+2^54*j := by
    have e:=Nat.mod_add_div u (2^54)
    change u%2^54=u₀%2^54 at modU
    rw [modU,show u₀%2^54=u₀ by decide] at e
    exact e.symm
  clear_value j
  rw [rep] at cap
  have cFee : c₀+c₁*j<B := by clear * -cap; norm_num [c₀,c₁,u₀] at cap ⊢; omega
  have dFee : 38*(d₀+d₁*j)<B := by clear * -cap; norm_num [d₀,d₁,s₀,u₀] at cap ⊢; omega
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have light := TriplingAffineRoute.light_sound hw (c:=(c₀,c₁)) (by decide) j
  have gate := below (c₀+c₁*j) (by clear * -j; norm_num [c₀,u₀])
    (by clear * -j; norm_num [c₀,c₁,u₀];omega) (light.trans_lt (cFee.trans_le rank))
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<d₀+d₁*j by clear * -j; norm_num [d₀,s₀,u₀]) (dFee.trans_le rank)
  have lo : shortcutStep^[52] (c₀+c₁*j)=d₀+d₁*j :=
    affine (by decide +kernel) (by decide) (by decide +kernel) j
  have hi : shortcutStep^[28] (9*(c₀+c₁*j)-1)=z₀+z₁*j := by
    rw [show 9*(c₀+c₁*j)-1=(9*c₀-1)+(9*c₁)*j by clear * -j; norm_num [c₀,c₁,u₀];omega]
    exact affine (by decide +kernel) (by decide) (by decide +kernel) j
  have enter : shortcutStep^[7] (2*(2^49*u)-5)=y₀+y₁*j := by
    rw [rep,show 2*(2^49*(u₀+2^54*j))-5=(2^50*u₀-5)+2^104*j by clear * -j; norm_num [u₀];omega]
    exact affine (by decide +kernel) (by decide) (by decide +kernel) j
  have meet : shortcutStep^[73] (y₀+y₁*j)=z₀+z₁*j :=
    affine (by decide +kernel) (by decide) (by decide +kernel) j
  exact signed.trans ((label hp enter).trans ((label hp meet).trans
    ((label hp hi).symm.trans (gate.symm.trans ((label hp lo).trans paid)))))

#print axioms reentry
end CollatzConjecture.TriplingLowerFirstFortyEightReentry
