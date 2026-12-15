import Collatz.Community.Ledger.OriginalOddExponentialLift
namespace CollatzConjecture.OriginalExponentialLadder
open OriginalOddExponentialLift (term)
open OriginalDenseLadder (arm ray)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- In every dyadic class of exponents there is a whole subprogression on which all finite
ladder comparisons have one fixed ordinary merger clock. -/
theorem dense {B u c : ℕ} (base : B=1+8*(2*u+1)) (odd : Odd c) (N d r : ℕ) :
    ∃ e t0 h,∀ z,let t:=t0+2^e*z
      t≡r [MOD 2^d] ∧ ∀ i,i≤N → shortcutStep^[h] (arm i (term c B t))=
        shortcutStep^[h] (arm 0 (term c B t)) :=by
  let v:=term c B r
  obtain ⟨k,a,h,all⟩:=OriginalDenseLadder.dense N (d+3) v
  let Y:=ray (d+3) v a
  have yclass : v≡Y [MOD 2^(d+3)] :=Nat.modEq_modulus_mul_add_iff.mpr (Nat.ModEq.refl _)
  obtain ⟨t,sub,hit⟩:=OriginalOddExponentialLift.lift base odd yclass k
  let M:=2^(d+k)
  let start:=t+M*(Y+1)
  refine ⟨d+k,start,h,?_⟩
  intro z
  let x:=start+M*z
  change x≡r [MOD 2^d] ∧ ∀ i,i≤N → shortcutStep^[h] (arm i (term c B x))=shortcutStep^[h] (arm 0 (term c B x))
  have xp : x=t+M*(Y+1+z) :=by unfold x start;ring
  have ms : M=2^d*2^k :=pow_add _ _ _
  have addr : x≡r [MOD 2^d] :=by
    rw [xp,ms,Nat.mul_assoc];exact Nat.add_modulus_mul_modEq_iff.mpr sub
  have cp : 0<c :=by obtain ⟨m,hm⟩:=odd;omega
  have big : Y ≤ x :=by
    have mpos : 0<M:=Nat.two_pow_pos _
    have data:=Nat.le_mul_of_pos_left (Y+1+z) mpos
    omega
  have size : Y≤term c B x :=big.trans (x.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (show 2≤B by omega) x).trans (Nat.le_mul_of_pos_left _ cp)))
  have period:=OriginalOddExponentialLift.period (c:=c) base (d+k) t (Y+1+z)
  change term c B (t+M*(Y+1+z))≡term c B t [MOD 2^(d+k+3)] at period
  rw [←xp] at period
  have matchY:=period.trans hit
  obtain ⟨n,eq⟩:=(Nat.modEq_iff_exists_eq_add size).mp matchY.symm
  have cell : term c B x=ray (d+3) v (ray k a n) :=by
    rw [eq]
    unfold Y ray
    rw [show d+k+3=(d+3)+k by omega,pow_add 2 (d+3) k]
    ring
  exact ⟨addr,fun i bound=>by rw [cell];exact all n i bound⟩
#print axioms dense
end CollatzConjecture.OriginalExponentialLadder
