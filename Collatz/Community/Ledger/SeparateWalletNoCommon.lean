import Collatz.Community.Ledger.SeparateWalletWitness

namespace CollatzConjecture.SeparateWalletNoCommon
open Function CommonRankParentTail SeparateWalletWitness
open private scale lower111 from Collatz.Community.Ledger.SeparateWalletWitness
open private minimum run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

private theorem upper84 (t : ℕ) : B t ≤ shortcutStep^[84] (9*B t-1) := by
  let u:=2^(a t-111)
  let r:=9*(2^111-D)-1
  have f:=scale t 111 (by unfold a;omega)
  change 2^(a t)=2^111*u at f
  have pu : 2≤u := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 1≤a t-111)
  have form : 9*B t-1=r+2^84*((9*2^27)*(u-1)) := by unfold B;dsimp [r,D];omega
  rw [form,shortcutIterate_add_pow]
  have large : 2*2^111 ≤ shortcutSlope 84 r*(9*2^27) := by decide +kernel
  have h:=Nat.mul_le_mul_right (u-1) large
  rw [Nat.mul_assoc (shortcutSlope 84 r)] at h
  suffices B t≤(2*2^111)*(u-1) by omega
  unfold B;omega

private theorem late (t j : ℕ) (lo : 168≤j) (hi : j≤a t) :
    2097152000*B t < budget*shortcutStep^[j] (B t) := by
  let u:=2^(a t-168)
  have pu : 0<u := Nat.two_pow_pos _
  have ph : 168≤a t := by unfold a;omega
  have f:=scale t 168 ph
  change 2^(a t)=2^168*u at f
  have first : shortcutStep^[168] (B t)=3^58*u-1 := by
    rw [show (168:ℕ)=57+111 by decide,iterate_add_apply,lower111]
    have p : 3*2^(a t-111)=2^57*(3*u) := by
      rw [show a t-111=57+(a t-168) by omega,pow_add];dsimp only [u];ring
    rw [p,run _ _ (by omega)]
    congr 1;ring
  have now : 2097152000*B t < budget*shortcutStep^[168] (B t) := by
    have numerical : 2097152000*(2:ℕ)^168<budget*(3^58-1) := by decide +kernel
    have bounds:=Nat.mul_lt_mul_of_pos_right numerical pu
    rw [Nat.mul_assoc 2097152000,←f,Nat.mul_assoc budget] at bounds
    have floor168 : (3^58-1)*u ≤ shortcutStep^[168] (B t) := by rw [first];omega
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ D)).trans_lt (bounds.trans_le (Nat.mul_le_mul_left _ floor168))
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le lo
  let w:=3^58*2^(a t-168-k)
  have wp : 0<w := by dsimp [w];positivity
  have form : 3^58*u=2^k*w := by
    have id : (2:ℕ)^k*2^(a t-168-k)=2^(a t-168) := by rw [←pow_add,Nat.add_sub_of_le (show k≤a t-168 by omega)]
    dsimp [w,u];rw [←id];ring
  have out : shortcutStep^[j] (B t)=3^k*w-1 := by
    rw [show j=k+168 by omega,iterate_add_apply,first,form,run _ _ wp]
  apply now.trans_le
  apply Nat.mul_le_mul_left _
  have inc:=Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) k)
  rw [first,form,out];omega

/-- Even the actual price at the old common clock is insufficient. The
two arms require separate purchases inside the same exponent-sized scan. -/
theorem no_common (t j : ℕ) (hi : j≤a t) :
    2097152000*B t < budget*shortcutStep^[j] (B t) ∨
    2097152000*B t < budget*shortcutStep^[j] (9*B t-1) := by
  by_cases h : 168≤j
  · exact Or.inl (late t j h hi)
  right
  have bound : B t≤2^84*shortcutStep^[j] (9*B t-1) := by
    by_cases e : j≤84
    · have base : B t ≤ 9*B t-1 := by omega
      exact base.trans ((minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)))
    obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le (by omega : 84≤j)
    rw [show j=k+84 by omega,iterate_add_apply]
    exact (upper84 t).trans ((minimum _ k).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : k≤84))))
  have pos : 0<B t := by
    have s:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 111≤a t by unfold a;omega)
    unfold B D;omega
  have pp : 0<shortcutStep^[j] (9*B t-1) := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at bound;omega
  have sum:=Nat.mul_le_mul_left 2097152000 bound
  rw [←Nat.mul_assoc] at sum
  exact sum.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide +kernel : 2097152000*2^84<budget) pp)
#print axioms no_common
end CollatzConjecture.SeparateWalletNoCommon
