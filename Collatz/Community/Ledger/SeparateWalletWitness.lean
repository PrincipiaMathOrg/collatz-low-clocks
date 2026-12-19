import Collatz.Community.Ledger.CommonRankNegativeCentre

namespace CollatzConjecture.SeparateWalletWitness
open Function CommonRankParentTail
open private run minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

def D : ℕ := 865382809755804604755082721536684
def a (t : ℕ) := 1805+6*t
def B (t : ℕ) := 2^(a t)-D

private theorem scale (t j : ℕ) (h : j ≤ a t) :
    2^(a t)=2^j*2^(a t-j) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem row (t : ℕ) :
    B t=244+288*(B t/288) ∧ (56+72*(B t/288))%32=16 := by
  have mod (t : ℕ) : 2^(a t)%1152=896 := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      rw [show a (t+1)=a t+6 by unfold a;omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  have sz:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 112≤a t by unfold a;omega)
  have h:=mod t
  have block : 2^(a t) = 1152*((2^(a t))/1152) + 2^(a t)%1152 := by
    have e:=Nat.mod_add_div (2^(a t)) 1152;omega
  have res : B t%1152=1108 := by unfold B D;omega
  omega

private theorem lower111 (t : ℕ) :
    shortcutStep^[111] (B t)=3*2^(a t-111)-1 := by
  let u:=2^(a t-111)
  have pu : 0<u := Nat.two_pow_pos _
  have h:=scale t 111 (by unfold a;omega)
  have form : B t=(2^111-D)+2^111*(u-1) := by unfold B D;change 2^(a t)=2^111*u at h;omega
  rw [form,shortcutIterate_add_pow,show shortcutStep^[111] (2^111-D)=2 by decide +kernel,
      show shortcutSlope 111 (2^111-D)=3 by decide +kernel]
  change 2+3*(u-1)=3*u-1;omega

private theorem upper668 (t : ℕ) :
    shortcutStep^[668] (9*B t-1)=(9*3^352)*2^(a t-668)-5 := by
  let u:=2^(a t-668)
  have pu : 0<u := Nat.two_pow_pos _
  have h:=scale t 668 (by unfold a;omega)
  have form : 9*B t-1=(9*(2^668-D)-1)+2^668*(9*(u-1)) := by
    unfold B D;change 2^(a t)=2^668*u at h;omega
  rw [form,shortcutIterate_add_pow,
      show shortcutStep^[668] (9*(2^668-D)-1)=9*3^352-5 by decide +kernel,
      show shortcutSlope 668 (9*(2^668-D)-1)=3^352 by decide +kernel]
  change _=(9*3^352)*u-5;omega

theorem purchases (t : ℕ) :
    budget*shortcutStep^[111] (B t) ≤ 1000*B t ∧
    budget*shortcutStep^[668] (9*B t-1) ≤ 1000*B t := by
  have sz:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1805≤a t by unfold a;omega)
  have margin : 999*2^(a t) ≤ 1000*B t := by unfold B D;omega
  have fee {j c d x : ℕ} (h : j ≤ a t) (cheap : budget*c ≤ 999*2^j)
      (f : x=c*2^(a t-j)-d) : budget*x ≤ 1000*B t := by
    have small:=Nat.mul_le_mul_left budget (show x≤c*2^(a t-j) by omega)
    rw [←Nat.mul_assoc] at small
    have bound:=Nat.mul_le_mul_right (2^(a t-j)) cheap
    rw [Nat.mul_assoc 999,←scale t j h] at bound
    exact small.trans (bound.trans margin)
  exact ⟨fee (j:=111) (by unfold a;omega) (by decide +kernel) (lower111 t),
    fee (j:=668) (by unfold a;omega) (by decide +kernel) (upper668 t)⟩

private theorem triple (k u : ℕ) (pos : 5 ≤ u) :
    shortcutStep^[3*k] (2^(3*k)*u-5)=9^k*u-5 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let z:=2^(3*k)*u
    have p : 0<z := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have act : shortcutStep^[3] (8*z-5)=9*z-5 := by
      rw [show 8*z-5=3+2^3*(z-1) by omega,shortcutIterate_add_pow,
        show shortcutStep^[3] 3=4 by decide,show shortcutSlope 3 3=9 by decide];omega
    rw [Nat.mul_succ,iterate_add_apply,pow_add (2:ℕ)]
    rw [show 2^(3*k)*2^3*u=8*z by dsimp [z];ring,act,
      show 9*z=2^(3*k)*(9*u) by dsimp [z];ring,ih _ (by omega),pow_succ]
    congr 1;ring

theorem no_meeting (t j : ℕ) (limit : j≤a t) :
    shortcutStep^[j] (B t) ≠ shortcutStep^[j] (9*B t-1) := by
  let k:=379+2*t
  have eq : a t=3*k+668 := by dsimp [a,k];omega
  have lo : shortcutStep^[a t] (B t)=3^(a t-111)*3-1 := by
    conv_lhs => rw [show a t=(a t-111)+111 by unfold a;omega,iterate_add_apply,lower111,
      Nat.mul_comm 3,run _ _ (by decide)]
  have hi : shortcutStep^[a t] (9*B t-1)=9^k*(9*3^352)-5 := by
    conv_lhs => rw [eq,iterate_add_apply,upper668,show a t-668=3*k by omega,
      Nat.mul_comm (9*3^352),triple _ _ (by decide +kernel)]
  intro hit
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le limit
  have same : shortcutStep^[a t] (B t)=shortcutStep^[a t] (9*B t-1) := by
    rw [show a t=r+j by omega,iterate_add_apply,iterate_add_apply,hit]
  rw [lo,hi] at same
  have pl:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=a t-111)
  have pr:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=k)
  omega

theorem floor (t j : ℕ) (limit : j≤a t) : B t≤2^111*shortcutStep^[j] (B t) := by
  by_cases h : j≤111
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
  obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le (show 111≤j by omega)
  have rem : r≤a t-111 := by omega
  let u:=3*2^(a t-111-r)
  have pu : 0<u := by dsimp [u];positivity
  have split : 3*2^(a t-111)=2^r*u := by
    have eq : (2:ℕ)^r*2^(a t-111-r)=2^(a t-111) := by rw [←pow_add,Nat.add_sub_of_le rem]
    dsimp [u];rw [←eq];ring
  have out : shortcutStep^[j] (B t)=3^r*u-1 := by
    rw [show j=r+111 by omega,iterate_add_apply,lower111,split,run _ _ pu]
  have inc:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) r)
  apply (minimum (B t) 111).trans
  apply Nat.mul_le_mul_left _
  rw [lower111,split,out];omega

#print axioms purchases
#print axioms no_meeting
#print axioms floor
#print axioms row
end CollatzConjecture.SeparateWalletWitness
