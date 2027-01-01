import Collatz.Community.Ledger.WalletAdditiveOwner
namespace CollatzConjecture.WalletStatic101
open WalletWholeCalledExit (Y O)
open WalletMatchedCycles (follow)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1500
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def C (U:ℕ) : ℕ :=217176274+143327232*(2*3^85*U-2)
theorem on_ray (U:ℕ) : ∃ s,C U=217176274+143327232*s:=⟨_,rfl⟩

theorem linear {U:ℕ} (pos:0<U) :
    C U+69478190=2^17*3^92*U :=by
  have twice:2≤2*3^85*U:=by calc
    2 ≤ 2*3^85 :=by decide +kernel
    _ ≤ 2*3^85*U := Nat.le_mul_of_pos_right _ pos
  unfold C
  omega

theorem cash {U v:ℕ} (pos : 0<U) (head : Y v+112=2^199*U) : 2^30*C U<O v :=by
  have h:=linear pos
  unfold Y at head
  unfold O
  norm_num at head h ⊢
  linarith only [head,h,Nat.zero_le v]

theorem form {U W:ℕ} (pos:0<U) (shell:3^130*U=5+2^240*W) :
    3^38*C U+93854732302310502227383550=2^257*W :=by
  have h:=linear pos
  norm_num at shell h ⊢
  linarith only [h,shell]


#print axioms form
#print axioms cash

end CollatzConjecture.WalletStatic101
