import Collatz.Community.Ledger.WalletAdditiveOwner
namespace CollatzConjecture.WalletStaticOwnerReference
open WalletWholeCalledExit (Y O)
local notation "T" => shortcutStep
set_option maxRecDepth 4000
set_option exponentiation.threshold 1500
theorem owner {v U V t : ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V) :
    T^[465] (O v)=1+3^82*(2^t*V) ∧ T^[465+t] (9*O v-1)+1=3^(239+t)*V :=by
  have sh0 : 3^130*U=5+2^240*(2^t*V) :=by simpa only [pow_add,Nat.mul_assoc] using shell
  have sh : 3^130*U=5+2^117*(2^123*(2^t*V)) :=by
    calc
      _=5+2^240*(2^t*V) := sh0
      _=5+2^117*(2^123*(2^t*V)) := by rw [show (2:ℕ)^240=2^117*2^123 by decide +kernel,Nat.mul_assoc]
  let W :=2^t*V
  have ow := WalletAdditiveOwner.owner sh head
  have line : 123329495011708990974900260817232214728824366796574324605061468433916083*O v+1196399277092224325747163495990176004860141392906140709186912862523014666=2^465*W :=by
    calc
      _=2^342*(2^123*W) :=ow
      _=2^465*W :=by rw [←Nat.mul_assoc] <;> rfl
  have shifted : 2^465*W=2^(465+t)*V :=by
    unfold W
    rw [pow_add,Nat.mul_assoc]
  have lowerOwner : T^[465] (O v)=1+3^82*W :=
    WalletAdditiveOwner.even (d:=O v) (V:=W) (t:=0) line
  have ownerPos : 0<O v :=Nat.lt_of_lt_of_le (by decide : 0<139530216754) (Nat.le_add_right _ _)
  have upperOwner := WalletAdditiveOwner.upper (d:=O v) (V:=V) (t:=t) ownerPos (line.trans shifted)
  exact ⟨lowerOwner,upperOwner⟩
#print axioms owner
end CollatzConjecture.WalletStaticOwnerReference
