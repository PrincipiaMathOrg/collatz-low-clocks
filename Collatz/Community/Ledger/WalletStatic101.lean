import Collatz.Community.Ledger.WalletStatic101Arms
import Collatz.Community.Ledger.WalletStaticOwnerReference
namespace CollatzConjecture.WalletStatic101
open WalletWholeCalledExit (Y O)
open WalletMatchedCycles (follow)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1500
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem contacts {v U V t:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^(240+t)*V) :
    T^[465] (O v)=T^[257] (C U) ∧
    T^[465+t] (9*O v-1)+1=3^101*(3^(138+t)*V) ∧
    T^[257+t] (9*C U-1)+1=3^(138+t)*V :=by
  have pos : 0<U := by
    by_contra! z
    have zero : U=0 :=by omega
    rw [zero,Nat.mul_zero] at shell
    omega
  have sh0 : 3^130*U=5+2^240*(2^t*V) :=by simpa only [pow_add,Nat.mul_assoc] using shell
  obtain ⟨lowerOwner,upperOwner⟩:=WalletStaticOwnerReference.owner head shell
  have lowerDonor:=lower pos sh0
  have ep : 3^(239+t)=(3:ℕ)^101*3^(138+t) :=
    (congrArg (fun j : ℕ => (3:ℕ)^j) (Nat.add_assoc 101 138 t)).trans (pow_add 3 101 (138+t))
  have scalar : 3^(239+t)*V=3^101*(3^(138+t)*V) :=
    (congrArg (fun n : ℕ=>n*V) ep).trans (Nat.mul_assoc _ _ _)
  exact ⟨lowerOwner.trans lowerDonor.symm,upperOwner.trans scalar,upper pos shell⟩

#print axioms contacts
end CollatzConjecture.WalletStatic101
