import Collatz.Community.Ledger.WalletLeastStaticArithmetic
import Collatz.Community.Ledger.WalletLeastStaticArms
import Collatz.Community.Ledger.WalletBoundedPaid
namespace CollatzConjecture.WalletLeastStaticPack
open WalletWholeCalledExit (Y O)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1200
set_option maxRecDepth 5000
private theorem horizon (a b t r:ℕ) (la:a≤465) (lb:b≤465) :
    465≤465+t+r ∧ a≤465+t+r ∧ r+(465+t)≤465+t+r ∧ r+(b+t)≤465+t+r :=by omega
private theorem combine {f:ℕ→ℕ} {r a b x y:ℕ} (h:f^[r] (f^[a] x)=f^[r] (f^[b] y)) :
    f^[r+a] x=f^[r+b] y :=by simpa only [Function.iterate_add_apply] using h
theorem package {v c a b t r : ℕ} (W:ℕ→ℕ) (pos:0<c) (one:c%9=1)
    (fee:W c<W (O v)) (lo : T^[465] (O v)=T^[a] c) (la:a≤465)
    (up: T^[r] (T^[465+t] (9*O v-1))=T^[r] (T^[b+t] (9*c-1))) (lb:b≤465) :
    WalletBoundedPaid.Bounded W (O v/288) ((465+t)+r) :=by
  have shadow : Row314CommonRank.parent (O v/288)=O v :=by clear * - v;unfold Row314CommonRank.parent O;omega
  obtain ⟨A,B,C,D⟩:=horizon a b t r la lb
  refine Or.inr (Or.inr (Or.inl ⟨c,pos,one,?_,?_,?_⟩))
  · rwa [shadow]
  · rw [shadow]
    exact ⟨465,A,a,B,lo⟩
  · rw [shadow]
    exact ⟨r+(465+t),C,r+(b+t),D,combine up⟩

theorem endpoint {x a : ℕ} (h:x+1=a) : x=a-1 :=by omega

#print axioms package
end CollatzConjecture.WalletLeastStaticPack
