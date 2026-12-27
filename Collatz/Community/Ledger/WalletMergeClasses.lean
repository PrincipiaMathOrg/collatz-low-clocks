import Collatz.Community.Ledger.WalletMergeRigidity
import Collatz.Community.Ledger.WalletWholePairBook
namespace CollatzConjecture.WalletMergeClasses
open private odd_coeff from Collatz.Community.Ledger.WalletWholePairBook
set_option maxHeartbeats 500000
def atDepth (u a v b d r : ℕ) :=shortcutStep^[d] (u+a*r)=shortcutStep^[d] (v+b*r) ∧
    shortcutSlope d (u+a*r)*a=shortcutSlope d (v+b*r)*b
instance (u a v b d r : ℕ) : Decidable (atDepth u a v b d r):=by unfold atDepth;infer_instance
def bounded (u a v b d r m : ℕ) :=∃ K H,∀ n,K ≤ n → ∃ j ≤ H,
    shortcutStep^[j] (u+a*(r+2^d*m*n))=shortcutStep^[j] (v+b*(r+2^d*m*n))
theorem propagate {x y i j : ℕ} (le : i ≤ j) (atI : shortcutStep^[i] x=shortcutStep^[i] y) :
    shortcutStep^[j] x=shortcutStep^[j] y:=by
  have ij : j=(j-i)+i:=by omega
  rw [ij,Function.iterate_add_apply,Function.iterate_add_apply,atI]
theorem line (u a d r m n : ℕ) : shortcutStep^[d] (u+a*(r+2^d*m*n))=
    shortcutStep^[d] (u+a*r)+(shortcutSlope d (u+a*r)*a*m)*n :=by
  rw [show u+a*(r+2^d*m*n)=(u+a*r)+2^d*(a*m*n) by ring,shortcutIterate_add_pow];ring
theorem all {u a v b d r : ℕ} (ok : atDepth u a v b d r) (m n : ℕ) :
    shortcutStep^[d] (u+a*(r+2^d*m*n))=shortcutStep^[d] (v+b*(r+2^d*m*n)) :=by
  rw [line,line,ok.1,ok.2]
theorem exact {u a v b d r m : ℕ} (ao : Odd a) (bo : Odd b) (mo : Odd m) :
    bounded u a v b d r m ↔ atDepth u a v b d r :=by
  constructor
  · rintro ⟨K,H,run⟩
    let L:=shortcutStep^[d] (u+a*r)
    let R:=shortcutStep^[d] (v+b*r)
    let c:=shortcutSlope d (u+a*r)*a
    let e:=shortcutSlope d (v+b*r)*b
    have clk : WalletMergeRigidity.Eventual (c*m) L (e*m) R H:=by
      refine ⟨K,?_⟩;intro n large
      obtain ⟨i,le,atI⟩:=run n large
      have late:=propagate (le.trans (Nat.le_add_right H d)) atI
      rw [Function.iterate_add_apply (m:=H) (n:=d),Function.iterate_add_apply (m:=H) (n:=d),line,line] at late
      exact late
    obtain ⟨same,base⟩:=WalletMergeRigidity.forces (((odd_coeff ..).mul ao).mul mo) (((odd_coeff ..).mul bo).mul mo) clk
    exact ⟨base,Nat.eq_of_mul_eq_mul_right (Odd.pos mo) same⟩
  · intro ok;exact ⟨0,d,fun n _=>⟨d,le_rfl,all ok m n⟩⟩
theorem extend {u a v b d r e : ℕ} (hit : atDepth u a v b d r) (depth : d ≤ e) (m n : ℕ) :
    shortcutStep^[e] (u+a*(r+2^e*m*n))=shortcutStep^[e] (v+b*(r+2^e*m*n)) :=by
  have h:=all hit (2^(e-d)*m) n
  have f : 2^d*(2^(e-d)*m)=2^e*m:=by rw [←Nat.mul_assoc,←pow_add,show d+(e-d)=e by omega]
  rw [f] at h;exact propagate depth h
#print axioms exact
end CollatzConjecture.WalletMergeClasses
