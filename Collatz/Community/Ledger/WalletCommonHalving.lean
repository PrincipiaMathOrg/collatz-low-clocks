import Collatz.Community.Ledger.WalletMergedFamilies
namespace CollatzConjecture.WalletCommonHalving
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible tailArm eval_prefix)
open WalletSuffixKernel (residue)
set_option maxHeartbeats 600000
theorem subword (p : Arm) (s a C : ℕ) (sp : 0<s) (ap : 0<a) :
    ∃ g z : ℕ,z<2^g ∧ ∀ n,∃ u : ℕ,
      shortcutStep^[g] (val p (z+2^g*n))=u ∧ C*u<s+a*(z+2^g*n) :=by
  let g:=(C*(p.base+p.slope)).log2+1
  have big : C*(p.base+p.slope)<2^g:=Nat.lt_log2_self
  obtain ⟨r,rb,w,all⟩:=residue p.base p.slope g p.odd
  refine ⟨g,r,rb,?_⟩;intro n
  let t:=r+2^g*n
  let u:=w+p.slope*n
  have receipt : val p t=2^g*u:=all n
  have basic : C*(val p t) ≤ C*(p.base+p.slope)*(t+1):=by
    have e : p.base+p.slope*t ≤ (p.base+p.slope)*(t+1):=by rw [Nat.mul_add (p.base+p.slope) t 1,Nat.mul_one,Nat.add_mul];omega
    exact (Nat.mul_le_mul_left C e).trans_eq (Nat.mul_assoc ..).symm
  have cheap : C*u<t+1:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^g)
    calc
      _ = C*(2^g*u) :=by ring
      _ = C*(val p t) :=congrArg (C*·) receipt.symm
      _ ≤ _ :=basic
      _ < _ :=Nat.mul_lt_mul_of_pos_right big (Nat.succ_pos t)
  have bound:=Nat.le_mul_of_pos_left t ap
  exact ⟨u,(congrArg (shortcutStep^[g]) receipt).trans (Lower16DoublePurchase.halves g u),
    cheap.trans_le (show t+1 ≤ s+a*t by omega)⟩
theorem finite (p : Arm) (L : List Arm) (compat : ∀ q∈L,Compatible p q)
    (d s m b a C : ℕ) (mo : Odd m) (bp : 0<b) (ap : 0<a) :
    ∃ h z : ℕ,z<2^h ∧ ∀ n,let x:=s+2^d*m*(z+2^h*n)
      ∃ u, C*u<b+a*x ∧ shortcutStep^[h+d] (val p x)=u ∧
        ∀ q∈L,shortcutStep^[h+d] (val q x)=u :=by
  obtain ⟨k,r,rb,win⟩:=WalletMergedFamilies.finite p L compat d s m mo
  let S:=s+2^d*m*r
  let A:=2^(k+d)*m
  let P:=tailArm p (k+d) S m mo
  have mp:=Odd.pos mo
  have apos : 0<a*A:=by dsimp [A];positivity
  obtain ⟨g,w,wb,ok⟩:=subword P (b+a*S) (a*A) C (by omega) apos
  refine ⟨g+k,r+2^k*w,?_,?_⟩
  · have bound:=Nat.mul_le_mul_left (2^k) (show w+1 ≤ 2^g by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound;rw [Nat.add_comm g k,pow_add];omega
  intro n
  let y:=w+2^g*n
  let x:=S+A*y
  have shape : s+2^d*m*(r+2^k*w+2^(g+k)*n)=x:=by dsimp only [S,A,x,y];rw [pow_add,pow_add];ring
  have eq : s+2^d*m*(r+2^k*y)=x:=by dsimp only [S,A,x];rw [pow_add];ring
  dsimp only;rw [shape,show g+k+d=g+(k+d) by omega]
  obtain ⟨u,source,cheap⟩:=ok n
  have same : val P y=shortcutStep^[k+d] (val p x):=eval_prefix p (k+d) S m y mo
  have price : b+a*S+a*A*(w+2^g*n)=b+a*x:=by dsimp only [x,y];ring
  have last : shortcutStep^[g+(k+d)] (val p x)=u:=(Function.iterate_add_apply ..).trans ((congrArg (shortcutStep^[g]) same.symm).trans source)
  refine ⟨u,price ▸ cheap,last,?_⟩;intro q found
  have meet:=win q found y;dsimp only at meet;rw [eq] at meet
  exact (WalletMergeClasses.propagate (Nat.le_add_left (k+d) g) meet).symm.trans last
#print axioms finite
end CollatzConjecture.WalletCommonHalving
