import Collatz.Community.Ledger.WalletProfileSlopes
import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletMergeRigidity
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
def Eventual (a u b v H : ℕ) :=∃ K,∀ x,K ≤ x → shortcutStep^[H] (u+a*x)=shortcutStep^[H] (v+b*x)
private theorem increment {a u b v H K x : ℕ} (large : K ≤ x)
    (run : ∀ y,K ≤ y → shortcutStep^[H] (u+a*y)=shortcutStep^[H] (v+b*y)) :
    shortcutSlope H (u+a*x)*a=shortcutSlope H (v+b*x)*b :=by
  have l:=run x large
  have h:=run (x+2^H) (large.trans (Nat.le_add_right ..))
  rw [show u+a*(x+2^H)=u+a*x+2^H*a by ring,
    show v+b*(x+2^H)=v+b*x+2^H*b by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,l] at h
  exact Nat.add_left_cancel h
private theorem even_window (u a H K : ℕ) (odd : Odd a) :
    ∃ x,K ≤ x ∧ 2^H∣u+a*x :=by
  obtain ⟨r,_,w,word⟩:=WalletSuffixKernel.residue u a H odd
  refine ⟨r+2^H*K,?_,w+a*K,word K⟩
  have h:=Nat.le_mul_of_pos_left K (Nat.two_pow_pos H);omega
private theorem even_slope (H y : ℕ) : shortcutSlope H (2^H*y)=1:=by
  induction H with
  | zero=>rfl
  | succ h ih=>
    have z : 2^(h+1)*y=2*(2^h*y):=by rw [pow_succ];ring
    have ev : Even (2*(2^h*y)):=⟨2^h*y,by ring⟩
    rw [z,shortcutSlope,ite_eq_left ev,Nat.one_mul,shortcutStep,ite_eq_left ev,
      show 2*(2^h*y)/2=2^h*y by omega];exact ih
private theorem sample {a u b v H : ℕ} (odd : Odd a) (agree : Eventual a u b v H) :
    ∃ x y s, u+a*x=2^H*y ∧ shortcutSlope H (v+b*x)=s ∧ a=s*b ∧
      1 ≤ s ∧ shortcutStep^[H] (v+b*x)=y :=by
  obtain ⟨K,run⟩:=agree
  obtain ⟨x,hu,w,cut⟩:=even_window u a H K odd
  have slopes:=increment hu run
  rw [cut,even_slope,one_mul] at slopes
  have vl : 1 ≤ shortcutSlope H (v+b*x):=by
    have al:=WalletProfileSlopes.one_or_three H (v+b*x);omega
  have dyn:=(run x hu).symm
  rw [cut,Lower16DoublePurchase.halves] at dyn
  exact ⟨x,w,_,cut,rfl,slopes,vl,dyn⟩
theorem forces {a u b v H : ℕ} (ao : Odd a) (bo : Odd b) (agree : Eventual a u b v H) : a=b ∧ u=v :=by
  obtain ⟨K,run⟩:=agree
  obtain ⟨x,y,s,xp,sp,sl,positive,yp⟩:=sample ao ⟨K,run⟩
  obtain ⟨_,_,s',_,_,sr,positive',_⟩:=sample bo ⟨K,fun n k=>(run n k).symm⟩
  have ba : b ≤ a:=sl ▸ Nat.le_mul_of_pos_left _ positive
  have ab : a ≤ b:=sr ▸ Nat.le_mul_of_pos_left _ positive'
  have equal:=Nat.le_antisymm ab ba
  cases equal
  have one : s=1:=Nat.eq_of_mul_eq_mul_right (Odd.pos ao) (sl.symm.trans (Nat.one_mul a).symm)
  obtain ⟨w,cut⟩:=WalletProfileSlopes.constant (sp.trans one)
  rw [cut,Lower16DoublePurchase.halves] at yp
  exact ⟨rfl,Nat.add_right_cancel (xp.trans (yp ▸ cut.symm))⟩
theorem characterization {a u b v : ℕ} (ao : Odd a) (bo : Odd b) :
    (∃ H,Eventual a u b v H) ↔ a=b ∧ u=v :=by
  constructor
  · rintro ⟨H,h⟩;exact forces ao bo h
  · rintro ⟨rfl,rfl⟩;exact ⟨0,0,fun _ _=>rfl⟩
#print axioms forces
end CollatzConjecture.WalletMergeRigidity
