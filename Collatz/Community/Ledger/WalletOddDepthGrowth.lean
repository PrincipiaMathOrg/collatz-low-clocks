import Collatz.Community.Ledger.WalletOddBudgetSparse
import Collatz.Community.Ledger.WalletAffineOrbitBlocks
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.WalletOddDepthGrowth
open WalletWholeWindow (T)
open WalletOddBudgetSparse (Back)
open PairedWalk (Sparse hits)

theorem halving (e b : ℕ) : shortcutOddCount e (2^e*b)=0 :=by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc,shortcutOddCount]
    have ev : Even (2*(2^e*b)) :=⟨2^e*b,by omega⟩
    rw [if_pos ev,shortcutStep,if_pos ev,Nat.mul_div_cancel_left _ (by decide),ih]

theorem fixed_windows (L m s b : ℕ) (mp : 0 < m) (unit : ¬3∣b) :
    ∃ q,∀ H,∃ t j,H≤t ∧ H≤j ∧ t ≡ s [MOD m] ∧ ∀ i≤L,
      T^[j] (t+i)=b ∧ shortcutOddCount j (t+i)≤q :=by
  obtain ⟨f,r,_,_,pair⟩:=WalletWholeWindow.extend (L+2*m) 0 0
  refine ⟨f,?_⟩
  intro H
  obtain ⟨u,e,ub,eb,fin⟩:=WalletAffineOrbitBlocks.dyadic_pay f r b H unit
  let x:=r+2^f*u
  have ux : u≤x :=by have:=Nat.le_mul_of_pos_left u (Nat.two_pow_pos f);dsimp [x];omega
  obtain ⟨v,vs,addr⟩:=WalletThickOrbitBasins.offset x m s mp
  refine ⟨x+v,e+f,by omega,by omega,addr,?_⟩
  intro i hi
  have joined : T^[f] (x+v+i)=2^e*b :=by
    rw [Nat.add_assoc]
    exact (pair (v+i) (by omega) u).trans fin
  constructor
  · rw [Function.iterate_add_apply,joined,WalletWholeWindow.halves]
  change shortcutStep^[f] (x+v+i)=2^e*b at joined
  rw [Nat.add_comm e f,shortcutOddCount_add,joined,halving,Nat.add_zero]
  exact shortcutOddCount_le .. 

theorem full {S : ℕ→Prop} {b : ℕ} (sb : S b) (unit : ¬3∣b) (Q : ℕ→ℕ)
    (late : ∀ q,∃ B,∀ n,B≤n→q≤Q n) (L m s H : ℕ) (mp : 0 < m) :
    ∃ t,H≤t ∧ t ≡ s [MOD m] ∧ ∀ i≤L,Back S Q (t+i) :=by
  obtain ⟨q,replay⟩:=fixed_windows L m s b mp unit
  obtain ⟨B,cut⟩:=late q
  obtain ⟨t,j,tb,_,phase,win⟩:=replay (max H B)
  refine ⟨t,by omega,phase,?_⟩
  intro i hi
  obtain ⟨go,small⟩:=win i hi
  exact ⟨j,go ▸ sb,small.trans (cut _ (by omega))⟩

theorem thick_not_sparse {P : ℕ→Prop} (thick : ∀ L,∃ t,∀ i≤L,P (t+i)) : ¬Sparse P :=by
  classical
  intro thin
  obtain ⟨M,cap⟩:=thin (1/2) (by norm_num)
  obtain ⟨t,win⟩:=thick (M+1)
  have all : hits P t (M+1)=M+1 :=by
    unfold hits
    rw [Finset.filter_true_of_mem]
    · simp
    · intro i hi;exact win i (Finset.mem_range.mp hi).le
  have bad:=cap (M+1) (by omega) t
  rw [all] at bad
  push_cast at bad
  linarith [Nat.cast_nonneg (α:=ℝ) M]

theorem nonnull {S : ℕ→Prop} {b : ℕ} (sb : S b) (unit : ¬3∣b) (Q : ℕ→ℕ)
    (late : ∀ q,∃ B,∀ n,B≤n→q≤Q n) : ¬Sparse (Back S Q) :=by
  apply thick_not_sparse
  intro L
  obtain ⟨t,_,_,win⟩:=full sb unit Q late L 1 0 0 (by decide)
  exact ⟨t,win⟩

#print axioms fixed_windows
#print axioms full
#print axioms nonnull
end CollatzConjecture.WalletOddDepthGrowth
