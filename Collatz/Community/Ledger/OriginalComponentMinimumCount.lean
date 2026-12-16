import Collatz.Community.Ledger.OriginalFixedFractionMoment
import Collatz.Community.Ledger.OriginalPhysicalComponents
import Collatz.Ledger.ShortcutBlockTransport
namespace CollatzConjecture.OriginalComponentMinimumCount
set_option maxRecDepth 12000
open Finset OriginalPhysicalComponents
open private least from Collatz.Community.Ledger.OriginalPhysicalComponents

noncomputable def reps (N : ℕ) : Finset ℕ :=by classical exact (range N).filter (fun x=>rep x=x)
noncomputable def shell (n : ℕ) : Finset ℕ :=by
  classical
  exact (reps (2^(20*(n+1)))).filter (fun x=>2^(20*n)≤x)

private theorem in_reps (x N : ℕ) : x∈reps N ↔ x<N ∧ rep x=x :=by
  classical
  simp [reps]

private theorem in_shell (x n : ℕ) : x∈shell n ↔ x∈reps (2^(20*(n+1))) ∧ 2^(20*n)≤x :=by
  classical
  simp only [shell,mem_filter]

private theorem heavy {x H : ℕ} (start : 2^H≤x) (fixed : rep x=x) :
    2^H≤2*3^shortcutOddCount H x :=by
  let M:=2^H
  let j:=x/M
  have mp : 0<M :=Nat.two_pow_pos H
  have jp : 0<j :=Nat.div_pos start mp
  have small : x<M*(j+1) :=by
    have back:=Nat.mod_add_div x M
    have rem:=Nat.mod_lt x mp
    dsimp [j];rw [Nat.mul_add,Nat.mul_one];omega
  have below:=(shortcutIterate_lt_slope_mul_iff H x (j+1)).mpr small
  rw [shortcutSlope_eq_three_pow] at below
  have low:=least (show OriginalPhysicalComponents.Joined x (shortcutStep^[H] x) from ⟨H,0,rfl⟩)
  rw [fixed] at low
  have baseline : j*M≤x :=Nat.div_mul_le_self _ _
  have more:=Nat.mul_le_mul_left (3^shortcutOddCount H x) (show j+1≤2*j by omega)
  change M≤2*3^shortcutOddCount H x
  apply Nat.le_of_mul_le_mul_right _ jp
  nlinarith only [baseline,low,below,more]

private theorem shell_aux (n K : ℕ) (eqK : K=2^20) : (shell n).card≤(K*5)*2^(19*n) :=by
  classical
  let M:=2^(20*n)
  let idx (x : ℕ):=(x/M,x%M)
  have cnt : (shell n).card≤((range K).product (OriginalFixedFractionMoment.rare 1 n)).card :=by
    apply card_le_card_of_injOn idx
    · intro x hx
      change x∈shell n at hx
      have facts:=(in_shell x n).mp hx
      have lo:=facts.2
      have physic:=(in_reps x (2^(20*(n+1)))).mp facts.1
      have lt:=physic.1
      have fix:=physic.2
      have factor : (2:ℕ)^(20*(n+1))=K*M :=by rw [eqK];dsimp [M];rw [Nat.mul_add,Nat.mul_one,pow_add];ac_rfl
      rw [factor] at lt
      apply mem_product.mpr
      refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr lt),?_⟩
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
      change 2^(20*n)≤24*1^2*3^shortcutOddCount (20*n) (x%2^(20*n))
      rw [shortcutOddCount_mod_pow]
      have need:=heavy lo fix
      omega
    · intro x _ y _ eq
      have a:=congrArg Prod.fst eq
      have b:=congrArg Prod.snd eq
      change x/M=y/M at a
      change x%M=y%M at b
      have back:=Nat.mod_add_div x M
      rw [a,b,Nat.mod_add_div] at back
      exact back.symm
  have converted : (shell n).card≤K*(OriginalFixedFractionMoment.rare 1 n).card :=by simpa using cnt
  have tail:=OriginalFixedFractionMoment.bound 1 n
  simpa only [Nat.mul_one,Nat.mul_assoc] using converted.trans (Nat.mul_le_mul_left _ tail)

theorem shell_bound (n : ℕ) : (shell n).card≤(2^20*5)*2^(19*n) :=
  shell_aux n (2^20) rfl

theorem count (n : ℕ) : (reps (2^(20*n))).card≤11*2^(19*n) :=by
  classical
  induction n with
  | zero =>
    have inc : reps (2^(20*0))⊆range 1 :=by simp only [Nat.mul_zero,pow_zero,reps];exact filter_subset _ _
    have k:=card_le_card inc
    simpa using k.trans (by decide : (range 1).card≤11)
  | succ n ih =>
    have inc : reps (2^(20*(n+1)))⊆reps (2^(20*n))∪shell n :=by
      intro x hx
      by_cases large : 2^(20*n)≤x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,large⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hx).2⟩)
    have length:= (card_le_card inc).trans (card_union_le _ _)
    have bound:=length.trans (Nat.add_le_add ih (shell_bound _))
    have price : (2:ℕ)^(19*(n+1))=2^(19*n)*2^19 :=by rw [Nat.mul_succ,pow_add]
    rw [price];omega
#print axioms shell_bound
#print axioms count
end CollatzConjecture.OriginalComponentMinimumCount
