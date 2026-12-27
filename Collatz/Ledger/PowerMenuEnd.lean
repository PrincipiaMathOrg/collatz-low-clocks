import Collatz.Ledger.PowerMenuBudget

/-!
# A finite list of input-dependent returns suffices

The hypothesis only asks for a single choice on each full input.
The constants in the induction are independent of both affine arms.
-/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PowerPairTransfer (Inv)
open PairedWalk (State avg lo hi)
open PowerBoundaryVariation (D)
open PowerBoundaryMeans (Small mass)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 22000000

variable {P : ℕ → Prop} {x y : Arm} {n N l Q m U d : ℕ} {B C : ℝ} {s : State}
  {S : Finset Move}

theorem menu_case (inv : Inv P) (f : Funding Q m U d S B C) (g : Eligible Q m S)
    (hyp : Covers P U S) (e : ∀ i<n+1, Bound P B Q C i)
    (p : block Q ≤ n) (a : ordered x y s) (h : Q ≤ s.1) :
    bill P x y (n+1) ≤ C*cost B Q s := by
  obtain ⟨i,j,r,t,o⟩:=split x
  have b : 0≤B := le_trans zero_le_one f.floor
  have k:=e n (by omega) (.inl (even_child a t))
  have l:=mul_le_mul_of_nonneg_left (lo_cost f.scale h b) f.cp
  have z (w : Move) (hw : w ∈ S) :
      bill P (jump x j o w) (y.child 0 j) n ≤ (block Q:ℝ)+C*share Q m s := by
    obtain ⟨v,hv⟩:=choose_shape (jump x j o w) (y.child 0 j)
    have d₀:=jump_reset f.scale a h o (g.2 w hw) hv
    have t₀:=roll inv (e (n-block Q) (by omega)) hv (block Q)
    rw [Nat.sub_add_cancel p] at t₀
    exact t₀.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (reset_cost f.scale d₀ f.ceiling) f.cp) _)
  have q:=Finset.sum_le_sum z
  rw [Finset.sum_const,nsmul_eq_mul] at q
  have j₀:=mul_le_mul_of_nonneg_left (affordable f.scale h b S.card g.1) f.cp
  linarith only [menu_succ (y:=y) inv hyp o r n,q,j₀,k,l,f.jump,f.unit s,f.cp,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (Nat.cast_nonneg (α:=ℝ) (block Q)),
    Nat.cast_nonneg (α:=ℝ) U]

theorem control (inv : Inv P) (f : Funding Q m U d S B C) (g : Eligible Q m S)
    (hyp : Covers P U S) (N : ℕ) : Bound P B Q C N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases w : N ≤ d+block Q+1
    · exact small_case f w
    have aux : ∀ {x y : Arm} {s : State}, ordered x y s → bill P x y N ≤ C*cost B Q s := by
      intro x y s a
      by_cases b : Box s
      · exact merge_case inv f ih (by omega) a b
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
      by_cases h : s.1<Q
      · exact ordinary_case inv f (ih n (by omega)) (.inl a) h b
      exact menu_case inv f g hyp ih (by omega) a (by omega)
    intro x y s a
    rcases a with a|a
    · exact aux a
    rw [bill_symm]
    exact aux a

theorem sum (inv : Inv P) (a : Scale Q m) (lim : Limit d) (u : fund d ≤ m)
    (g : Eligible Q m S) (hyp : Covers P U S) (x y : Arm) : Summable (frac P x y) := by
  obtain ⟨B,C,f⟩:=exists_funding a lim u U S
  obtain ⟨s,h⟩:=choose_shape x y
  apply summable_of_sum_range_le (c:=C*cost B Q s)
  · intro n
    unfold frac
    positivity
  exact fun N=>control inv f g hyp N h

theorem small_line (inv : Inv P) (a : Scale Q m) (lim : Limit d) (u : fund d ≤ m)
    (g : Eligible Q m S) (hyp : Covers P U S) : Small (D P) := by
  have z:=(sum inv a lim u g hyp firstArm nextArm).comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) by intro i j e;dsimp at e;omega)
  have e : mass (D P)=frac P firstArm nextArm ∘ (fun n : ℕ => 2*n) := by
    funext n
    simp only [mass,D,Function.comp_apply,frac,adjacent,pow_mul]
    norm_num
  change Summable (mass (D P))
  rw [e]
  exact z

theorem from_menu (a : Scale Q m) (lim : Limit d) (u : fund d ≤ m)
    (g : Eligible Q m S) (hyp : Covers ReachesOne U S) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz (PowerBoundaryBasin.basin (small_line invariant a lim u g hyp))

#print axioms menu_case
#print axioms control
#print axioms sum
#print axioms small_line
#print axioms from_menu
end
end CollatzConjecture.PowerMenu
