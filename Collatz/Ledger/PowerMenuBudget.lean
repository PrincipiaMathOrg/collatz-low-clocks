import Collatz.Ledger.PowerMenuInduction

/-! Uniform constants for the induction over all pairs and horizons. -/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PowerPairTransfer (Inv)
open PairedWalk (State avg lo hi)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 22000000

def fund (d : ℕ) : ℕ := 1+102*(d+1)*2^d

def Eligible (Q m : ℕ) (S : Finset Move) :=
  S.card*10000 ≤ m ∧ ∀ w ∈ S, Legal Q m w

structure Funding (Q m U d : ℕ) (S : Finset Move) (B C : ℝ) : Prop where
  scale : Scale Q m
  lim : Limit d
  room : d ≤ Q
  floor : 1 ≤ B
  ceiling : B ≤ m
  cover : ∀ l ≤ d, 102*(l:ℝ)+1 ≤ B/2^l
  cp : 0 ≤ C
  base : (d:ℝ)+block Q+1 ≤ C
  ordinary : 1 ≤ C*save Q
  jump : 4*(1+2*(U:ℝ)+S.card*(block Q:ℝ)) ≤ C

variable {P : ℕ → Prop} {x y : Arm} {n N l Q m U d : ℕ} {B C : ℝ} {s : State}
  {S : Finset Move}

theorem fund_le (d : ℕ) : d ≤ fund d := by
  have t : 1≤2^d := one_le_pow₀ (by decide)
  have u:=Nat.mul_le_mul_left (102*(d+1)) t
  unfold fund
  omega

theorem fund_div (h : l ≤ d) : 102*(l:ℝ)+1 ≤ (fund d:ℝ)/2^l := by
  have e : (102*l+1)*2^l ≤ fund d := by
    exact le_trans (Nat.mul_le_mul (show 102*l+1≤102*(d+1) by omega)
      (Nat.pow_le_pow_right (by decide) h)) (Nat.le_add_left _ 1)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast e

theorem exists_funding (a : Scale Q m) (lim : Limit d) (u : fund d ≤ m)
    (U : ℕ) (S : Finset Move) : ∃ B C, Funding Q m U d S B C := by
  let C:ℝ:=(d:ℝ)+block Q+1+1/save Q+4*(1+2*(U:ℝ)+S.card*(block Q:ℝ))
  have p:=save_pos Q
  have q:=a.room
  have r:=fund_le d
  refine ⟨fund d,C,a,lim,by omega,?_,by exact_mod_cast u,fun _ h=>fund_div h,
    by unfold C;positivity,?_,?_,?_⟩
  · exact_mod_cast (show 1 ≤ fund d by unfold fund; omega)
  · unfold C
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · unfold C
    rw [←div_le_iff₀ p]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  · unfold C
    exact le_add_of_nonneg_left (by positivity)

theorem Funding.unit (f : Funding Q m U d S B C) (s : State) :
    C ≤ C*cost B Q s := le_mul_of_one_le_right f.cp (f.floor.trans (mincost _ _ _))

theorem small_case (f : Funding Q m U d S B C) (z : N ≤ d+block Q+1) :
    Bound P B Q C N := by
  intro x y s _
  have u : (N:ℝ) ≤ (d:ℝ)+block Q+1 := by exact_mod_cast z
  exact (bill_le P x y N).trans (u.trans (f.base.trans (f.unit s)))

theorem merge_case (inv : Inv P) (f : Funding Q m U d S B C)
    (e : ∀ i<N, Bound P B Q C i) (p : d ≤ N) (a : ordered x y s) (b : Box s) :
    bill P x y N ≤ C*cost B Q s := by
  obtain ⟨l,t,h⟩:=box_hit inv f.lim a b
  have g:=hits (n:=N-l) inv f.cp e (.inl a) h
    (by have:=b.1;have:=f.room;omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at g
  have z : (l:ℝ) ≤ d := by exact_mod_cast t
  linarith only [g,z,f.base,Nat.cast_nonneg (α:=ℝ) (block Q),
    mul_le_mul_of_nonneg_left (f.cover l t) f.cp]

theorem ordinary_case (inv : Inv P) (f : Funding Q m U d S B C)
    (e : Bound P B Q C n) (a : either x y s) (h : s.1<Q) (b : ¬Box s) :
    bill P x y (n+1) ≤ C*cost B Q s := by
  have v:=roll inv e a 1
  rw [Nat.cast_one] at v
  linarith only [v,f.ordinary,mul_le_mul_of_nonneg_left (drop B h b) f.cp]

#print axioms exists_funding
#print axioms merge_case
#print axioms ordinary_case
end
end CollatzConjecture.PowerMenu
