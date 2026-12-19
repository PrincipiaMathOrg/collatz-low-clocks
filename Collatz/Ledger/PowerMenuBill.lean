import Collatz.Ledger.PowerMenuJump

/-!
# Counting with a choice made on the full input

Use the one-bit split before making a choice. Charge every allowed
candidate on the odd side, including the ones never used by a selector.
Over all dyadic lengths the bill for the cutoff is at most twice U.
-/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PowerPairTransfer (Inv)
open PowerBoundaryQuartet (total)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 12000000

def Covers (P : ℕ → Prop) (U : ℕ) (S : Finset Move) :=
  ∀ u, U ≤ u → u%2=1 → u%3≠0 → ∃ w ∈ S, (P u ↔ P (w.target u))

variable {P : ℕ → Prop} {x y : Arm} {a b U : ℕ} {S : Finset Move}

theorem odd_loss (inv : Inv P) (hyp : Covers P U S) (p : x.bit b=1) (i : ℕ) :
    loss P (x.child 0 b) (y.child 0 b) i ≤
      (if i<U then 1 else 0) + ∑ w ∈ S, loss P (jump x b p w) (y.child 0 b) i := by
  by_cases t : i<U
  · rw [if_pos t]
    exact (loss_le _ _ _ _).trans (Nat.le_add_right _ _)
  rw [if_neg t,zero_add]
  have e : x.val (2*i+b)%2=1 := by
    rw [Arm.shift]
    unfold Arm.bit at p
    omega
  have g : U ≤ x.val (2*i+b) := by
    unfold Arm.val
    have := Nat.le_mul_of_pos_left (2*i+b) (by positivity : 0 < 3^x.i)
    omega
  obtain ⟨w,hw,c⟩:=hyp _ g e (x.trit _)
  have f : P ((x.child 0 b).val i) ↔ P ((jump x b p w).val i) :=
    (x.labels inv (usual inv) b i).symm.trans (c.trans (jump_label p inv w i).symm)
  change PowerBoundaryQuartet.edge _ _ ≤ _
  rw [propext f]
  exact Finset.single_le_sum (f:=fun v=>loss P (jump x b p v) (y.child 0 b) i)
    (fun _ _ => Nat.zero_le _) hw

theorem odd_total (inv : Inv P) (hyp : Covers P U S) (p : x.bit b=1) (k : ℕ) :
    total (loss P (x.child 0 b) (y.child 0 b)) k ≤
      min k U + ∑ w ∈ S, total (loss P (jump x b p w) (y.child 0 b)) k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total,Finset.sum_add_distrib]
    have a:=odd_loss (y:=y) inv hyp p k
    split at a <;> omega

theorem odd_frac (inv : Inv P) (hyp : Covers P U S) (p : x.bit b=1) (t : ℕ) :
    frac P (x.child 0 b) (y.child 0 b) t ≤
      U/(2:ℝ)^t + ∑ w ∈ S, frac P (jump x b p w) (y.child 0 b) t := by
  unfold frac
  rw [←Finset.sum_div,←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (odd_total (y:=y) inv hyp p (2^t)).trans
    (Nat.add_le_add_right (min_le_right _ U) _)

theorem cutoff (U n : ℕ) : (∑ t ∈ Finset.range n, U/(2:ℝ)^t) ≤ 2*U := by
  have a : (∑ t ∈ Finset.range n, U/(2:ℝ)^t) + 2*U/2^n=2*U := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      convert ih using 1
      ring
  exact (le_add_of_nonneg_right (by positivity)).trans a.le

theorem odd_bill (inv : Inv P) (hyp : Covers P U S) (p : x.bit b=1) (n : ℕ) :
    bill P (x.child 0 b) (y.child 0 b) n ≤
      2*U + ∑ w ∈ S, bill P (jump x b p w) (y.child 0 b) n := by
  have a:=Finset.sum_le_sum (s:=Finset.range n) (fun t _ => odd_frac (y:=y) inv hyp p t)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Finset.range n) (t:=S)] at a
  exact a.trans (add_le_add_left (cutoff U n) _)

theorem menu_succ (inv : Inv P) (hyp : Covers P U S) (p : x.bit b=1)
    (j : a=0 ∧ b=1 ∨ a=1 ∧ b=0) (n : ℕ) :
    bill P x y (n+1) ≤ 1+2*U+(bill P (x.child 0 a) (y.child 0 a) n+
      ∑ w ∈ S, bill P (jump x b p w) (y.child 0 b) n)/2 := by
  linarith only [bill_children (x:=x) (y:=y) inv n j,odd_bill (y:=y) inv hyp p n,
    Nat.cast_nonneg (α:=ℝ) U]

#print axioms odd_loss
#print axioms odd_bill
#print axioms menu_succ
end
end CollatzConjecture.PowerMenu
