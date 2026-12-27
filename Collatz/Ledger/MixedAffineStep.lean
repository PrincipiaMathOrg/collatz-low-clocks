import Collatz.Ledger.MixedAffineWait

/-!
# Two odd affine forms along shortcut trajectories

A fresh bit is read on both arms at once. The gap is signed.
A differing letter moves it one unit in either direction with equal probabilities.
-/
namespace CollatzConjecture.MixedAffine
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

structure Arm where
  base : ℕ
  odd : base%2=1
  exp : ℕ
  add : ℕ

namespace Arm

variable (x : Arm)

def slope := x.base * 3^x.exp
def val (n : ℕ) := x.slope*n+x.add
def bit (r : ℕ) := x.val r%2
def child (r : ℕ) : Arm :=
  ⟨x.base,x.odd,x.exp+x.bit r,shortcutStep (x.val r)⟩

theorem pow_odd (k : ℕ) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ];omega

theorem fair : x.bit 0 + x.bit 1 = 1 := by
  have o : x.slope%2=1 := by rw [slope,Nat.mul_mod,x.odd,pow_odd]
  simp only [bit,val,mul_zero,zero_add,mul_one]
  omega

theorem bits (r : ℕ) : x.bit r=0 ∨ x.bit r=1 := by unfold bit;omega

theorem twice (r : ℕ) :
    2*(x.child r).add=3^(x.bit r)*x.val r + x.bit r := by
  change 2*shortcutStep (x.val r) = _
  simp only [shortcutStep,Nat.even_iff]
  unfold bit
  split
  · rename_i e
    rw [e,pow_zero]
    omega
  · rw [show x.val r%2=1 by omega,pow_one]
    omega

theorem step (r n : ℕ) : shortcutStep (x.val (2*n+r)) = (x.child r).val n := by
  have a : x.val (2*n+r) = 2*x.slope*n+x.val r := by unfold val;ring
  have b : (x.child r).slope = 3^(x.bit r)*x.slope := by
    simp only [slope,child,pow_add]
    ring
  have l : x.val (2*n+r)%2=x.bit r := by
    rw [a,mul_assoc]
    unfold bit
    omega
  have u : 2*shortcutStep (x.val (2*n+r)) =
      3^(x.bit r)*x.val (2*n+r)+x.bit r := by
    rw [←l]
    exact x.twice (2*n+r)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  change _ = 2*((x.child r).slope*n+(x.child r).add)
  rw [u,a,Nat.mul_add 2 _ (x.child r).add,twice,b]
  ring

end Arm

structure Pair where
  left : Arm
  right : Arm

namespace Pair
variable (s : Pair)

def child (r : ℕ) : Pair := ⟨s.left.child r,s.right.child r⟩
def gap : ℤ := (s.left.exp:ℤ)-s.right.exp
def delta : ℤ := (s.left.add:ℤ)-s.right.add
def slopeDiff : ℤ := (s.left.slope:ℤ)-s.right.slope
def reduced (d : ℤ) : ℤ :=
  (s.left.base:ℤ)*3^d.toNat - (s.right.base:ℤ)*3^(-d).toNat

theorem reduced_child (d : ℤ) (r : ℕ) : (s.child r).reduced d = s.reduced d := rfl

theorem gap_child (r : ℕ) :
    (s.child r).gap = s.gap + (s.left.bit r:ℤ)-s.right.bit r := by
  simp only [gap,child,Arm.child,Nat.cast_add]
  ring

theorem gap_fair :
    ((s.child 0).gap=s.gap ∧ (s.child 1).gap=s.gap ∧ (2:ℤ)∣s.delta) ∨
    ((((s.child 0).gap=s.gap+1 ∧ (s.child 1).gap=s.gap-1) ∨
      ((s.child 0).gap=s.gap-1 ∧ (s.child 1).gap=s.gap+1)) ∧ ¬(2:ℤ)∣s.delta) := by
  rw [gap_child,gap_child]
  have l:=s.left.fair
  have r:=s.right.fair
  have x : s.left.bit 0=s.left.add%2 := by simp [Arm.bit,Arm.val]
  have y : s.right.bit 0=s.right.add%2 := by simp [Arm.bit,Arm.val]
  unfold delta
  omega

theorem reduce (d : ℤ) (e : s.gap=d) :
    s.slopeDiff = 3^(min s.left.exp s.right.exp)*s.reduced d := by
  have l : s.left.exp = min s.left.exp s.right.exp + d.toNat := by unfold gap at e;omega
  have r : s.right.exp = min s.left.exp s.right.exp + (-d).toNat := by unfold gap at e;omega
  unfold slopeDiff Arm.slope reduced
  push_cast
  rw [←show (3:ℤ)^(min s.left.exp s.right.exp)*3^d.toNat=3^s.left.exp by
         rw [←pow_add,←l],
      ←show (3:ℤ)^(min s.left.exp s.right.exp)*3^(-d).toNat=3^s.right.exp by
         rw [←pow_add,←r]]
  ring

theorem exact_here {d : ℤ} {p : ℕ} (h : Exact p (s.reduced d)) (e : s.gap=d) :
    Exact p s.slopeDiff := by
  rw [s.reduce d e]
  suffices ∀ k : ℕ, Exact p (3^k*s.reduced d) from this _
  intro k
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc,Exact,cancel_three,cancel_three]
    exact ih

theorem diff (r : ℕ) (same : s.left.bit r=s.right.bit r) :
    2*(s.child r).delta=(3:ℤ)^(s.left.bit r)*(s.delta+r*s.slopeDiff) := by
  have x := congrArg (fun j : ℕ => (j:ℤ)) (s.left.twice r)
  have y := congrArg (fun j : ℕ => (j:ℤ)) (s.right.twice r)
  rw [←same] at y
  unfold Arm.val at x y
  push_cast at x y
  simp only [delta,child,slopeDiff]
  linear_combination x - y

theorem wait_pair {p : ℕ} (h : Exact p s.slopeDiff)
    (u : (s.child 0).gap=s.gap) (v : (s.child 1).gap=s.gap) :
    waitCost p (s.child 0).delta + waitCost p (s.child 1).delta + 2 =
      2*waitCost p s.delta := by
  rw [gap_child] at u v
  have a := s.diff 0 (by omega)
  have b := s.diff 1 (by omega)
  norm_num only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul] at a b
  have z (r : ℕ) : (3:ℤ)^s.left.bit r=1 ∨ (3:ℤ)^s.left.bit r=3 := by
    rcases s.left.bits r with e|e <;> simp [e]
  exact wait_step h (z 0) (z 1) a b

end Pair
#print axioms Arm.step
#print axioms Pair.gap_fair
#print axioms Pair.wait_pair
end
end CollatzConjecture.MixedAffine
