import Collatz.Ledger.PowerSignedHart

/-!
# The saving on one prescribed run of odd letters

At exponent gap at least k+3 follow the lower arm for k odd steps.
Each sibling is controlled at an earlier time. The terminal move
is followed by one more split, so it never calls the estimate at
the current time even when k is zero.
-/
namespace CollatzConjecture.PowerSignedHart
open PowerHart
open PowerPairTransfer (Inv)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 24000000

variable {P : ℕ → Prop} {s j k q N : ℕ} {C : ℝ} (x y : Arm)

theorem plain (inv : Inv P) (h : x.i < y.i) (p : 0 < N)
    (e : Earlier P q C N) : bill P x y N ≤ C+price x y q+101-3*spread x y := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
  have a:=e n (by omega) (x.child 0 0) (y.child 0 0)
  have b:=e n (by omega) (x.child 0 1) (y.child 0 1)
  have step:=bill_succ x y inv (usual inv) (usual inv) n
  have cost:=ordinary x y q h
  unfold after at cost
  linarith only [a,b,step,cost]

theorem room (r : ℕ) (h : x.i+(k+1)+3 ≤ y.i) :
    (x.child 0 r).i+k+3 ≤ (y.child 0 r).i := by
  have:=x.bits r
  simp only [Arm.child,Arm.rise,zero_add,one_mul]
  omega

theorem gain (inv : Inv P) (rule : Step P s) (depth : j+k=s)
    (h : x.i+k+3 ≤ y.i) (a : Ready x j) (l : k < N) (e : Earlier P q C N) :
    bill P x y N ≤ C+price x y q+200*spread x y+301*((k:ℝ)+1)-weight q/2^k := by
  induction k generalizing j x y N with
  | zero =>
    rw [add_zero] at depth
    subst j
    rw [move x y rule a,Nat.cast_zero,pow_zero]
    have u:=plain (boost x) y inv (show x.i+2 < y.i by omega) l e
    linarith only [u,price_move x y q (by omega),weight_pos q,spread_nonneg (boost x) y]
  | succ k ih =>
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
    have down : Earlier P q C n := fun i z => e i (by omega)
    have saved (r : ℕ) (o : x.bit r=1) :=
      ih (x.child 0 r) (y.child 0 r) (show (j+1)+k=s by omega)
        (room x y r h) (advance x r o a) (by omega : k < n) down
    have step:=bill_succ x y inv (usual inv) (usual inv) n
    have d:=ordinary_spread x y (by omega) 0
    have cost:=ordinary x y q (by omega)
    unfold after at cost
    have z:=spread_nonneg x y
    have t : (0:ℝ) ≤ k := by positivity
    rw [Nat.cast_succ,pow_succ,←div_div]
    rcases x.bits 0 with b|b
    · have u:=saved 1 (by have:=x.fair;omega)
      have v:=e n (by omega) (x.child 0 0) (y.child 0 0)
      linarith only [step,cost,d,z,t,u,v,spread_nonneg (x.child 0 0) (y.child 0 0)]
    have u:=saved 0 b
    have v:=e n (by omega) (x.child 0 1) (y.child 0 1)
    linarith only [step,cost,d,z,t,u,v,spread_nonneg (x.child 0 1) (y.child 0 1)]

def width (s : ℕ) := 2*s+3

theorem generous (s : ℕ) :
    20000 + 301*((s:ℝ)+1) ≤ weight (width s)/2^s := by
  have a : (s:ℝ)+1 ≤ 2^s := by exact_mod_cast (show s+1 ≤ 2^s from Nat.lt_two_pow_self)
  have b : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  rw [le_div_iff₀ (by positivity),weight]
  calc
    _ ≤ 30000*(2:ℝ)^s*2^s := mul_le_mul_of_nonneg_right
      (by linarith only [a,b]) (by positivity)
    _ = 30000*(2:ℝ)^(s+s) := by rw [pow_add,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ 3 by norm_num) _).trans
        (pow_le_pow_right₀ (by norm_num) (by unfold width;omega))

theorem high (inv : Inv P) (rule : Step P s) (h : x.i+width s+1 ≤ y.i)
    (d : spread x y ≤ 100) (l : s < N) (e : Earlier P (width s) C N) :
    bill P x y N ≤ C+price x y (width s) := by
  have a:=gain x y inv rule (zero_add s) (by unfold width at h;omega) (start x) l e
  linarith only [a,d,generous s]

#print axioms gain
#print axioms generous
#print axioms high
end
end CollatzConjecture.PowerSignedHart
