import Collatz.Ledger.PowerHartChoice
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite sums of disagreement fractions

A single agreeing class of depth d saves a share 2^(-d) of the
additive constant. Follow just that class. Bound each sibling using
the induction hypothesis. No limiting probability space is needed.
-/
namespace CollatzConjecture.PowerHart
open PowerPairTransfer (Inv)
noncomputable section
set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

variable {P : ℕ → Prop} {q L d N : ℕ} {C : ℝ}

def Earlier (P : ℕ → Prop) (q : ℕ) (C : ℝ) (N : ℕ) :=
  ∀ n, n < N → ∀ x y, bill P x y n ≤ C + price x y q

theorem saving (inv : Inv P) (x y : Arm) (h : Hit P x y d)
    (l : d ≤ N) (e : Earlier P q C N) :
    bill P x y N ≤ C+price x y q+d*(weight q+101)-C/2^d := by
  induction d generalizing x y N with
  | zero =>
    rw [hit_zero x y h,Nat.cast_zero,pow_zero]
    linarith only [price_nonneg x y q]
  | succ d ih =>
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
    have down : Earlier P q C n := fun i z => e i (by omega)
    have a:=e n (by omega) (x.child 0 0) (y.child 0 0)
    have b:=e n (by omega) (x.child 0 1) (y.child 0 1)
    have step:=bill_succ x y inv (usual inv) (usual inv) n
    have cost:=bound_ordinary x y q
    unfold after at cost
    have z : 0 ≤ (d:ℝ)*(weight q+101) := by have:=weight_pos q;positivity
    rw [Nat.cast_succ,pow_succ,←div_div]
    rcases hit_succ x y inv h with g|g
    · have u:=ih _ _ g (by omega : d ≤ n) down
      linarith only [step,cost,u,b,z]
    have u:=ih _ _ g (by omega : d ≤ n) down
    linarith only [step,cost,u,a,z]

def allowance (q L : ℕ) : ℝ := 2^L*((L:ℝ)+1)*(weight q+101)

theorem allowance_bound (q L : ℕ) : L ≤ allowance q L := by
  have a : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  have b : (1:ℝ) ≤ weight q+101 := by linarith [weight_pos q]
  unfold allowance
  calc
    (L:ℝ) ≤ (L:ℝ)+1 := by linarith
    _ ≤ 2^L*((L:ℝ)+1) := le_mul_of_one_le_left (by positivity) a
    _ ≤ _ := le_mul_of_one_le_right (by positivity) b

theorem adequate (q : ℕ) (h : d ≤ L) :
    (d:ℝ)*(weight q+101) ≤ allowance q L/2^d := by
  rw [le_div_iff₀ (by positivity),allowance]
  have w:=weight_pos q
  calc
    (d:ℝ)*(weight q+101)*2^d = 2^d*(d:ℝ)*(weight q+101) := by ring
    _ ≤ _ := by
      have a : (d:ℝ) ≤ L := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) h) (by linarith) (by positivity)
          (by positivity)) (by positivity)

theorem control (inv : Inv P) (menu : ∀ x y, Choice P q L x y)
    (N : ℕ) (x y : Arm) : bill P x y N ≤ allowance q L+price x y q := by
  induction N using Nat.strong_induction_on generalizing x y with
  | ind N ih =>
    by_cases s : N ≤ L
    · have a : (N:ℝ) ≤ L := by exact_mod_cast s
      linarith only [bill_le P x y N,price_nonneg x y q,allowance_bound q L,a]
    rcases menu x y with ⟨a,b,u,v,h⟩|⟨d,l,t⟩
    · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
      have m:=ih n (by omega) (x.child a 0) (y.child b 0)
      have z:=ih n (by omega) (x.child a 1) (y.child b 1)
      unfold after at h
      linarith only [bill_succ x y inv u v n,m,z,h]
    have u:=saving inv x y t (by omega : d ≤ N)
      (show Earlier P q (allowance q L) N from ih)
    linarith only [u,adequate q l]

theorem sum (inv : Inv P) (p : 0 < q) (fast : Rule P q) (x y : Arm) :
    Summable (frac P x y) := by
  obtain ⟨L,g⟩:=choices inv p fast
  apply summable_of_sum_range_le (c:=allowance q L+price x y q)
  · intro n
    unfold frac
    positivity
  exact fun N => control inv g N x y

#print axioms saving
#print axioms allowance_bound
#print axioms adequate
#print axioms control
#print axioms sum
end
end CollatzConjecture.PowerHart
