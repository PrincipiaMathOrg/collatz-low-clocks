import Collatz.Ledger.MixedAffineStep

/-!
# Expected occupation at one exponent gap

The expectation is the fair binary recursion, with both arms reading the same bit.
Only the valuation at the specified gap enters the bound.
-/
namespace CollatzConjecture.MixedAffine.Pair
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def here (s : Pair) (d : ℤ) : ℝ := if s.gap=d then 1 else 0
def visits (d : ℤ) : ℕ → Pair → ℝ
  | 0,_ => 0
  | n+1,s => s.here d + (visits d n (s.child 0)+visits d n (s.child 1))/2

def dist (s : Pair) (d : ℤ) : ℝ := |(s.gap:ℝ)-d|
def potential (s : Pair) (d : ℤ) (p : ℕ) : ℝ :=
  (p+2:ℝ)*s.dist d + if s.gap=d then (p+2:ℝ)-waitCost p s.delta else 0

variable {s : Pair} {d : ℤ} {p : ℕ}

theorem wait_nn (p : ℕ) (D : ℤ) : 0 ≤ waitCost p D := by
  have h (j : ℕ) : 0 ≤ tick j D := by unfold tick;split <;> norm_num
  exact add_nonneg (Finset.sum_nonneg fun _ _=>h _) (mul_nonneg (by norm_num) (h p))

theorem lo (s : Pair) (d : ℤ) (p : ℕ) :
    (p+2:ℝ)*s.dist d ≤ s.potential d p := by
  unfold potential
  split
  · exact le_add_of_nonneg_right (sub_nonneg.mpr (wait_le ..))
  · exact le_add_of_nonneg_right le_rfl

theorem hi (s : Pair) (d : ℤ) (p : ℕ) :
    s.potential d p ≤ (p+2:ℝ)*(1+s.dist d) := by
  unfold potential
  split
  · linarith only [wait_nn p s.delta]
  · linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem center (s : Pair) :
    ((s.child 0).gap:ℝ)+(s.child 1).gap=2*s.gap := by
  rcases s.gap_fair with ⟨l,r,_⟩|⟨(⟨l,r⟩|⟨l,r⟩),_⟩ <;>
    rw [l,r] <;> push_cast <;> ring

theorem convex (s : Pair) (d : ℤ) :
    2*s.dist d ≤ (s.child 0).dist d + (s.child 1).dist d := by
  unfold dist
  have h:=abs_add_le (((s.child 0).gap:ℝ)-d) (((s.child 1).gap:ℝ)-d)
  rw [show ((s.child 0).gap:ℝ)-d+((s.child 1).gap-d:ℝ) =
      2*((s.gap:ℝ)-d) by linarith only [s.center],abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact h

theorem jump_cost (s : Pair) (d : ℤ) (p : ℕ) (a : s.gap=d+1 ∨ s.gap=d-1) :
    s.potential d p = p+2 := by
  have h : s.gap ≠ d := by omega
  rw [potential,ite_eq_right h,add_zero,dist]
  rcases a with a|a <;> rw [a] <;> push_cast
  · rw [show (d:ℝ)+1-d=1 by ring,abs_one,mul_one]
  · rw [show (d:ℝ)-1-d= -1 by ring,abs_neg,abs_one,mul_one]

theorem local_cost (s : Pair) (d : ℤ) (p : ℕ) (a : s.gap=d) :
    s.potential d p = (p+2:ℝ)-waitCost p s.delta := by
  simp [potential,dist,a]

theorem increase (hp : 0<p) (h : Exact p (s.reduced d)) :
    2*(s.here d+s.potential d p) ≤
    (s.child 0).potential d p + (s.child 1).potential d p := by
  by_cases e : s.gap=d
  · rw [here,ite_eq_left e,local_cost _ _ _ e]
    rcases s.gap_fair with ⟨a,b,_⟩|⟨v,j⟩
    · rw [local_cost _ _ _ (a.trans e),local_cost _ _ _ (b.trans e)]
      linarith only [s.wait_pair (s.exact_here h e) a b]
    rw [wait_odd hp j,jump_cost _ _ _ (by omega),jump_cost _ _ _ (by omega)]
    linarith
  rw [here,ite_eq_right e,potential,ite_eq_right e,add_zero,zero_add]
  have z : 0 ≤ (p+2:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (s.convex d) z,
    lo (s.child 0) d p, lo (s.child 1) d p]

theorem square_step (s : Pair) (d : ℤ) :
    (s.child 0).dist d ^ 2 + (s.child 1).dist d ^ 2 ≤ 2*(s.dist d ^ 2+1) := by
  simp only [dist,sq_abs]
  rcases s.gap_fair with ⟨l,r,_⟩|⟨(⟨l,r⟩|⟨l,r⟩),_⟩ <;>
    rw [l,r] <;> push_cast <;> linarith

theorem root_avg {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (u : a+b≤2*c) : (Real.sqrt a + Real.sqrt b)/2 ≤ Real.sqrt c := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  linarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,u,
    sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem induction_bound (hp : 0<p) (h : Exact p (s.reduced d)) (n : ℕ) :
    visits d n s+s.potential d p ≤
      (p+2:ℝ)*(1+Real.sqrt (s.dist d^2+n)) := by
  induction n generalizing s with
  | zero =>
    have u : 0 ≤ s.dist d := abs_nonneg _
    rw [visits,zero_add,Nat.cast_zero,add_zero,Real.sqrt_sq u]
    exact s.hi d p
  | succ n ih =>
    have a := ih (s:=s.child 0) h
    have b := ih (s:=s.child 1) h
    have w : (Real.sqrt ((s.child 0).dist d^2+n)+Real.sqrt ((s.child 1).dist d^2+n))/2 ≤
        Real.sqrt (s.dist d^2+(n:ℝ)+1) :=
      root_avg (by positivity) (by positivity) (by positivity) (by linarith only [s.square_step d])
    rw [visits,Nat.cast_succ,←add_assoc (s.dist d^2)]
    linarith only [a,b,increase hp h,mul_le_mul_of_nonneg_left w
      (by positivity : 0≤(p+2:ℝ))]

theorem occupation (hp : 0<p) (h : Exact p (s.reduced d)) (n : ℕ) :
    visits d n s ≤ (p+2:ℝ)*(1+Real.sqrt n) := by
  have u : 0 ≤ s.dist d := abs_nonneg _
  have w : Real.sqrt (s.dist d^2+n) ≤ s.dist d+Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg u (Real.sqrt_nonneg (n:ℝ))]
  linarith only [s.lo d p,induction_bound hp h n,
    mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (p+2:ℝ))]

#print axioms increase
#print axioms occupation
end
end CollatzConjecture.MixedAffine.Pair
