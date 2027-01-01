import Collatz.Community.Ledger.WalletDyadicFlow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Stopping estimates for affine nonmerger

The killed estimate is for the normalized grade-weighted law. The crossing
estimate is for the full reflected chain, including all returns to zero
before absorption. Both use the physical shortcut clock.
-/
namespace CollatzConjecture.WalletStops
open WalletDyadicFlow
/-- Fair weight of first-hit cylinders by the given depth. -/
noncomputable def prob (a : ℕ) : ℕ → State → ℝ
  | 0, s => if a ≤ s.grade then 1 else 0
  | n+1, s => if a ≤ s.grade then 1 else
      (prob a n (child s false) + prob a n (child s true)) / 2
/-- Grade-weighted first-hit cylinder sum in the root scale, before division by k₀. -/
noncomputable def mass (a : ℕ) : ℕ → State → ℝ
  | 0, s => if a ≤ s.grade then s.grade else 0
  | n+1, s => if a ≤ s.grade then s.grade else
      (mass a n (child s false) + mass a n (child s true)) / 2
end CollatzConjecture.WalletStops
namespace CollatzConjecture.WalletStops
open WalletDyadicFlow

/-- Unit upward steps imply no overshoot on first reaching the target. -/
theorem mass_eq (a n : ℕ) (s : State) (below : s.grade ≤ a) :
    mass a n s = (a:ℝ) * prob a n s := by
  induction n generalizing s with
  | zero =>
    rw [mass, prob]
    split
    next hit => simp [Nat.le_antisymm below hit]
    next => simp
  | succ n ih =>
    rw [mass, prob]
    split
    next hit => simp [Nat.le_antisymm below hit]
    next live =>
      rw [ih _ ((grows s false).trans (by omega)), ih _ ((grows s true).trans (by omega))]
      ring

/-- Transfer a bound at the intermediate level to every smaller grade.
This is finite stopping at the first visit to b. -/
theorem transfer (a b : ℕ) (lt : b < a) (C : ℝ) (hc : 0 ≤ C) (N : ℕ)
    (hb : ∀ n ≤ N, ∀ s : State, s.grade = b → mass a n s ≤ C * s.grade)
    (n : ℕ) (hn : n ≤ N) (s : State) (low : s.grade ≤ b) :
    mass a n s ≤ C * s.grade := by
  induction n generalizing s with
  | zero =>
    rw [mass, ite_eq_right (by omega : ¬ a ≤ s.grade)]
    positivity
  | succ n ih =>
    rcases low.eq_or_lt with level | lower
    · exact hb _ hn _ level
    rw [mass, ite_eq_right (by omega : ¬ a ≤ s.grade)]
    have avg : ((child s false).grade : ℝ) + (child s true).grade = 2 * (s.grade : ℝ) :=
      by exact_mod_cast harmonic s
    have h1 := ih (by omega) _ ((grows s false).trans lower)
    have h2 := ih (by omega) _ ((grows s true).trans lower)
    linarith [congrArg (fun z : ℝ => C * z) avg]

#print axioms transfer
end CollatzConjecture.WalletStops

namespace CollatzConjecture.WalletStops
open WalletDyadicFlow

/-- The two possible increments in the exponent are opposite and bounded by |x|. -/
private theorem increments (s : State) (x : ℝ) :
    ∃ z : ℝ, z^2 ≤ x^2 ∧
      x * (child s false).grade = x * s.grade + z ∧
      x * (child s true).grade = x * s.grade - z := by
  rcases s with ⟨_|k,c⟩
  · exact ⟨0, by simpa using sq_nonneg x, by simp [child], by simp [child]⟩
  · by_cases even : c % 2 = 0
    · exact ⟨0, by simpa using sq_nonneg x, by simp [child,even], by simp [child,even]⟩
    · refine ⟨x, le_rfl, ?_, ?_⟩ <;> simp [child,even] <;> ring

private theorem average (s : State) (x b : ℝ) :
    (Real.exp (x * (child s false).grade + b) + Real.exp (x * (child s true).grade + b)) / 2
      ≤ Real.exp (x * s.grade + b + x^2/2) := by
  obtain ⟨z,small,up,dn⟩ := increments s x
  calc
    _ = Real.exp (x * s.grade + b) * Real.cosh z := by
      rw [up,dn,show x*s.grade+z+b = x*s.grade+b+z by ring,
        show x*s.grade-z+b = x*s.grade+b+(-z) by ring,
        Real.exp_add _ z,Real.exp_add _ (-z),Real.cosh_eq]
      ring
    _ ≤ Real.exp (x * s.grade + b) * Real.exp (x^2/2) :=
      mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq z).trans
        (Real.exp_le_exp.mpr (by linarith))) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

/-- Chernoff bound on hitting grade a by depth n, with stopped paths paid at first hit. -/
theorem azuma (a n : ℕ) (s : State) (x : ℝ) (hx : 0 ≤ x) :
    prob a n s ≤ Real.exp (x * ((s.grade : ℝ) - a) + (n:ℝ) * (x^2/2)) := by
  have hit (m : ℕ) (u : State) (h : a ≤ u.grade) :
      1 ≤ Real.exp (x * ((u.grade : ℝ) - a) + (m:ℝ) * (x^2/2)) :=
    Real.one_le_exp (add_nonneg (mul_nonneg hx (sub_nonneg.mpr (Nat.cast_le.mpr h)))
      (by positivity))
  induction n generalizing s with
  | zero =>
    rw [prob]
    split
    · exact hit _ _ ‹_›
    · exact Real.exp_nonneg _
  | succ n ih =>
    rw [prob]
    split
    · exact hit _ _ ‹_›
    apply le_trans (div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num))
    push_cast
    convert average s x ((n:ℝ)*(x^2/2) - x*a) using 1 <;> congr 1 <;> ring_nf

#print axioms azuma
end CollatzConjecture.WalletStops

namespace CollatzConjecture.WalletStops
open WalletDyadicFlow

/-- The grade-biased probability of reaching a by n. Both the cut and
the degree of the potential are exact on the finite binary tree. -/
theorem killed (a n : ℕ) (s : State) (hn : 0 < n) (hk : 0 < s.grade)
    (ha : Even a) (high : 2*s.grade < a) :
    mass a n s / s.grade ≤ 2 * Real.exp (-((a:ℝ)^2) / (8*n)) := by
  obtain ⟨b,rfl⟩ := ha
  rw [div_le_iff₀ (by exact_mod_cast hk : (0:ℝ) < s.grade)]
  apply transfer (b+b) b (by omega) _ (by positivity) n _ n le_rfl s (by omega)
  intro m hm y hy
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have e := azuma (b+b) m y ((b:ℝ)/n) (by positivity)
  rw [mass_eq _ _ _ (by omega),hy]
  have rate : prob (b+b) m y ≤ Real.exp (-(((b+b : ℕ):ℝ)^2) / (8*n)) := by
    apply e.trans
    rw [Real.exp_le_exp,hy]
    push_cast
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
    have bound := mul_le_mul_of_nonneg_right hmn
      (show 0 ≤ ((b:ℝ)/n)^2/2 by positivity)
    linarith only [bound, show (b:ℝ)/n*(b-(b+b):ℝ) + (n:ℝ)*(((b:ℝ)/n)^2/2)
      = -(((b:ℝ)+b)^2)/(8*n) by field_simp; ring]
  apply (mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)).trans
  push_cast
  exact le_of_eq (by ring)

#print axioms killed
end CollatzConjecture.WalletStops

namespace CollatzConjecture.WalletStops
open WalletDyadicFlow

/-- The full process. At grade zero the odd-offset, odd-left case reverses the arms. -/
def step (s : State) (b : Bool) : State :=
  if s.grade = 0 then
    if s.offset % 2 = 0 then
      ⟨0, if b then 3*s.offset/2 else s.offset/2⟩
    else
      ⟨1, if b then (1-3*s.offset)/2 else (3*s.offset+1)/2⟩
  else child s b

theorem step_pos (s : State) (b : Bool) (h : 0 < s.grade) :
    step s b = child s b := by
  simp only [step,ite_eq_right h.ne']

/-- Expected visits to the nonzero-offset part of grade zero, at times 0 through n−1. -/
noncomputable def visits : ℕ → State → ℝ
  | 0, _ => 0
  | n+1, s => (if s.grade = 0 ∧ s.offset ≠ 0 then 1 else 0) +
      (visits n (step s false) + visits n (step s true)) / 2

/-- Fairly weighted g at the first strict crossing at a time from t through t+n.
A path without a crossing by the deadline contributes zero. -/
noncomputable def cost (α : ℝ) (g : ℕ → ℝ) (t : ℕ) : ℕ → State → ℝ
  | 0, s => if α * g t < s.grade then g t else 0
  | n+1, s => if α * g t < s.grade then g t else
      (cost α g (t+1) n (step s false) + cost α g (t+1) n (step s true)) / 2
termination_by n _ => n

theorem visits_nonneg (n : ℕ) (s : State) : 0 ≤ visits n s := by
  induction n generalizing s with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [visits]
    apply add_nonneg
    · split <;> norm_num
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

private theorem step_bound (s : State) :
    ((step s false).grade : ℝ) + (step s true).grade ≤
      2 * ((s.grade : ℝ) + (if s.grade = 0 ∧ s.offset ≠ 0 then 1 else 0)) := by
  by_cases h : s.grade = 0
  · by_cases hz : s.offset = 0
    · simp [step,h,hz]
    by_cases he : s.offset % 2 = 0 <;> norm_num [step,h,hz,he]
  simp only [step, h, ite_false, false_and, add_zero]
  exact_mod_cast (harmonic s).le

theorem crossing (α : ℝ) (g : ℕ → ℝ) (t n : ℕ) (s : State) (_ha : 0 < α) :
    α * cost α g t n s ≤ s.grade + visits n s := by
  induction n generalizing t s with
  | zero =>
    rw [cost,visits,add_zero]
    split
    · exact le_of_lt (by assumption)
    rw [mul_zero]
    exact Nat.cast_nonneg _
  | succ n ih =>
    rw [cost]
    split
    · rename_i h
      exact h.le.trans (le_add_of_nonneg_right (visits_nonneg _ _))
    rw [visits]
    linarith only [ih (t+1) (step s false),ih (t+1) (step s true),step_bound s]

#print axioms crossing
end CollatzConjecture.WalletStops
