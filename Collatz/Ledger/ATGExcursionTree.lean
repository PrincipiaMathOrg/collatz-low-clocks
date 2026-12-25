import Collatz.Ledger.ATGSeries

/-!
# Weighted excursions for signed comparisons

Nodes can contain the entire prefix, remaining quotient, cap and stopping
rule. Each child occurrence is indexed separately, even if several children
use exactly the same quotient. A second kernel counts the last crossings,
once per event. Unresolved terminal comparisons have their own charge.
-/

namespace CollatzConjecture.ATGExcursionTree
noncomputable section

open Finset

abbrev Cost (ι : Type) := ι → ℕ → ℝ

structure Kernel (ι : Type) where
  degree : ι → ℕ
  target : (i : ι) → Fin (degree i) → ι
  time : (i : ι) → Fin (degree i) → ℕ
  mass : (i : ι) → Fin (degree i) → ℝ
  nonneg : ∀ i b, 0 ≤ mass i b

variable {ι : Type} (K : Kernel ι)

def weight (β : ℝ) (v : ι → ℝ) : Cost ι := fun i s => β^s * v i

namespace Kernel

def act (x : Cost ι) : Cost ι := fun i s =>
  ∑ b, K.mass i b * x (K.target i b) (s + K.time i b)

def moment (β : ℝ) (v : ι → ℝ) (i : ι) : ℝ :=
  ∑ b, K.mass i b * β^(K.time i b) * v (K.target i b)

def level (x : Cost ι) : ℕ → Cost ι
  | 0 => x
  | n+1 => K.act (level x n)

def total (x : Cost ι) : ℕ → Cost ι
  | 0 => fun _ _ => 0
  | n+1 => fun i s => x i s + K.act (total x n) i s

theorem monotone {x y : Cost ι} (h : ∀ i s, x i s ≤ y i s) (i : ι) (s : ℕ) :
    K.act x i s ≤ K.act y i s := by
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h _ _) (K.nonneg i b)

theorem linear (x y : Cost ι) (i : ι) (s : ℕ) :
    K.act (fun j t => x j t + y j t) i s = K.act x i s + K.act y i s := by
  simp only [act, mul_add, sum_add_distrib]

theorem transport (β c : ℝ) (v : ι → ℝ) (i : ι) (s : ℕ) :
    K.act (fun j t => c * weight β v j t) i s = c * β^s * K.moment β v i := by
  simp only [act, weight, moment, pow_add, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {β ρ : ℝ} {v : ι → ℝ}

theorem act_bound (hb : 0 ≤ β) (h : ∀ i, K.moment β v i ≤ ρ * v i)
    {c : ℝ} (hc : 0 ≤ c) {x : Cost ι} (hx : ∀ i s, x i s ≤ c * weight β v i s)
    (i : ι) (s : ℕ) :
    K.act x i s ≤ c * ρ * weight β v i s := by
  calc
    _ ≤ _ := K.monotone hx i s
    _ = c * β^s * K.moment β v i := K.transport _ _ _ _ _
    _ ≤ c * β^s * (ρ * v i) := mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = _ := by unfold weight; ring

theorem level_bound (hb : 0 ≤ β) (hr : 0 ≤ ρ)
    (h : ∀ i, K.moment β v i ≤ ρ * v i)
    (n : ℕ) (i : ι) (s : ℕ) :
    K.level (weight β v) n i s ≤ ρ^n * weight β v i s := by
  induction n generalizing i s with
  | zero => simp [level]
  | succ n ih =>
    rw [level, pow_succ]
    exact K.act_bound hb h (by positivity) ih i s

/-- Any nonnegative local price multiplier may be accumulated. The mass
of all generations has the geometric majorant from the local condition. -/
theorem total_bound (hb : 0 ≤ β) (hr : ρ < 1) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, K.moment β v i ≤ ρ * v i)
    {c : ℝ} (hc : 0 ≤ c) {x : Cost ι} (hx : ∀ i s, x i s ≤ c * weight β v i s)
    (n : ℕ) (i : ι) (s : ℕ) :
    K.total x n i s ≤ c / (1 - ρ) * weight β v i s := by
  have hd : 0 < 1 - ρ := sub_pos.mpr hr
  have hp : 0 ≤ c / (1 - ρ) := by positivity
  induction n generalizing i s with
  | zero =>
    rw [total]
    exact mul_nonneg hp (mul_nonneg (pow_nonneg hb _) (hv _))
  | succ n ih =>
    rw [total]
    refine (add_le_add (hx i s) (K.act_bound hb h hp ih i s)).trans_eq ?_
    have he : c / (1 - ρ) * (1 - ρ) = c := div_mul_cancel₀ _ hd.ne'
    linear_combination -weight β v i s * he

theorem tree_bound (hb : 1 < β) (hr : ρ < 1) (hv : ∀ i, 0 < v i)
    (h : ∀ i, K.moment β v i ≤ ρ * v i) (n : ℕ) (i : ι) :
    K.total (weight β v) n i 0 ≤ v i / (1 - ρ) := by
  have H := K.total_bound (le_trans zero_le_one hb.le) hr (fun j => (hv j).le) h
    (c := 1) zero_le_one (x := weight β v) (by simp) n i 0
  simpa [weight, div_eq_mul_inv, mul_comm] using H

/-- Unroll a nonnegative comparison, retaining the last open generation. -/
theorem unfold_charge (x paid : Cost ι)
    (step : ∀ i s, x i s ≤ paid i s + K.act x i s)
    (n : ℕ) (i : ι) (s : ℕ) :
    x i s ≤ K.total paid n i s + K.level x n i s := by
  induction n generalizing i s with
  | zero => simp [total, level]
  | succ n ih =>
    refine (step i s).trans ?_
    rw [total, level, add_assoc, ← K.linear]
    exact add_le_add le_rfl (K.monotone ih i s)

theorem total_add (x y : Cost ι) (n : ℕ) (i : ι) (s : ℕ) :
    K.total (fun j t => x j t + y j t) n i s = K.total x n i s + K.total y n i s := by
  induction n generalizing i s with
  | zero => simp [total]
  | succ n ih =>
    have he : K.total (fun j t => x j t + y j t) n =
        fun j t => K.total x n j t + K.total y n j t := funext fun j => funext (ih j)
    simp only [total, he]
    rw [K.linear (K.total x n) (K.total y n)]
    ring

theorem last_bound (F : Kernel ι) (hb : 1 < β) (hr : ρ < 1) (hv : ∀ i, 0 < v i)
    (h : ∀ i, K.moment β v i ≤ ρ * v i)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ i, F.moment β (fun _ => 1) i ≤ B * v i)
    {c : ℝ} (hc : 0 ≤ c) {fee : Cost ι} (hf : ∀ i s, fee i s ≤ c * β^s)
    (n : ℕ) (i : ι) :
    K.total (F.act fee) n i 0 ≤ c * B / (1 - ρ) * v i := by
  have hp : 0 ≤ β := le_trans zero_le_one hb.le
  have hs : ∀ j t, F.act fee j t ≤ c * B * weight β v j t := by
    intro j t
    have low : ∀ k s, fee k s ≤ c * weight β (fun _ => 1) k s := by
      simpa [weight] using hf
    calc
      _ ≤ _ := F.monotone low j t
      _ = _ := F.transport _ _ _ _ _
      _ ≤ c * β^t * (B * v j) := mul_le_mul_of_nonneg_left (hF j) (by positivity)
      _ = _ := by unfold weight; ring
  simpa [weight] using K.total_bound hp hr (fun j => (hv j).le) h
    (mul_nonneg hc hB) hs n i 0

/-- An over-budget crossing is charged once, including if it would
have had no children. Its local estimate is independent of the offspring. -/
def overflow (F : Kernel ι) (H : ℕ) : Cost ι :=
  F.act (fun _ s => if H < s then 1 else 0)

theorem over_bound (F : Kernel ι) (hb : 1 < β) (hr : ρ < 1) (hv : ∀ i, 0 < v i)
    (h : ∀ i, K.moment β v i ≤ ρ * v i)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ i, F.moment β (fun _ => 1) i ≤ B * v i)
    (H n : ℕ) (i : ι) :
    K.total (F.overflow H) n i 0 ≤ β⁻¹ ^ H * B / (1 - ρ) * v i := by
  have hp : 0 < β := lt_trans zero_lt_one hb
  apply K.last_bound F hb hr hv h hB hF (by positivity)
  intro j t
  split
  · rename_i ht
    rw [inv_pow, inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hb.le ht.le)
  · positivity

theorem exhausted (x : Cost ι) (H : ℕ)
    (halt : ∀ i s, H < s → x i s = 0)
    (ticks : ∀ i b, 0 < K.time i b) (n : ℕ) (i : ι) (s : ℕ) (hs : H < s+n) :
    K.level x n i s = 0 := by
  induction n generalizing i s with
  | zero => exact halt i s (by simpa using hs)
  | succ n ih =>
    rw [level, act]
    apply sum_eq_zero
    intro b _
    rw [ih _ _ (by have := ticks i b; omega), mul_zero]

/-- A signed resolution gives the one-step inequality after taking
absolute values. The whole tree still pays the actual terminal charge. -/
theorem charge (F : Kernel ι) (hb : 1 < β) (hr : ρ < 1) (hv : ∀ i, 0 < v i)
    (h : ∀ i, K.moment β v i ≤ ρ * v i)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ i, F.moment β (fun _ => 1) i ≤ B * v i)
    (x paid : Cost ι) (H : ℕ)
    (halt : ∀ i s, H < s → x i s = 0)
    (ticks : ∀ i b, 0 < K.time i b)
    (step : ∀ i s, x i s ≤ (paid i s + F.overflow H i s) + K.act x i s)
    (i : ι) :
    x i 0 ≤ K.total paid (H+1) i 0 + β⁻¹ ^ H * B / (1 - ρ) * v i := by
  have hu := K.unfold_charge x (fun j t => paid j t + F.overflow H j t) step (H+1) i 0
  rw [K.exhausted x H halt ticks _ _ _ (by omega), add_zero,
    K.total_add paid (F.overflow H)] at hu
  exact hu.trans (add_le_add le_rfl (K.over_bound F hb hr hv h hB hF H (H+1) i))

end Kernel

end
end CollatzConjecture.ATGExcursionTree

#print axioms CollatzConjecture.ATGExcursionTree.Kernel.monotone
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.linear
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.transport
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.act_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.level_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.total_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.tree_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.unfold_charge
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.total_add
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.last_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.over_bound
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.exhausted
#print axioms CollatzConjecture.ATGExcursionTree.Kernel.charge
