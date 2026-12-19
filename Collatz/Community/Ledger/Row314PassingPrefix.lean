import Collatz.Community.Ledger.Row314FullPendingRow

namespace CollatzConjecture.Row314PassingPrefix

open Function Row314FiniteDyadicPrefix Row314FullPendingRow

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- A passing full row funds a physical arrival somewhere in each finite set of sufficient weight. -/
theorem exists_hit_of_charge {i H : ℕ} (s : Finset ℕ)
    (positive : ∀ x ∈ s, 0 < x)
    (charge : (1 : ℝ)/256 ≤ ∑ x ∈ s, weight i x)
    (pass : W i H < 1/256) : ∃ x ∈ s, Hit H x := by
  classical
  by_contra! none
  have bound := (summable_pending i H).sum_le_tsum s (fun k _ => pending_nonneg i H k)
  have eq : (∑ x ∈ s, pending i H x) = ∑ x ∈ s, weight i x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [pending, positive x hx, none x hx]
  rw [eq] at bound
  exact (not_le_of_gt pass) (charge.trans bound)

/-- Positive column lower bound using the divisor equal to the column. -/
def simpleEntry (i x : ℕ) : ℚ := (i : ℚ)^5 * (x : ℚ)^3 / ((i : ℚ) + x)^8

theorem simpleEntry_le_weight (i : ℕ) {x : ℕ} (pos : 0 < x) :
    (simpleEntry i x : ℝ) ≤ weight i x := by
  have hs : x ^ 3 ≤ ArithmeticFunction.sigma 3 x := by
    rw [ArithmeticFunction.sigma_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d ^ 3) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self x (by omega))
  unfold simpleEntry weight
  push_cast
  gcongr
  exact_mod_cast hs

def eight : Finset ℕ := {27,54,55,73,82,83,97,108}

/-- On row 19 the eight actual columns need at least 70 ticks, at every passing deadline. -/
theorem seventy_of_pass_nineteen {H : ℕ} (pass : W 19 H < 1/256) : 70 ≤ H := by
  have pos : ∀ x ∈ eight, 0 < x := by decide
  have q : (1 : ℚ)/256 ≤ ∑ x ∈ eight, simpleEntry 19 x := by norm_num [eight, simpleEntry]
  have charge : (1 : ℝ)/256 ≤ ∑ x ∈ eight, weight 19 x := by
    calc
      _ ≤ ∑ x ∈ eight, (simpleEntry 19 x : ℝ) := by
        have cast := (Rat.cast_le (K := ℝ)).2 q
        push_cast at cast
        exact cast
      _ ≤ _ := Finset.sum_le_sum (fun x hx => simpleEntry_le_weight 19 (pos x hx))
  obtain ⟨x,hx,k,hk,h1⟩ := exists_hit_of_charge eight pos charge pass
  have test : ∀ x ∈ eight, ∀ k ∈ Finset.range 70, shortcutStep^[k] x ≠ 1 := by decide
  by_contra! short
  exact (test x hx k (Finset.mem_range.mpr (by omega))) h1

/-- Every passing deadline at row 19 roots the complete physical prefix through 53. -/
theorem through_fiftythree {H n : ℕ} (pos : 0 < n) (bound : n ≤ 53)
    (pass : W 19 H < 1/256) : Hit H n := by
  have enough := seventy_of_pass_nineteen pass
  have all_hits : ∀ x ∈ Finset.Icc 1 53, ∃ k ∈ Finset.range 71, shortcutStep^[k] x = 1 := by decide
  obtain ⟨k,hk,h1⟩ := all_hits n (Finset.mem_Icc.mpr ⟨pos,bound⟩)
  exact ⟨k,by have := Finset.mem_range.mp hk; omega,h1⟩

end CollatzConjecture.Row314PassingPrefix
