import Collatz.Ledger.CycleRealization
import Collatz.Ledger.BasinDensityBridge

/-!
# Periodic states that reach one, and finite convergence bridges

These are pointwise consequences of the checked ordinary Collatz dynamics.
No global cycle-exclusion or divergence statement is assumed.
-/

namespace CollatzConjecture.PeriodicStateConvergence

/-- A periodic point that reaches one lies on the trivial ordinary cycle. -/
theorem periodic_mem_trivial_of_reachesOne {n p : ℕ} (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (hreach : ReachesOne n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨m, hm⟩ := hreach
  have hpt : Function.IsPeriodicPt collatzStep p n := hper
  have hpm : collatzStep^[p * m] n = n := (hpt.mul_const m).eq
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have he : collatzStep^[p * m] n = collatzStep^[p * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at he
  rw [he]
  exact iterate_one_mem _

/-- The only odd periodic ordinary state reaching one is one. -/
theorem odd_periodic_eq_one_of_reachesOne {n p : ℕ} (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (hreach : ReachesOne n) (hodd : ¬Even n) :
    n = 1 := by
  rcases periodic_mem_trivial_of_reachesOne hp hper hreach with h | h | h
  · exact h
  · exact (hodd (h ▸ (by decide : Even (2 : ℕ)))).elim
  · exact (hodd (h ▸ (by decide : Even (4 : ℕ)))).elim

/-- The actual integral cycle value is one if its ordinary orbit reaches one. -/
theorem cycleValue_eq_one_of_reachesOne {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hreach : ReachesOne (cycleValue w)) :
    cycleValue w = 1 := by
  have hw : w ≠ [] := by
    intro he
    simp [he, cycleDenominator] at hd
  have hp : 0 < w.length + w.sum := by
    have hl : 0 < w.length := List.length_pos_iff.mpr hw
    omega
  exact odd_periodic_eq_one_of_reachesOne hp
    (iterate_of_affineWord (affineWord_of_integral_root hd hi) ha) hreach
    (cycleValue_not_even hd hi ha)

/-- Pointwise cycle-word bridge, with no finite range fixed in advance. -/
theorem cycleRoot_eq_one_of_reachesOne_cycleValue {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hreach : ReachesOne (cycleValue w)) :
    cycleRoot w = 1 := by
  rw [cycleRoot_eq_cycleValue hd hi, cycleValue_eq_one_of_reachesOne ha hd hi hreach]
  norm_num

/-- Any proved finite convergence range excludes cycle roots in that range. -/
theorem cycleRoot_eq_one_of_finite_convergence {B : ℕ}
    (hB : ∀ n : ℕ, 0 < n → n ≤ B → ReachesOne n)
    {w : List ℕ} (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hbound : cycleValue w ≤ B) :
    cycleRoot w = 1 :=
  cycleRoot_eq_one_of_reachesOne_cycleValue ha hd hi
    (hB _ (cycleValue_pos hd hi) hbound)

/-- A nontrivial integral root must lie above every certified convergence range. -/
theorem nontrivial_cycleValue_gt_of_finite_convergence {B : ℕ}
    (hB : ∀ n : ℕ, 0 < n → n ≤ B → ReachesOne n)
    {w : List ℕ} (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    B < cycleValue w := by
  by_contra! hbound
  exact hne (cycleRoot_eq_one_of_finite_convergence hB ha hd hi hbound)

#print axioms periodic_mem_trivial_of_reachesOne
#print axioms odd_periodic_eq_one_of_reachesOne
#print axioms cycleValue_eq_one_of_reachesOne
#print axioms cycleRoot_eq_one_of_reachesOne_cycleValue
#print axioms cycleRoot_eq_one_of_finite_convergence
#print axioms nontrivial_cycleValue_gt_of_finite_convergence

end CollatzConjecture.PeriodicStateConvergence
