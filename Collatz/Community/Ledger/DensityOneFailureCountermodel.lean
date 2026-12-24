import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Density-one success is compatible with failure on a sparse set

Abstract countermodel for part `lean-b1cc0256d187`.

Let `S` be the powers of two and let the success predicate be
`P n := n ∉ S`.  Then `P` holds on arbitrarily long intervals
(the ambient, density-one side), while `P` fails at every point
of the infinite sparse set `S`.  Hence an ambient density-one
success statement, by itself, implies nothing pointwise on a
density-zero exceptional set; a pointwise argument on that set
needs extra structure.

Abstract countermodel only: it instantiates no Collatz orbit,
family, or rank, and discharges neither `noDivergentOrbit` nor
`noNontrivialCycle`.
-/

namespace CollatzConjecture.DensityOneFailureCountermodel

/-- The sparse exceptional set: powers of two. -/
def exceptionalSet : Set ℕ := Set.range (fun k => 2 ^ k)

/-- Success predicate: outside the exceptional set. -/
def success (n : ℕ) : Prop := n ∉ exceptionalSet

theorem not_success_of_mem {x : ℕ} (hx : x ∈ exceptionalSet) :
    ¬ success x :=
  fun h => h hx

private theorem succ_lt_two_pow_succ (m : ℕ) : m + 1 < 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

theorem exceptionalSet_unbounded (m : ℕ) :
    ∃ x ∈ exceptionalSet, m ≤ x := by
  refine ⟨2 ^ (m + 1), ⟨m + 1, rfl⟩, ?_⟩
  have h := succ_lt_two_pow_succ m
  omega

/-- Success holds on arbitrarily long intervals. -/
theorem success_arbitrarily_long_intervals (m : ℕ) :
    ∃ a : ℕ, ∀ n : ℕ, a ≤ n → n ≤ a + m → success n := by
  refine ⟨2 ^ (m + 1) + 1, ?_⟩
  intro n hn1 hn2 hnS
  obtain ⟨k, hk⟩ := hnS
  simp only [] at hk
  by_cases hk1 : k ≤ m + 1
  · have h : 2 ^ k ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by norm_num) hk1
    omega
  · have hk2 : m + 2 ≤ k := by omega
    have h : 2 ^ (m + 2) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) hk2
    have hgap : m + 1 < 2 ^ (m + 1) := succ_lt_two_pow_succ m
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- Main countermodel: arbitrarily long ambient success intervals
coexist with failure at every point of an unbounded sparse set. -/
theorem density_one_success_not_pointwise (m : ℕ) :
    (∀ t : ℕ, ∃ x ∈ exceptionalSet, t ≤ x) ∧
    (∀ x ∈ exceptionalSet, ¬ success x) ∧
    ∃ a : ℕ, ∀ n : ℕ, a ≤ n → n ≤ a + m → success n :=
  ⟨exceptionalSet_unbounded,
    fun _ hx => not_success_of_mem hx,
    success_arbitrarily_long_intervals m⟩

end CollatzConjecture.DensityOneFailureCountermodel
