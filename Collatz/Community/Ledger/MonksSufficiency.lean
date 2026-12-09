import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Routes.ArithmeticProgressionSufficiency
import Collatz.Reduction

/-! Full arithmetic-progression sufficiency for the ordinary Collatz map.
Every positive orbit merges with a member of every nonconstant arithmetic
progression. All arithmetic and admissibility inputs are proved in the
preceding Monks modules.

Source: Kenneth M. Monks, "The Sufficiency of Arithmetic Progressions for the
3x + 1 Conjecture", https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf.
The proof here uses integer branch words and a finite permutation commutator.
-/

namespace CollatzConjecture.Monks

open Function

theorem progression_merger (A B n : ℕ) (hB : 0 < B) (hn : 0 < n) :
    ∃ k i j : ℕ, 0 < A + B * k ∧
      collatzStep^[i] n = collatzStep^[j] (A + B * k) :=
  progression_merger_above A B n 0 hB hn

theorem collatz_of_progression (A B : ℕ) (hB : 0 < B)
    (h : ∀ k : ℕ, 0 < A + B * k → ∃ j : ℕ, collatzStep^[j] (A + B * k) = 1) :
    ∀ n : ℕ, 0 < n → ∃ i : ℕ, collatzStep^[i] n = 1 := by
  intro n hn
  obtain ⟨k, i, j, hk, hmeet⟩ := progression_merger A B n hB hn
  exact reaches_one_of_meeting hmeet (h k hk)

theorem collatz_iff_progression (A B : ℕ) (hB : 0 < B) :
    (∀ n : ℕ, 0 < n → ∃ i : ℕ, collatzStep^[i] n = 1) ↔
    (∀ k : ℕ, 0 < A + B * k → ∃ j : ℕ, collatzStep^[j] (A + B * k) = 1) :=
  ⟨fun h _ hk => h _ hk, collatz_of_progression A B hB⟩

/-- Convergence on any tail of any progression suffices. -/
theorem collatz_of_progression_tail (A B L : ℕ) (hB : 0 < B)
    (h : ∀ k : ℕ, L < A + B * k → ∃ j : ℕ, collatzStep^[j] (A + B * k) = 1) :
    ∀ n : ℕ, 0 < n → ∃ i : ℕ, collatzStep^[i] n = 1 := by
  intro n hn
  obtain ⟨k, i, j, hk, hmeet⟩ := progression_merger_above A B n L hB hn
  exact reaches_one_of_meeting hmeet (h k hk)

theorem collatz_iff_progression_tail (A B L : ℕ) (hB : 0 < B) :
    (∀ n : ℕ, 0 < n → ∃ i : ℕ, collatzStep^[i] n = 1) ↔
    (∀ k : ℕ, L < A + B * k → ∃ j : ℕ, collatzStep^[j] (A + B * k) = 1) :=
  ⟨fun h _ hk => h _ (by omega), collatz_of_progression_tail A B L hB⟩

theorem bounded_of_meeting {n a i j : ℕ}
    (hmeet : collatzStep^[i] n = collatzStep^[j] a)
    (ha : ∃ M : ℕ, ∀ k : ℕ, collatzStep^[k] a ≤ M) :
    ∃ M : ℕ, ∀ k : ℕ, collatzStep^[k] n ≤ M := by
  obtain ⟨M, hM⟩ := ha
  refine ⟨M + ∑ t ∈ Finset.range i, collatzStep^[t] n, fun k => ?_⟩
  by_cases hki : k < i
  · have hs := Finset.single_le_sum (f := fun t => collatzStep^[t] n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hki)
    omega
  · have hge : i ≤ k := by omega
    have he : collatzStep^[k] n = collatzStep^[k - i + j] a := by
      rw [iterate_add_apply, ← hmeet, ← iterate_add_apply, Nat.sub_add_cancel hge]
    rw [he]
    exact (hM _).trans (Nat.le_add_right M _)

/-- The original no-divergent-orbit goal also reduces to any progression tail. -/
theorem noDivergentOrbit_iff_progression_tail (A B L : ℕ) (hB : 0 < B) :
    NoDivergentOrbit ↔
    (∀ k : ℕ, L < A + B * k → ∃ M : ℕ, ∀ j : ℕ,
      collatzStep^[j] (A + B * k) ≤ M) := by
  constructor
  · intro h k hk
    exact h _ (by omega)
  · intro h n hn
    obtain ⟨k, i, j, hk, hmeet⟩ := progression_merger_above A B n L hB hn
    exact bounded_of_meeting hmeet (h k hk)

/-- Any counterexample propagates to arbitrarily large starts in every AP. -/
theorem progression_counterexample_above (A B L : ℕ) (hB : 0 < B)
    (hbad : ∃ n : ℕ, 0 < n ∧ ∀ i : ℕ, collatzStep^[i] n ≠ 1) :
    ∃ k : ℕ, L < A + B * k ∧ ∀ j : ℕ, collatzStep^[j] (A + B * k) ≠ 1 := by
  obtain ⟨n, hn, hbad⟩ := hbad
  obtain ⟨k, i, j, hk, hmeet⟩ := progression_merger_above A B n L hB hn
  refine ⟨k, hk, ?_⟩
  intro q hq
  obtain ⟨p, hp⟩ := reaches_one_of_meeting hmeet ⟨q, hq⟩
  exact hbad p hp

end CollatzConjecture.Monks
