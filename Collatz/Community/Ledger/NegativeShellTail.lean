import Mathlib
import Collatz.Community.Ledger.NegativeParityWord

/-!
# Binomial tail in the negative shell count (n-44e78e9066)

A residue `0 ≤ u < 2^t` is determined by the set of its odd steps among the first `t`
(`NegativeParityWord.modEq_of_parity`). Hence at most `∑_{j<h≤t} C(t,h)` residues mod `2^t`
take more than `j` odd steps in their next `t`.
-/

namespace CollatzConjecture.NegativeParityWord


open Finset

/-- The set of odd steps among the first `t` iterates. -/
def oddSet (t : ℕ) (u : ℤ) : Finset (Fin t) := univ.filter fun i => F^[i] u % 2 = 1

theorem card_oddSet (t : ℕ) (u : ℤ) : (oddSet t u).card = oddCount t u := by
  unfold oddSet oddCount
  rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if F^[i] u % 2 = 1 then 1 else 0)]

theorem parity_of_oddSet {t : ℕ} {x y : ℤ} (h : oddSet t x = oddSet t y) :
    ∀ i < t, F^[i] x % 2 = F^[i] y % 2 := by
  intro i hi
  have hm : (⟨i, hi⟩ : Fin t) ∈ oddSet t x ↔ (⟨i, hi⟩ : Fin t) ∈ oddSet t y := by rw [h]
  simp only [oddSet, mem_filter, mem_univ, true_and] at hm
  by_contra hne
  rcases Int.emod_two_eq (F^[i] x) with h1 | h1 <;>
    rcases Int.emod_two_eq (F^[i] y) with h2 | h2 <;> simp only [h1, h2] at hm hne <;>
    first
      | exact hne trivial
      | exact absurd (hm.2 trivial) (by norm_num)
      | exact absurd (hm.1 trivial) (by norm_num)

theorem oddSet_injOn (t : ℕ) :
    Set.InjOn (fun u : ℕ => oddSet t u) (range (2 ^ t) : Finset ℕ) := by
  intro x hx y hy h
  have hm := modEq_of_parity (parity_of_oddSet h)
  simp only [coe_range, Set.mem_Iio] at hx hy
  have : ((x : ℤ) % 2 ^ t) = (y : ℤ) % 2 ^ t := hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)] at this
  exact_mod_cast this

/-- Residues with more than `j` odd steps are at most the subsets of `Fin t` of size `> j`. -/
theorem card_many_odd_le (t j : ℕ) :
    ((range (2 ^ t)).filter fun u : ℕ => j < oddCount t u).card ≤
      (univ.filter fun s : Finset (Fin t) => j < s.card).card := by
  apply card_le_card_of_injOn (fun u : ℕ => oddSet t u)
  · intro u hu
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, card_oddSet]
    exact hu.2
  · refine (oddSet_injOn t).mono ?_
    intro u hu
    simp only [coe_filter, Set.mem_setOf_eq] at hu
    exact mem_coe.2 hu.1

/-- The number of subsets of `Fin t` of size `> j` is the binomial tail. -/
theorem card_subsets_gt (t j : ℕ) :
    (univ.filter fun s : Finset (Fin t) => j < s.card).card =
      ∑ h ∈ Ioc j t, t.choose h := by
  rw [card_eq_sum_card_fiberwise (f := fun s : Finset (Fin t) => s.card) (t := Ioc j t)]
  · refine sum_congr rfl fun h hh => ?_
    have hh' := mem_Ioc.1 hh
    rw [filter_filter]
    have : (univ.filter fun s : Finset (Fin t) => j < s.card ∧ s.card = h) =
        powersetCard h (univ : Finset (Fin t)) := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · intro h2; exact ⟨by omega, h2⟩
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs
    have := card_le_univ s
    rw [Fintype.card_fin] at this
    exact mem_Ioc.2 ⟨hs, this⟩

theorem card_many_odd_le_choose (t j : ℕ) :
    ((range (2 ^ t)).filter fun u : ℕ => j < oddCount t u).card ≤ ∑ h ∈ Ioc j t, t.choose h :=
  (card_many_odd_le t j).trans (card_subsets_gt t j).le

end CollatzConjecture.NegativeParityWord
