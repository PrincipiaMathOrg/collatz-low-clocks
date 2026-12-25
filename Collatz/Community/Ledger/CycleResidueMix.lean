import Mathlib
import Collatz.Community.Ledger.CycleDescentStates
import Collatz.Community.Ledger.CycleExtremeResidues

/-!
# Both residues mod 4 occur in a nontrivial cycle

In a nonempty finite set `A` of odd naturals mapped injectively into itself
(`3x+1 = 2^(e x) f x`) with some state `> 1`, some state is `≡ 3 (mod 4)` (a state with
`e = 1`, which exists since fewer than `K` states have `e ≥ 2`) and some state is
`≡ 1 (mod 4)` (the maximum).
-/

namespace CollatzConjecture.CycleResidueMix

open Finset

theorem exists_three {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hbig : ∃ x ∈ A, 1 < x) :
    ∃ x ∈ A, x % 4 = 3 := by
  have hlt := CycleDescentStates.descents_lt_card hA injA he hodd hbig
  have : ∃ x ∈ A, ¬ 2 ≤ e x := by
    by_contra hc
    push Not at hc
    have hfe : A.filter (fun x => 2 ≤ e x) = A := filter_true_of_mem hc
    rw [hfe] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨x, hx, hx2⟩ := this
  refine ⟨x, hx, ?_⟩
  have hex := he x hx
  have h1 := hodd x hx
  have h2 := hodd (f x) (hA x hx)
  have hne : e x ≠ 0 := by
    intro h0; rw [h0] at hex; simp at hex; omega
  exact (CycleExtremeResidues.count_one_iff h1 h2 hex).1 (by omega)

theorem exists_one {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1) (hne : A.Nonempty) :
    ∃ x ∈ A, x % 4 = 1 := by
  obtain ⟨P, hP, hmax⟩ := A.exists_max_image id hne
  exact ⟨P, hP, CycleExtremeResidues.max_mod_four hA he hodd hP hmax⟩

end CollatzConjecture.CycleResidueMix
