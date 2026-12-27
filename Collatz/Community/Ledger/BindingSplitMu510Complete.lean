import Mathlib
import Collatz.Community.Ledger.BindingSplitMu510Stage1A

/-!
# Completeness of the SplitMu510 binding dictionary

Part `lean-6d7a8fbd20b9` (items (1)–(5) are landed in `BindingSplitMu510Stage1A/1B/1C/2/3`).
This file adds the missing converse of `triples_dictionary`: the 38-entry list `triples` is
**exactly** the binding set `{(s, A, c) : 8 ≤ s ≤ 25, A ≤ s, c = 25A − (549/100)s, |c| ≤ R}`,
`R = 1049/40`. Hence every statistic proved over `cs` is a statistic of the full binding set.
-/

namespace BindingSplitMu510Complete

open BindingSplitMu510Stage1A

/-- The binding value `c(s, A) = 25A − (549/100)s`. -/
def cval (s A : ℕ) : ℚ := 25 * (A : ℚ) - 549 / 100 * (s : ℚ)

set_option maxHeartbeats 8000000 in
/-- **Completeness.** Every binding pair of the grid is in the dictionary. -/
theorem mem_triples_of_binding (s A : ℕ) (hs8 : 8 ≤ s) (hs25 : s ≤ 25) (hA : A ≤ s)
    (hc : |cval s A| ≤ Rr) : (s, A, cval s A) ∈ triples := by
  unfold cval at hc ⊢
  rw [abs_le] at hc
  obtain ⟨hlo, hhi⟩ := hc
  interval_cases s <;> interval_cases A <;> (try norm_num [Rr] at hlo) <;> (try norm_num [Rr] at hhi) <;>
    norm_num [triples]

/-- **Soundness** (restating `triples_dictionary` in `cval` form). -/
theorem binding_of_mem_triples {t : ℕ × ℕ × ℚ} (ht : t ∈ triples) :
    8 ≤ t.1 ∧ t.1 ≤ 25 ∧ t.2.1 ≤ t.1 ∧ t.2.2 = cval t.1 t.2.1 ∧ |cval t.1 t.2.1| ≤ Rr := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := triples_dictionary t ht
  refine ⟨h1, h2, h3, h5, ?_⟩
  rw [cval, ← h5]; exact h6

/-- **Exact characterization.** `(s, A, c) ∈ triples` iff it is a binding triple. -/
theorem mem_triples_iff (s A : ℕ) (c : ℚ) :
    (s, A, c) ∈ triples ↔
      8 ≤ s ∧ s ≤ 25 ∧ A ≤ s ∧ c = cval s A ∧ |cval s A| ≤ Rr := by
  constructor
  · intro h; exact binding_of_mem_triples h
  · rintro ⟨h1, h2, h3, rfl, h5⟩
    exact mem_triples_of_binding s A h1 h2 h3 h5

/-- Every binding pair has `A ≤ 6` (the `A`-range used by the strata). -/
theorem binding_A_le_six (s A : ℕ) (hs8 : 8 ≤ s) (hs25 : s ≤ 25) (hA : A ≤ s)
    (hc : |cval s A| ≤ Rr) : A ≤ 6 :=
  (triples_dictionary _ (mem_triples_of_binding s A hs8 hs25 hA hc)).2.2.2.1

end BindingSplitMu510Complete
