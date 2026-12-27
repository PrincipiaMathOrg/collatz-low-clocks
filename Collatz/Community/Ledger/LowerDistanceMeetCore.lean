import Mathlib.Tactic

-- 31-step lower distance, seventh staged slice
-- (lean-dc3552f33c67; six prior LowerDistance slices landed).
-- Distinct exact arithmetic and meet-in-the-middle interfaces
-- with hypotheses explicit.
-- NOT established: 31-step lower distance for normalized
-- (15,-5791591), forward/reverse search, exact invariant,
-- interval-envelope checker validation.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceMeetCore

theorem coordinate_meet_residues :
    5791591 % 37 = 18 ∧ 5791591 % 41 = 13 ∧
    5791591 % 43 = 7 ∧ 5791591 % 47 = 16 ∧
    5791591 % 53 = 16 ∧ 5791591 % 59 = 33 ∧
    5791591 % 61 = 7 := by
  norm_num

/-- Meet-in-the-middle frontier product count (exact count
    only; no search is performed here). -/
theorem frontier_product :
    2 ^ 15 * 3 ^ 16 = 1410554953728 ∧
    31 * 31 = 961 ∧ 84 * 31 = 2604 := by
  norm_num

/-- Split-window interface: no hit in the first 15 steps and
    no hit in steps 15..30 gives no hit below 31, as a form
    with both inputs explicit. -/
theorem split_window_form {hit : ℕ → Prop}
    (hfirst : ∀ s, s < 15 → ¬ hit s)
    (hsecond : ∀ s, 15 ≤ s → s < 31 → ¬ hit s) :
    ∀ s, s < 31 → ¬ hit s := by
  intro s hs
  by_cases h : s < 15
  · exact hfirst s h
  · exact hsecond s (by omega) hs

/-- Forward/reverse agreement interface: both searches
    excluding hits below 31 jointly exclude, as a form. -/
theorem fwd_rev_form {hit : ℕ → Prop}
    (hfwd : ∀ s, s < 31 → ¬ hit s)
    (hrev : ∀ s, s < 31 → ¬ hit s) :
    (∀ s, s < 31 → ¬ hit s) ∧
    (∀ s, s < 31 → ¬ hit s) :=
  ⟨hfwd, hrev⟩

/-- Wallet/necessity conjunction form with both explicit. -/
theorem wallet_necessity_form {hit : ℕ → Prop}
    (h31 : hit 31)
    (hneg : ∀ s, s < 31 → ¬ hit s) :
    hit 31 ∧ ∀ s, hit s → 31 ≤ s := by
  refine ⟨h31, fun s hs => by
    by_contra hlt
    exact hneg s (by omega) hs⟩

end CollatzConjecture.LowerDistanceMeetCore
