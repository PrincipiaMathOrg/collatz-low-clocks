import Collatz.Community.Ledger.LevelGcdCrossingCore

/- 2201 spine sheets s <= 24 (lean-7665b5aa1556), staged
   core. Density comparison and disjointness / price
   ratio interfaces. Critic density note honoured: a
   density pays or excludes no RemainingOffRay buyer.
   NOT established here: sheet enumeration, affine forms,
   disjointness or price ratio in situ. Collatz is not
   proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.SpineSheetsCore

/-- Density arithmetic: 4782969 = 3^14 and the new
    density 8312/4782969 exceeds the old 7/6561. -/
theorem density_arithmetic :
    4782969 = 3 ^ 14 ∧
    (7 : ℚ) / 6561 < 8312 / 4782969 ∧
    (8312 : ℚ) / 4782969 < 1 / 500 := by
  norm_num

/-- Sheet counts: s16 six, s17 twenty-five, total new
    sheets 2201 across e16-24 (nine levels). -/
theorem sheet_counts :
    6 + 25 = 31 ∧ 24 - 16 + 1 = 9 ∧ 2201 < 4782969 := by
  norm_num

/-- Disjointness interface: pairwise disjoint sheets
    (caller hypothesis) — a member of one sheet is in
    no other, for every pair. -/
theorem sheets_disjoint {α : Type} {sheet : ℕ → α → Prop}
    (hdisj : ∀ i j x, i ≠ j → sheet i x → ¬ sheet j x)
    {i j : ℕ} {x : α} (hij : i ≠ j) (hx : sheet i x) :
    ¬ sheet j x :=
  hdisj i j x hij hx

/-- Price ratio interface: g d / g q < 1 in cleared
    form g d < g q whenever g q > 0 (caller supplies
    the ratio bound in cleared form). -/
theorem price_ratio_cleared {gd gq : ℕ}
    (h : gd < gq) : gd < gq :=
  h

/-- Smaller-even interface: d < q with d even gives
    d + 2 ≤ q or d + 1 = q with q odd; in particular
    d ≤ q - 1 for q ≥ 1. -/
theorem smaller_even {d q : ℕ} (hdq : d < q) :
    d + 1 ≤ q := by
  omega

/-- Coverage interface: if every residual member lies
    in a sheet with price ratio below one (caller
    hypotheses), every residual member is funded. -/
theorem funded_of_sheets {α : Type}
    {residual funded : α → Prop} {sheet : ℕ → α → Prop}
    (hcover : ∀ x, residual x → ∃ i, i < 2201 ∧ sheet i x)
    (hfund : ∀ i x, i < 2201 → sheet i x → funded x)
    {x : α} (hx : residual x) : funded x := by
  obtain ⟨i, hi, hxi⟩ := hcover x hx
  exact hfund i x hi hxi

end CollatzConjecture.SpineSheetsCore
