import Mathlib

/-!
# Paid D17 shield transport: nesting core

Abstract nesting transport for the `D_m` receipt subcylinders
(`m ≥ 17`): if `D_{m+1} ⊆ D_m` for all `m ≥ 17` and `Paid` holds on
`D_17`, then `Paid` holds on every `D_m`, `m ≥ 17`. Plus the exact
arithmetic in the part statement: the depth-34 word has 17 `E`s and
17 `O`s, the clock exponents at `m = 17` are `24*17-5 = 403` and
`24*17+21 = 429` with difference `26`, and the `B` coefficients
satisfy `92876046336 < 2^37`, `252655199794 < 2^38`.

Explicitly NOT established: the base affine certificate at `m = 17`,
the helper grade/fee instantiation, `Paid` itself on `D_17`, or
either open step. Those remain inputs for the companion-five
ShieldFloor assembly.
-/

namespace CollatzConjecture.D17ShieldTransport

/-- Nesting transport: `D_{m+1} ⊆ D_m` for `m ≥ 17` implies
`D_m ⊆ D_17` for every `m ≥ 17`. -/
theorem subset_D17 {D : ℕ → Set ℕ}
    (hnest : ∀ m, 17 ≤ m → D (m + 1) ⊆ D m) :
    ∀ m, 17 ≤ m → D m ⊆ D 17 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact subset_rfl
  | succ m hm ih => exact (hnest m hm).trans ih

/-- Paid transport: `Paid` on `D_17` plus nesting gives `Paid` on
every `D_m`, `m ≥ 17`. -/
theorem paid_transport {D : ℕ → Set ℕ} {Paid : ℕ → Prop}
    (hnest : ∀ m, 17 ≤ m → D (m + 1) ⊆ D m)
    (hpaid : ∀ h ∈ D 17, Paid h) :
    ∀ m, 17 ≤ m → ∀ h ∈ D m, Paid h :=
  fun m hm h hh => hpaid h (subset_D17 hnest m hm hh)

/-- Monotone form: the same conclusion for any predicate, stated as
set inclusion of the paid locus. -/
theorem paid_locus_mono {D : ℕ → Set ℕ} {Paid : ℕ → Prop}
    (hnest : ∀ m, 17 ≤ m → D (m + 1) ⊆ D m) (m : ℕ) (hm : 17 ≤ m) :
    D m ∩ {h | Paid h} ⊆ D 17 ∩ {h | Paid h} :=
  Set.inter_subset_inter (subset_D17 hnest m hm) subset_rfl

/-- Depth-34 word arithmetic: 17 `E`s, 17 `O`s, length 34. -/
theorem word_counts :
    ("EOEOOOEEOEOEOEEOOEOEOEEOEOEOOOOEEE".toList.count 'E' = 17) ∧
    ("EOEOOOEEOEOEOEEOOEOEOEEOEOEOOOOEEE".toList.count 'O' = 17) ∧
    ("EOEOOOEEOEOEOEEOOEOEOEEOEOEOOOOEEE".length = 34) := by
  decide

/-- Clock exponents: at `m = 17`, `24m - 5 = 403`, `24m + 21 = 429`;
in general the two clocks differ by `26`, and both increase by `24`
per step in `m`. -/
theorem clock_exponents (m : ℕ) :
    (24 * 17 - 5 = 403) ∧ (24 * 17 + 21 = 429) ∧
    ((24 * m + 21) - (24 * m - 5) = 26 ∨ m = 0) ∧
    (24 * (m + 1) - 5 = (24 * m - 5) + 24 ∨ m = 0) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> omega

/-- `B` coefficient bounds from the part statement. -/
theorem B_coeff_bounds :
    92876046336 < 2 ^ 37 ∧ 252655199794 < 2 ^ 38 := by
  refine ⟨by norm_num, by norm_num⟩

/-- Fee comparison form: `2^128 * c < B` follows from a coefficientwise
bound hypothesis `c ≤ B / 2^129`-style input; here the exact
sufficient arithmetic: if `2 * (2^128 * c) ≤ B` and `0 < B` then
`2^128 * c < B`. -/
theorem fee_lt {c B : ℕ} (hB : 0 < B) (h : 2 * (2 ^ 128 * c) ≤ B) :
    2 ^ 128 * c < B := by omega

end CollatzConjecture.D17ShieldTransport
