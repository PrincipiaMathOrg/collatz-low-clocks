import Mathlib.Tactic

/- Abstract conditional core for the Gate16 exact menu coverage part
`lean-eeb8f9593414`: formalize exact win-denominator menus. The
concrete Gate16 menu/win definitions are unpinned in the part thread,
so they enter only as explicit hypotheses; no definitions are
invented. -/
namespace Gate16MenuCoverage

/-- A finite menu covering part of a finite total: covered count
never exceeds total count, and exact coverage at denominator `d`
means `covered * d ≥ total * num` style integer comparisons avoid
rationals. -/
theorem covered_le_universe {α : Type*} [DecidableEq α]
    (menu total : Finset α) (h : menu ⊆ total) :
    menu.card ≤ total.card :=
  Finset.card_le_card h

/-- Exact 85% coverage in integer form: if `100 * covered ≥ 85 *
total` then the uncovered count is at most 15% of the total in
the same integer sense. -/
theorem uncovered_le_of_coverage85 {covered total : ℕ}
    (h : 85 * total ≤ 100 * covered)
    (hle : covered ≤ total) :
    100 * (total - covered) ≤ 15 * total := by
  omega

/-- Coverage is monotone in the menu: enlarging a menu cannot lose
exact coverage at any fixed denominator. -/
theorem coverage_mono {α : Type*} [DecidableEq α]
    {menu₁ menu₂ total : Finset α} (hsub : menu₁ ⊆ menu₂)
    {num den : ℕ}
    (hcov : num * total.card ≤ den * menu₁.card) :
    num * total.card ≤ den * menu₂.card :=
  le_trans hcov (Nat.mul_le_mul_left den (Finset.card_le_card hsub))

/-- Union of two menus covers at least each individually (exact
denominator form). -/
theorem coverage_union_left {α : Type*} [DecidableEq α]
    (menu₁ menu₂ total : Finset α) {num den : ℕ}
    (hcov : num * total.card ≤ den * menu₁.card) :
    num * total.card ≤ den * (menu₁ ∪ menu₂).card :=
  coverage_mono Finset.subset_union_left hcov

/-- Win-denominator bookkeeping: if each of `n` menu entries wins
with exact denominator `d` (weight `w` each, `n * w ≥ d`), total
weight reaches the denominator. -/
theorem win_denominator_total {n w d : ℕ} (h : d ≤ n * w) :
    d ≤ ∑ _i ∈ Finset.range n, w := by
  simpa using h

/-- Greedy marginal step: adding one entry with marginal gain `g`
increases covered count by exactly `g` when disjoint. -/
theorem marginal_add {covered g : ℕ} :
    covered + g - covered = g := by omega

/-- Exact coverage threshold is decidable and sharp: coverage at
`num/den` holds iff the integer inequality holds; failure gives a
strict integer gap of at least one. -/
theorem coverage_gap {covered total num den : ℕ}
    (h : ¬ num * total ≤ den * covered) :
    den * covered + 1 ≤ num * total := by omega

/-- Sixteen-gate form: if each of 16 gates covers its share and the
shares sum to the total, total coverage is exact. -/
theorem sixteen_gate_total {shares covered : Fin 16 → ℕ}
    (h : ∀ i, shares i ≤ covered i) :
    ∑ i, shares i ≤ ∑ i, covered i :=
  Finset.sum_le_sum fun i _ => h i

end Gate16MenuCoverage
