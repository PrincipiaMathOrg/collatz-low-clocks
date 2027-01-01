import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tariff monotonicity: licence inclusion at fixed rank (abstract core)

Formalizes the tariff-monotonicity statement delegated in part
`lean-7ded918c0144` (from "Licence types outside density bound, or Source
concentration", `n-36afa3b8e8`).  This is verification/formalization of an
abstract price-monotonicity argument, not a new mechanism, and it discharges
neither row-314 callback.

Setup, with every price hypothesis explicit.  Buyers `x : X`, helpers
`h : H`, a tariff-independent admissibility relation `A x h` (the geometric
licence data at fixed rank), a price `price τ h` at tariff `τ`, and a budget
`budget x` at the fixed rank.  A buyer is licensed at tariff `τ` when some
admissible helper is affordable: `price τ h ≤ budget x`.

Main points:

* If the price is monotone in the tariff, the licensed set is antitone in
  the tariff.  In particular the tariff-`τ` licensed set for `τ ≥ 1` is
  contained in the tariff-`1` priced set.  This is the requested inclusion.
* For the scaling price `price τ h = τ * base h` with `base h ≥ 0`,
  monotonicity is automatic, licensing at `τ > 0` is equivalent to a helper
  with `base h ≤ budget x / τ`, and tariff-`τ` licensing with budget `b`
  equals tariff-`1` licensing with budget `b / τ`.
* The inclusion can be strict (one buyer, one helper, `base = 2`,
  `budget = 3`: licensed at tariff `1`, not at tariff `2`), and equality
  holds exactly when every tariff-`1` witness can be replaced by one still
  affordable at tariff `τ` (slack criterion).
* A buyer licensed at some tariff `τ > 1` (scaling price) iff some
  admissible helper has `base h < budget x`, or `base h = 0` with
  `budget x ≥ 0`: strict slack at tariff `1` is exactly what survives a
  tariff increase.  A free helper (`base h = 0`) with nonnegative budget
  licenses at every tariff; with negative budget and nonnegative base
  prices, no positive tariff licenses.

Connection to Collatz: in the row-314 licence route toward
`noDivergentOrbit`/`noNontrivialCycle` via `Q(B)`, `B = 82 + 288 * h`, at
`Row314ResidualBuyerRank.rank`, licence types are priced at a tariff and a
density bound is proved for the tariff-`1` priced set.  The inclusion here
is what lets that bound apply to higher-tariff licence types: they form a
subset, so no separate density argument is needed for them, and conversely
any buyer only licensed with strict slack is the only kind that can appear
at tariff `> 1`.  Remaining explicit links: identification of `A`, `price`
and `budget` with the actual licence/`price`/`Purchased` definitions at the
fixed rank, monotonicity of the actual price in the tariff there, the
tariff-`1` density bound itself, Source concentration, transfer, and both
row-314 callbacks.  Neither callback is discharged and Collatz is not
proved.
-/

namespace TariffMonotonicity

variable {X H : Type*}

/-- Licensed at tariff `τ`: some admissible helper is affordable. -/
def Licensed (A : X → H → Prop) (price : ℝ → H → ℝ) (budget : X → ℝ)
    (τ : ℝ) : Set X :=
  {x | ∃ h, A x h ∧ price τ h ≤ budget x}

/-- Antitonicity: if prices are monotone in the tariff, raising the tariff
only shrinks the licensed set. -/
theorem licensed_antitone {A : X → H → Prop} {price : ℝ → H → ℝ}
    {budget : X → ℝ} (hmono : ∀ h, Monotone fun τ => price τ h)
    {σ τ : ℝ} (hστ : σ ≤ τ) :
    Licensed A price budget τ ⊆ Licensed A price budget σ := by
  rintro x ⟨h, hA, hprice⟩
  exact ⟨h, hA, le_trans (hmono h hστ) hprice⟩

/-- The requested inclusion: tariff `τ ≥ 1` licensed set is contained in
the tariff-`1` priced set, under explicit price monotonicity. -/
theorem licensed_subset_tariff_one {A : X → H → Prop} {price : ℝ → H → ℝ}
    {budget : X → ℝ} (hmono : ∀ h, Monotone fun τ => price τ h)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    Licensed A price budget τ ⊆ Licensed A price budget 1 :=
  licensed_antitone hmono hτ

/-- Scaling price: `price τ h = τ * base h`. -/
def scalingPrice (base : H → ℝ) : ℝ → H → ℝ := fun τ h => τ * base h

/-- Scaling prices with nonnegative base are monotone in the tariff. -/
theorem scalingPrice_monotone {base : H → ℝ} (hbase : ∀ h, 0 ≤ base h)
    (h : H) : Monotone fun τ => scalingPrice base τ h := by
  intro σ τ hστ
  unfold scalingPrice
  exact mul_le_mul_of_nonneg_right hστ (hbase h)

/-- Scaling-price version of the inclusion: for `τ ≥ 1`, tariff-`τ`
licensed buyers are tariff-`1` priced, provided base prices are
nonnegative. -/
theorem scaling_licensed_subset_tariff_one {A : X → H → Prop}
    {base : H → ℝ} {budget : X → ℝ} (hbase : ∀ h, 0 ≤ base h)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    Licensed A (scalingPrice base) budget τ ⊆
      Licensed A (scalingPrice base) budget 1 :=
  licensed_subset_tariff_one (scalingPrice_monotone hbase) hτ

/-- Threshold form: at tariff `τ > 0`, licensing is a helper whose base
price is at most `budget x / τ`. -/
theorem scaling_licensed_iff {A : X → H → Prop} {base : H → ℝ}
    {budget : X → ℝ} {τ : ℝ} (hτ : 0 < τ) (x : X) :
    x ∈ Licensed A (scalingPrice base) budget τ ↔
      ∃ h, A x h ∧ base h ≤ budget x / τ := by
  constructor
  · rintro ⟨h, hA, hprice⟩
    refine ⟨h, hA, ?_⟩
    unfold scalingPrice at hprice
    rw [le_div_iff₀ hτ]
    linarith [hprice]
  · rintro ⟨h, hA, hbase⟩
    refine ⟨h, hA, ?_⟩
    unfold scalingPrice
    rw [le_div_iff₀ hτ] at hbase
    linarith [hbase]

/-- Budget rescaling: tariff-`τ` licensing with budget `b` is tariff-`1`
licensing with budget `b / τ`. -/
theorem scaling_licensed_budget_div {A : X → H → Prop} {base : H → ℝ}
    {budget : X → ℝ} {τ : ℝ} (hτ : 0 < τ) :
    Licensed A (scalingPrice base) budget τ =
      Licensed A (scalingPrice base) (fun x => budget x / τ) 1 := by
  ext x
  rw [scaling_licensed_iff hτ]
  constructor
  · rintro ⟨h, hA, hb⟩
    exact ⟨h, hA, by unfold scalingPrice; simpa using hb⟩
  · rintro ⟨h, hA, hb⟩
    refine ⟨h, hA, ?_⟩
    unfold scalingPrice at hb
    simpa using hb

/-- Strictness countermodel: the inclusion can be strict.  One buyer, one
helper, base price `2`, budget `3`: licensed at tariff `1`, not at
tariff `2`.  So tariff monotonicity alone never upgrades a tariff-`1`
licence to a higher tariff. -/
theorem inclusion_strict_countermodel :
    ∃ (A : Unit → Unit → Prop) (base : Unit → ℝ) (budget : Unit → ℝ),
      (∀ h, 0 ≤ base h) ∧
      Licensed A (scalingPrice base) budget 2 ⊂
        Licensed A (scalingPrice base) budget 1 := by
  refine ⟨fun _ _ => True, fun _ => 2, fun _ => 3, fun _ => by norm_num, ?_, ?_⟩
  · exact scaling_licensed_subset_tariff_one (fun _ => by norm_num) (by norm_num)
  · intro hsub
    have hmem : (Unit.unit : Unit) ∈
        Licensed (fun _ _ : Unit => True)
          (scalingPrice fun _ : Unit => (2 : ℝ))
          (fun _ : Unit => (3 : ℝ)) 1 := by
      exact ⟨Unit.unit, trivial, by unfold scalingPrice; norm_num⟩
    obtain ⟨h, -, hprice⟩ := hsub hmem
    unfold scalingPrice at hprice
    norm_num at hprice

/-- Equality criterion: tariff-`τ` and tariff-`1` licensed sets agree iff
every tariff-`1` licensed buyer has a witness still affordable at
tariff `τ` (the slack condition). -/
theorem licensed_eq_tariff_one_iff {A : X → H → Prop} {price : ℝ → H → ℝ}
    {budget : X → ℝ} (hmono : ∀ h, Monotone fun τ => price τ h)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    Licensed A price budget τ = Licensed A price budget 1 ↔
      ∀ x ∈ Licensed A price budget 1,
        ∃ h, A x h ∧ price τ h ≤ budget x := by
  constructor
  · intro heq x hx
    rw [← heq] at hx
    exact hx
  · intro hslack
    apply Set.Subset.antisymm (licensed_subset_tariff_one hmono hτ)
    intro x hx
    exact hslack x hx

/-- What survives a tariff increase: a buyer is licensed at some tariff
`τ > 1` (scaling price, nonnegative base) iff some admissible helper has
strict slack `base h < budget x`, or is free with nonnegative budget. -/
theorem exists_tariff_gt_one_licensed_iff {A : X → H → Prop}
    {base : H → ℝ} {budget : X → ℝ} (hbase : ∀ h, 0 ≤ base h) (x : X) :
    (∃ τ > 1, x ∈ Licensed A (scalingPrice base) budget τ) ↔
      ∃ h, A x h ∧ (base h < budget x ∨ (base h = 0 ∧ 0 ≤ budget x)) := by
  constructor
  · rintro ⟨τ, hτ, h, hA, hprice⟩
    unfold scalingPrice at hprice
    refine ⟨h, hA, ?_⟩
    by_cases hb : base h = 0
    · right
      refine ⟨hb, ?_⟩
      rw [hb, mul_zero] at hprice
      exact hprice
    · left
      have hpos : 0 < base h := lt_of_le_of_ne (hbase h) (Ne.symm hb)
      have : base h < τ * base h := by
        have h1 : (1 : ℝ) * base h < τ * base h :=
          mul_lt_mul_of_pos_right hτ hpos
        simpa using h1
      linarith
  · rintro ⟨h, hA, hlt | ⟨hb, hbudget⟩⟩
    · -- Pick `τ` strictly between `1` and `budget x / base h` when
      -- `base h > 0`; if `base h = 0` then `budget x > 0` and `τ = 2` works.
      by_cases hb : base h = 0
      · refine ⟨2, by norm_num, h, hA, ?_⟩
        unfold scalingPrice
        rw [hb, mul_zero]
        linarith [hlt, hb ▸ hlt]
      · have hpos : 0 < base h := lt_of_le_of_ne (hbase h) (Ne.symm hb)
        have hratio : 1 < budget x / base h := by
          rw [lt_div_iff₀ hpos]
          linarith
        obtain ⟨τ, hτ1, hτ2⟩ := exists_between hratio
        refine ⟨τ, hτ1, h, hA, ?_⟩
        unfold scalingPrice
        rw [lt_div_iff₀ hpos] at hτ2
        linarith
    · refine ⟨2, by norm_num, h, hA, ?_⟩
      unfold scalingPrice
      rw [hb, mul_zero]
      exact hbudget

/-- A free admissible helper licenses at every tariff, given nonnegative
budget. -/
theorem licensed_of_free_helper {A : X → H → Prop} {base : H → ℝ}
    {budget : X → ℝ} {x : X} {h : H} (hA : A x h) (hb : base h = 0)
    (hbudget : 0 ≤ budget x) (τ : ℝ) :
    x ∈ Licensed A (scalingPrice base) budget τ := by
  refine ⟨h, hA, ?_⟩
  unfold scalingPrice
  rw [hb, mul_zero]
  exact hbudget

/-- Negative budget licenses nobody at a positive tariff when base prices
are nonnegative. -/
theorem not_licensed_of_budget_neg {A : X → H → Prop} {base : H → ℝ}
    {budget : X → ℝ} (hbase : ∀ h, 0 ≤ base h) {x : X}
    (hbudget : budget x < 0) {τ : ℝ} (hτ : 0 < τ) :
    x ∉ Licensed A (scalingPrice base) budget τ := by
  rintro ⟨h, -, hprice⟩
  unfold scalingPrice at hprice
  have hnonneg : 0 ≤ τ * base h := mul_nonneg hτ.le (hbase h)
  linarith

#print axioms licensed_antitone
#print axioms licensed_subset_tariff_one
#print axioms scalingPrice_monotone
#print axioms scaling_licensed_subset_tariff_one
#print axioms scaling_licensed_iff
#print axioms scaling_licensed_budget_div
#print axioms inclusion_strict_countermodel
#print axioms licensed_eq_tariff_one_iff
#print axioms exists_tariff_gt_one_licensed_iff
#print axioms licensed_of_free_helper
#print axioms not_licensed_of_budget_neg

end TariffMonotonicity
