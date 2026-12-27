import Mathlib.Tactic

namespace CollatzConjecture.SplitMuBindingWidth

/-- SplitMu510 binding algebra (slices in n-954d6dd4d8, n-8e710b0719,
n-431ee9a592, n-929cd9140c, n-d76f017c81). Abstract finite algebra only:
coverage, persistence, plateau-bin occupancy and the uniform
gamma/StepOnS assembly are caller hypotheses, not established here.
Integer scaling: `c100 s A = 100 * c(s,A)`, `c(s,A) = 25A - 549s/100`,
`R = 1049/40`, so `|c| ≤ R` iff `|c100| ≤ 2622`. -/
def c100 (s A : ℕ) : ℤ := 2500 * A - 549 * s

/-- The 38 binding pairs, `8 ≤ s ≤ 25`, `|c(s,A)| ≤ 1049/40`
(completeness is `binding_complete` below). -/
def bindingPairs : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

def bindingCs : List ℤ := bindingPairs.map (fun p => c100 p.1 p.2)

/-- Feasible-start grid count on the `1/200` grid:
`width * 200 + 1` with `width = min R (R - c)`. -/
def gridCount (s A : ℕ) : ℤ := if c100 s A ≤ 0 then 5246 else 5246 - 2 * c100 s A

theorem binding_length : bindingPairs.length = 38 := by decide

theorem binding_all_bound :
    ∀ p ∈ bindingPairs, |c100 p.1 p.2| ≤ 2622 := by decide

/-- Completeness: every `s ∈ [8,25]`, `A` with `|c(s,A)| ≤ R` is listed. -/
theorem binding_complete {s A : ℕ} (hs1 : 8 ≤ s) (hs2 : s ≤ 25)
    (hbound : |c100 s A| ≤ 2622) : (s, A) ∈ bindingPairs := by
  have hA : A ≤ 6 := by
    have h1 : c100 s A ≤ 2622 := le_trans (le_abs_self _) hbound
    unfold c100 at h1
    omega
  interval_cases s <;> interval_cases A <;>
    simp [bindingPairs, c100] at hbound ⊢

/-- Width distribution: 18 full width (`c ≤ 0`), 20 narrowed (`c > 0`),
2 with width `< 1` (`c100 ≥ 2523`), 4 with width `< 5` (`c100 ≥ 2123`),
8 with width `< 10` (`c100 ≥ 1623`). -/
theorem width_counts :
    (bindingCs.filter (fun c => c ≤ 0)).length = 18
      ∧ (bindingCs.filter (fun c => 0 < c)).length = 20
      ∧ (bindingCs.filter (fun c => 2523 ≤ c)).length = 2
      ∧ (bindingCs.filter (fun c => 2123 ≤ c)).length = 4
      ∧ (bindingCs.filter (fun c => 1623 ≤ c)).length = 8 := by
  decide

/-- Grid starts: narrowest 10 at `(18,5)`, then 128, 500, 618;
full width gives 5246. Counts below each successive value pin the order. -/
theorem grid_counts :
    gridCount 18 5 = 10 ∧ gridCount 9 3 = 128 ∧ gridCount 23 6 = 500
      ∧ gridCount 14 4 = 618
      ∧ (bindingPairs.filter (fun p => gridCount p.1 p.2 < 128)).length = 1
      ∧ (bindingPairs.filter (fun p => gridCount p.1 p.2 < 500)).length = 2
      ∧ (bindingPairs.filter (fun p => gridCount p.1 p.2 < 618)).length = 3
      ∧ (bindingPairs.filter (fun p => gridCount p.1 p.2 = 5246)).length = 18
      ∧ ∀ p ∈ bindingPairs, 10 ≤ gridCount p.1 p.2 := by
  decide

/-- `c` is a multiple of `1/100`; with a `1/200`-grid difference the total
is a multiple of `1/200`, equality `c + diff = 0` is attained at
`diff = -c`, and strict `< 0` costs exactly one grid step `1/200`. -/
theorem grid_equality {s A : ℕ} {diff : ℝ} {k : ℤ}
    (hdiff : diff = k / 200) :
    (∃ m : ℤ, (c100 s A : ℝ) / 100 + diff = m / 200)
      ∧ (c100 s A : ℝ) / 100 + (-((c100 s A : ℝ) / 100)) = 0
      ∧ ((c100 s A : ℝ) / 100 + diff < 0 →
          (c100 s A : ℝ) / 100 + diff ≤ -1 / 200) := by
  refine ⟨⟨2 * c100 s A + k, by rw [hdiff]; push_cast; ring⟩, by ring, ?_⟩
  intro h
  rw [hdiff] at h
  have hm : 2 * c100 s A + k ≤ -1 := by
    by_contra hcon
    push Not at hcon
    have : (0:ℝ) ≤ (2 * c100 s A + k : ℤ) := by exact_mod_cast hcon
    push_cast at this
    linarith
  have : ((2 * c100 s A + k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hm
  push_cast at this
  linarith

/-- Every binding `c` is at most `R - 1/200` (max `c100 = 2618`), so the
strict grid step is abstractly feasible for all 38. -/
theorem binding_max_le :
    ∀ p ∈ bindingPairs, c100 p.1 p.2 ≤ 2618 := by decide

/-- Decimal razor for `Gamma(r) = 1 / (1 - Lr)`, `L = 317/200`. -/
noncomputable def GammaR (r : ℝ) : ℝ := 1 / (1 - (317 / 200) * r)

theorem gamma_razor_iff {r : ℝ} (hden : 0 < 1 - (317 / 200) * r) :
    GammaR r < 15339 / 10000 ↔ r < 1067800 / 4862463 := by
  unfold GammaR
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

theorem razor_margin :
    (1067800 : ℝ) / 4862463 - 549 / 2500 = 7813 / 12156157500 := by
  norm_num

theorem razor_rounded_up_fails :
    ¬ GammaR (549 / 2500 + 1 / 1000000) < 15339 / 10000 := by
  norm_num [GammaR]

theorem razor_half_micro_passes :
    GammaR (549 / 2500 + 5 / 10000000) < 15339 / 10000 := by
  norm_num [GammaR]

/-- Route margin at `r0 = 549/2500`: `route(r) = (1-Lr)/(2(2-Lr))`. -/
theorem route_margin :
    (1 - (317 / 200) * (549 / 2500 : ℝ))
        / (2 * (2 - (317 / 200) * (549 / 2500))) - 19732 / 100000
      = 92289 / 20649175000 := by
  norm_num

/-- Product budget: total headroom in `x = Lr` is `7813/7669500000`, and
an equal first-order split overshoots by the positive cross term. -/
theorem product_budget :
    (5339 : ℝ) / 15339 - (317 / 200) * (549 / 2500) = 7813 / 7669500000 := by
  norm_num

theorem equal_split_overshoots {L r0 dx : ℝ}
    (hL : 0 < L) (hr0 : 0 < r0) (hdx : 0 < dx) :
    (L + dx / (2 * r0)) * (r0 + dx / (2 * L)) - L * r0
      = dx + dx ^ 2 / (4 * L * r0)
      ∧ dx < (L + dx / (2 * r0)) * (r0 + dx / (2 * L)) - L * r0 := by
  have heq : (L + dx / (2 * r0)) * (r0 + dx / (2 * L)) - L * r0
      = dx + dx ^ 2 / (4 * L * r0) := by
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 0 < dx ^ 2 / (4 * L * r0) := by positivity
  linarith

/-- Plateau starts (`c ≤ 4113/200`, i.e. `c100 ≤ 2056`) exclude exactly
five binding pairs; the top plateau-feasible binding value is `201/10`. -/
theorem plateau_excluded :
    bindingPairs.filter (fun p => 2057 ≤ c100 p.1 p.2)
      = [(9, 3), (14, 4), (18, 5), (19, 5), (23, 6)] := by
  decide

theorem plateau_top :
    ∀ p ∈ bindingPairs, c100 p.1 p.2 ≤ 2056 → c100 p.1 p.2 ≤ 2010 := by
  decide

set_option maxRecDepth 10000 in
/-- Ordered binding pairs: 216 with sum `> R` (`sum100 ≥ 2623`),
682 with sum `≤ 0`, 546 in between; total 1444. -/
theorem pair_counts :
    (bindingCs.product bindingCs).length = 1444
      ∧ ((bindingCs.product bindingCs).filter
          (fun q => 2623 ≤ q.1 + q.2)).length = 216
      ∧ ((bindingCs.product bindingCs).filter
          (fun q => q.1 + q.2 ≤ 0)).length = 682
      ∧ ((bindingCs.product bindingCs).filter
          (fun q => 0 < q.1 + q.2 ∧ q.1 + q.2 ≤ 2622)).length = 546 := by
  decide

end CollatzConjecture.SplitMuBindingWidth
