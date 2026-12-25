import Mathlib

namespace CollatzConjecture.BindingDiffPairsMoments

/-!
Abstract finite algebra for the SplitMu510 binding dictionary
`c(s,A) = 25A - 549s/100`, `s ∈ [8,25]`, `A ∈ [0,s]`, `R = 1049/40`,
binding iff `|c| ≤ R` (38 entries). Consumer `lean-647421c29819`;
persistence and coverage are NOT established here.
Integer scaling `C = 100c = 2500A - 549s` is used for pair counts.
-/

def R : ℚ := 1049 / 40

def cval (p : ℕ × ℕ) : ℚ := 25 * p.2 - 549 * p.1 / 100

def Cval (p : ℕ × ℕ) : ℤ := 2500 * p.2 - 549 * p.1

def binding : List (ℕ × ℕ) := [(8, 1), (8, 2), (9, 1), (9, 2), (9, 3), (10, 2), (10, 3), (11, 2), (11, 3), (12, 2), (12, 3), (13, 2), (13, 3), (14, 3), (14, 4), (15, 3), (15, 4), (16, 3), (16, 4), (17, 3), (17, 4), (18, 3), (18, 4), (18, 5), (19, 4), (19, 5), (20, 4), (20, 5), (21, 4), (21, 5), (22, 4), (22, 5), (23, 5), (23, 6), (24, 5), (24, 6), (25, 5), (25, 6)]

theorem binding_count : binding.length = 38 := by decide

theorem binding_all : ∀ p ∈ binding, |cval p| ≤ R ∧ 8 ≤ p.1 ∧ p.1 ≤ 25 ∧ p.2 ≤ p.1 := by
  norm_num [binding, cval, R]

theorem binding_complete : ∀ s A : ℕ, 8 ≤ s → s ≤ 25 → A ≤ s →
    |25 * (A : ℚ) - 549 * s / 100| ≤ R → (s, A) ∈ binding := by
  intro s A hs1 hs2 hA h
  interval_cases s <;> interval_cases A <;> norm_num [binding, R] at h <;> norm_num [binding]

-- Ordered difference-pair counts (1444 pairs), integer scaled.
set_option maxRecDepth 8192 in
theorem pair_counts :
    (binding.product binding).length = 1444 ∧
    ((binding.product binding).filter (fun q => Cval q.1 - Cval q.2 ≥ 2623)).length = 180 ∧
    ((binding.product binding).filter (fun q => Cval q.1 - Cval q.2 ≤ -2623)).length = 180 ∧
    ((binding.product binding).filter (fun q => |Cval q.1 - Cval q.2| ≤ 2622)).length = 1084 ∧
    ((binding.product binding).filter (fun q => Cval q.1 - Cval q.2 ≥ 1312)).length = 417 ∧
    ((binding.product binding).filter (fun q => |Cval q.1 - Cval q.2| ≤ 59)).length = 76 ∧
    ((binding.product binding).filter (fun q => |Cval q.1 - Cval q.2| ≤ 1311)).length = 610 := by
  decide

theorem max_diff : ∀ p ∈ binding, ∀ q ∈ binding, cval p - cval q ≤ 5059 / 100 := by
  have hb : ∀ p ∈ binding, -2441 / 100 ≤ cval p ∧ cval p ≤ 1309 / 50 := by
    norm_num [binding, cval]
  intro p hp q hq
  have h1 := (hb p hp).2
  have h2 := (hb q hq).1
  linarith

theorem moments :
    (binding.map (fun p => cval p ^ 3)).sum = 27587327793 / 1000000 ∧
    (binding.map (fun p => |cval p| ^ 3)).sum = 176052773411 / 1000000 ∧
    (binding.map (fun p => cval p ^ 4)).sum = 14925054500779 / 4000000 ∧
    (27587327793 : ℚ) / 176052773411 < 1 / 6 := by
  norm_num [binding, cval]

/-- `floor (c/5)` bins for `-5, …, 5`, via `C / 500` integer division. -/
theorem floor_bins :
    (binding.filter (fun p => Cval p / 500 = -5)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = -4)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = -3)).length = 3 ∧
    (binding.filter (fun p => Cval p / 500 = -2)).length = 3 ∧
    (binding.filter (fun p => Cval p / 500 = -1)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = 0)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = 1)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = 2)).length = 3 ∧
    (binding.filter (fun p => Cval p / 500 = 3)).length = 3 ∧
    (binding.filter (fun p => Cval p / 500 = 4)).length = 4 ∧
    (binding.filter (fun p => Cval p / 500 = 5)).length = 2 := by
  decide

set_option maxRecDepth 8192 in
theorem same_s :
    ((binding.product binding).filter (fun q => q.1.1 = q.2.1 ∧ q.1 ≠ q.2)).length = 44 ∧
    ((binding.product binding).filter
      (fun q => q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ |(q.1.2 : ℤ) - q.2.2| = 1)).length = 40 ∧
    ((binding.product binding).filter
      (fun q => q.1.1 = q.2.1 ∧ q.1 ≠ q.2 ∧ |(q.1.2 : ℤ) - q.2.2| = 2)).length = 4 ∧
    ∀ p q : ℕ × ℕ, p.1 = q.1 → cval p - cval q = 25 * ((p.2 : ℚ) - q.2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p q h
  simp [cval, ← h]
  ring

theorem sign_halves :
    (binding.filter (fun p => p.2 ≤ 3 ∧ 0 < cval p)).length = 7 ∧
    (binding.filter (fun p => p.2 ≤ 3)).length = 18 ∧
    (binding.filter (fun p => 4 ≤ p.2 ∧ 0 < cval p)).length = 13 ∧
    (binding.filter (fun p => 4 ≤ p.2)).length = 20 ∧
    (binding.filter (fun p => p.1 ≤ 16)).length = 19 ∧
    ((binding.filter (fun p => p.1 ≤ 16)).map cval).sum = 59 / 4 ∧
    (binding.filter (fun p => p.1 ≤ 16 ∧ 0 < cval p)).length = 10 ∧
    (binding.filter (fun p => 17 ≤ p.1)).length = 19 ∧
    ((binding.filter (fun p => 17 ≤ p.1)).map cval).sum = 649 / 25 ∧
    (binding.filter (fun p => 17 ≤ p.1 ∧ 0 < cval p)).length = 10 := by
  norm_num [binding, cval]

theorem weighted_means :
    (binding.map (fun p => (p.1 : ℚ))).sum = 621 ∧
    (binding.map (fun p => (p.2 : ℚ))).sum = 138 ∧
    (binding.map (fun p => p.1 * cval p)).sum = 3397 / 4 ∧
    (binding.map (fun p => p.2 * cval p)).sum = 13522 / 25 ∧
    (3397 : ℚ) / 2484 > 4071 / 3800 ∧
    (13522 : ℚ) / 25 / 138 = 6761 / 1725 := by
  norm_num [binding, cval]

end CollatzConjecture.BindingDiffPairsMoments
