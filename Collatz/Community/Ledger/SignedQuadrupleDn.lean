import Mathlib

/-!
# Signed quadruple `dn` bounds

Abstract finite sequences `x t`, `y t` (death/drift steps).  With
`dn = ∑ max (-(x t + y t)) 0`, `xd = ∑ max (-x t) 0`,
`xp = ∑ max (x t) 0`, and `yd`, `yp` similarly, this file proves:

1. the slack identity
   `(xd + yd) - dn = ∑ (min (max (-x t) 0) (max (y t) 0)
                          + min (max (-y t) 0) (max (x t) 0))`;
2. the true lower bound `dn ≥ max (xd - yp) (max (yd - xp) 0)`;
3. that `dn ≥ max xd yd` is false in general (one step `x = -2`, `y = 1`).

Abstract algebra only: no census data and no persistence claim.
-/

namespace SignedQuadrupleDn

variable {ι : Type*}

/-- Total downward movement of the summed steps. -/
def dn (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ t ∈ s, max (-(x t + y t)) 0

/-- Total downward movement of `x` alone. -/
def xd (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ t ∈ s, max (-x t) 0

/-- Total upward movement of `x` alone. -/
def xp (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ t ∈ s, max (x t) 0

/-- Total downward movement of `y` alone. -/
def yd (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ t ∈ s, max (-y t) 0

/-- Total upward movement of `y` alone. -/
def yp (s : Finset ι) (y : ι → ℝ) : ℝ :=
  ∑ t ∈ s, max (y t) 0

/-- Pointwise slack identity for a single step. -/
theorem slack_pointwise (a b : ℝ) :
    (max (-a) 0 + max (-b) 0) - max (-(a + b)) 0
      = min (max (-a) 0) (max b 0) + min (max (-b) 0) (max a 0) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- (1) The slack identity over a finite index set. -/
theorem slack_identity (s : Finset ι) (x y : ι → ℝ) :
    (xd s x + yd s y) - dn s x y
      = ∑ t ∈ s, (min (max (-x t) 0) (max (y t) 0)
          + min (max (-y t) 0) (max (x t) 0)) := by
  unfold xd yd dn
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => slack_pointwise (x t) (y t)

/-- Pointwise: the summed downward step dominates `xd - yp` at each step. -/
theorem lower_pointwise_left (a b : ℝ) :
    max (-a) 0 - max b 0 ≤ max (-(a + b)) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- Pointwise: the summed downward step dominates `yd - xp` at each step. -/
theorem lower_pointwise_right (a b : ℝ) :
    max (-b) 0 - max a 0 ≤ max (-(a + b)) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- (2) The true lower bound `dn ≥ max (xd - yp) (max (yd - xp) 0)`. -/
theorem dn_lower_bound (s : Finset ι) (x y : ι → ℝ) :
    max (xd s x - yp s y) (max (yd s y - xp s x) 0) ≤ dn s x y := by
  rw [max_le_iff]
  constructor
  · unfold xd yp dn
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun t _ => lower_pointwise_left (x t) (y t)
  · rw [max_le_iff]
    constructor
    · unfold yd xp dn
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun t _ => lower_pointwise_right (x t) (y t)
    · unfold dn
      exact Finset.sum_nonneg fun t _ => le_max_right _ _

/-- (3) `dn ≥ max xd yd` is false in general: one step `x = -2`, `y = 1`
gives `dn = 1` but `max xd yd = 2`. -/
theorem dn_ge_max_xd_yd_false :
    ∃ (s : Finset Unit) (x y : Unit → ℝ),
      ¬ (max (xd s x) (yd s y) ≤ dn s x y) := by
  refine ⟨{()}, fun _ => -2, fun _ => 1, ?_⟩
  norm_num [dn, xd, yd]

end SignedQuadrupleDn

#print axioms SignedQuadrupleDn.slack_identity
#print axioms SignedQuadrupleDn.dn_lower_bound
#print axioms SignedQuadrupleDn.dn_ge_max_xd_yd_false
