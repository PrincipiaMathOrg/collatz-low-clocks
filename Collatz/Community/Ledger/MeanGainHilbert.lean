import Mathlib.Tactic

/-!
# Mean gain identity and Hilbert equality example

Part `lean-bc531bc2c365`.  Abstract finite-sum form: `mean` is the
average over a nonempty finite index set.  The gain identity is
proved from the pointwise lift relation (the exact hypothesis the
concrete `L_s`, `lift`, `A_{s-1}` must supply), and the Hilbert
projective-metric equality example is the `nu = 0` case where the
two children coincide, so nonexpansiveness is an equality.
-/

namespace CollatzConjecture.MeanGainHilbert

open Finset

/-- Average of `f` over a finite set `s` (rational values). -/
def mean {ι : Type*} (s : Finset ι) (f : ι → ℚ) : ℚ :=
  (∑ i ∈ s, f i) / s.card

theorem mean_sub {ι : Type*} (s : Finset ι) (f g : ι → ℚ) :
    mean s f - mean s g = mean s (fun i => f i - g i) := by
  unfold mean
  rw [← sub_div, Finset.sum_sub_distrib]

theorem mean_const_mul {ι : Type*} (s : Finset ι) (c : ℚ)
    (f : ι → ℚ) :
    mean s (fun i => c * f i) = c * mean s f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_congr {ι : Type*} (s : Finset ι) {f g : ι → ℚ}
    (h : ∀ i ∈ s, f i = g i) : mean s f = mean s g := by
  unfold mean
  rw [Finset.sum_congr rfl h]

/-- Mean gain identity: if pointwise
`LsLift i - liftLprev i = (2/3) * (Aprev i - Lprev i)` on `s`,
then the same identity holds for means.  This is the abstract form
of `mean(L_s lift w) - mean(lift L_{s-1} w)
  = (2/3) mean(A_{s-1} w - L_{s-1} w)`. -/
theorem mean_gain {ι : Type*} (s : Finset ι)
    (LsLift liftLprev Aprev Lprev : ι → ℚ)
    (hpoint : ∀ i ∈ s,
      LsLift i - liftLprev i = (2 / 3) * (Aprev i - Lprev i)) :
    mean s LsLift - mean s liftLprev =
      (2 / 3) * mean s (fun i => Aprev i - Lprev i) := by
  rw [mean_sub, ← mean_const_mul]
  exact mean_congr s hpoint

/-- Variant with the right side written as a difference of means. -/
theorem mean_gain' {ι : Type*} (s : Finset ι)
    (LsLift liftLprev Aprev Lprev : ι → ℚ)
    (hpoint : ∀ i ∈ s,
      LsLift i - liftLprev i = (2 / 3) * (Aprev i - Lprev i)) :
    mean s LsLift - mean s liftLprev =
      (2 / 3) * (mean s Aprev - mean s Lprev) := by
  rw [mean_gain s LsLift liftLprev Aprev Lprev hpoint, mean_sub]

/-- Hilbert projective distance on positive rational vectors,
in multiplicative form: `hilbertRatio x y =
(max_i x_i/y_i) / (min_i x_i/y_i) ≥ 1`, with equality iff `x` and
`y` are proportional.  We use the two-coordinate case. -/
def hilbertRatio (x y : Fin 2 → ℚ) : ℚ :=
  max (x 0 / y 0) (x 1 / y 1) / min (x 0 / y 0) (x 1 / y 1)

/-- The `nu = 0` equality example: when the two children coincide
(`x = y`), the Hilbert ratio is exactly `1`, so the nonexpansive
bound `ratio ≤ 1` is attained with equality; no strict contraction
is possible in this case. -/
theorem hilbertRatio_self {x : Fin 2 → ℚ}
    (hx : ∀ i, 0 < x i) : hilbertRatio x x = 1 := by
  unfold hilbertRatio
  have h0 : x 0 / x 0 = 1 := div_self (ne_of_gt (hx 0))
  have h1 : x 1 / x 1 = 1 := div_self (ne_of_gt (hx 1))
  rw [h0, h1]
  norm_num

/-- Proportional children also give ratio `1` (equality case). -/
theorem hilbertRatio_smul {x : Fin 2 → ℚ} {c : ℚ}
    (hx : ∀ i, 0 < x i) (hc : 0 < c) :
    hilbertRatio (fun i => c * x i) x = 1 := by
  unfold hilbertRatio
  have h0 : (c * x 0) / x 0 = c :=
    mul_div_cancel_right₀ c (ne_of_gt (hx 0))
  have h1 : (c * x 1) / x 1 = c :=
    mul_div_cancel_right₀ c (ne_of_gt (hx 1))
  rw [h0, h1, max_self, min_self]
  exact div_self (ne_of_gt hc)

/-- Nonexpansiveness cannot be improved to strict contraction in
general: there exist positive children with ratio exactly `1`. -/
theorem hilbert_equality_example :
    ∃ x y : Fin 2 → ℚ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      hilbertRatio x y = 1 := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, ?_⟩
  exact hilbertRatio_self (fun _ => one_pos)

#print axioms mean_gain
#print axioms hilbertRatio_self
#print axioms hilbert_equality_example

end CollatzConjecture.MeanGainHilbert
