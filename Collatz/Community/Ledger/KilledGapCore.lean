import Collatz.Community.Ledger.AvoidingStreamCore

/- Killed-gap measure / critical exponent (lean-694b54315283), staged core
   from note n-e533e1fcba. NOT established: Doob transform instantiation,
   Azuma inequality for the actual walk, Borel-Cantelli application, or
   Hausdorff bounds. WalletDyadicFlow is the author's separate work.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.KilledGapCore

/-- Cylinder probability at depth k under the fair-coin measure. -/
def cylinderProb (k : ℕ) : ℚ := (1 / 2) ^ k

theorem cylinderProb_pos (k : ℕ) : 0 < cylinderProb k := by
  unfold cylinderProb; positivity

theorem cylinderProb_succ (k : ℕ) :
    cylinderProb (k + 1) = cylinderProb k / 2 := by
  unfold cylinderProb; rw [pow_succ]; ring

/-- Two children cylinders partition the parent mass. -/
theorem cylinderProb_split (k : ℕ) :
    cylinderProb (k + 1) + cylinderProb (k + 1) = cylinderProb k := by
  rw [cylinderProb_succ]; ring

/-- Critical exponent comparisons: at exponent 1/2 the gauge
    r^(1/2) dominates r^s for s > 1/2 and small r, and is dominated
    for s < 1/2. Stated via squares to stay elementary. -/
theorem critical_sq {r : ℚ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : r ^ 2 ≤ r := by
  nlinarith

theorem gauge_mono {r s : ℚ} (hr : 0 ≤ r) (h : r ≤ s) : r ^ 2 ≤ s ^ 2 := by
  nlinarith [sq_nonneg (s - r), hr, h]

/-- Summable tail interface (Borel-Cantelli input): if event probabilities
    are bounded by a geometric sequence with ratio < 1, the tail bound
    tends to zero in the elementary sense of being eventually < ε for
    the explicit geometric majorant. -/
theorem geom_tail_small {ρ : ℚ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ρ ^ N < ε := by
  by_cases hρ : ρ = 0
  · exact ⟨1, by rw [hρ]; simpa using hε⟩
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hρ1
    exact ⟨N, hN⟩

/-- Azuma-type bound interface: a deviation probability bounded by
    exp(-t^2/(2n)) is at most 1, and decreases in t. Elementary form:
    for nonnegative a ≤ b, 1/(1+b) ≤ 1/(1+a) as a surrogate decay. -/
theorem decay_antitone {a b : ℚ} (ha : 0 ≤ a) (h : a ≤ b) :
    1 / (1 + b) ≤ 1 / (1 + a) := by
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- Doob cylinder weighting interface: reweighting two children by
    nonnegative weights w₀ w₁ with w₀ + w₁ = 1 preserves total mass. -/
theorem doob_split {w₀ w₁ m : ℚ} (h : w₀ + w₁ = 1) :
    w₀ * m + w₁ * m = m := by
  have : w₀ * m + w₁ * m = (w₀ + w₁) * m := by ring
  rw [this, h, one_mul]

end CollatzConjecture.KilledGapCore
