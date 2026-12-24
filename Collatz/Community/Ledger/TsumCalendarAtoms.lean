import Mathlib
import Collatz.Community.Ledger.CalendarShiftAtoms
import Collatz.Community.Ledger.GaussianFloorAtom
import Collatz.Community.Ledger.RoundedGaussianLaw

/-! # Facts A and B for infinite-support pmfs, and the composed atom bound on `stepsLaw`

`CalendarShiftAtoms` (n-9488cee51b) has facts A and B for finite sums; the law `stepsLaw` of the
iterated smoothing (`RoundedGaussianLaw`, n-a0588468af) has infinite support. Here:

* `tsum_mul_comp_le` / `calendar_shift_tsum` (fact A, `tsum`): for `θ > 1`, `0 ≤ p ≤ ε`, `g ≥ 0`
  summable: `∑' j, p j · g (c + 2⌊θ j⌋) ≤ ε · ∑' s, g s`;
* `conv_atom_le_tsum` (fact B, `tsum`): `∑' e, p (n - e) · r e ≤ ε` for a pmf `r` and `0 ≤ p ≤ ε`;
  `conv_le_left`: `conv p r j ≤ ε` when the first factor has atoms `≤ ε`;
* `stepsLaw_le`: the law of a schedule `q :: qs` has atoms at most those of its first step;
* `stepLaw_le`: the step law `⌊N(0, q/2)⌋` has atoms `≤ (√(2π · q/2))⁻¹` (`GaussianFloorAtom`);
* `calendar_stepsLaw_le` (the composed consumer): for `θ > 1`, `q ≠ 0`,
  `∑' j, stepsLaw (q :: qs) j · g (c + 2⌊θ (i + j)⌋) ≤ (√(2π · q/2))⁻¹ · ∑' s, g s`.

Collatz is not proved; `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.TsumCalendarAtoms
open Real CollatzConjecture.IteratedSmoothing CollatzConjecture.RoundedGaussianLaw
open scoped NNReal

/-- Injective reindexing against a sub-`ε` weight. -/
theorem tsum_mul_comp_le {p g : ℤ → ℝ} {f : ℤ → ℤ} {ε : ℝ} (hf : Function.Injective f)
    (hp0 : ∀ j, 0 ≤ p j) (hpε : ∀ j, p j ≤ ε) (hg0 : ∀ s, 0 ≤ g s) (hgs : Summable g) :
    ∑' j, p j * g (f j) ≤ ε * ∑' s, g s := by
  have hε : 0 ≤ ε := (hp0 0).trans (hpε 0)
  have hgf : Summable fun j => g (f j) := hgs.comp_injective hf
  have h1 : Summable fun j => p j * g (f j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hp0 j) (hg0 _))
      (fun j => mul_le_mul_of_nonneg_right (hpε j) (hg0 _)) (hgf.mul_left ε)
  calc ∑' j, p j * g (f j) ≤ ∑' j, ε * g (f j) :=
        Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right (hpε j) (hg0 _)) h1
          (hgf.mul_left ε)
    _ = ε * ∑' j, g (f j) := tsum_mul_left
    _ ≤ ε * ∑' s, g s :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum_of_inj f hf (fun c _ => hg0 c) (fun j => le_rfl) hgf hgs) hε

/-- **Fact A for infinite sums.** -/
theorem calendar_shift_tsum {θ ε : ℝ} (hθ : 1 < θ) {p g : ℤ → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hpε : ∀ j, p j ≤ ε) (hg0 : ∀ s, 0 ≤ g s) (hgs : Summable g) (c : ℤ) :
    ∑' j, p j * g (c + 2 * ⌊θ * j⌋) ≤ ε * ∑' s, g s :=
  tsum_mul_comp_le (CalendarShiftAtoms.calendar_injective hθ c) hp0 hpε hg0 hgs

/-- **Fact B for infinite sums.** -/
theorem conv_atom_le_tsum {ε : ℝ} {p r : ℤ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpε : ∀ j, p j ≤ ε)
    (hr : IsPMF r) (n : ℤ) : ∑' e, p (n - e) * r e ≤ ε := by
  have hs : Summable fun e => p (n - e) * r e :=
    Summable.of_nonneg_of_le (fun e => mul_nonneg (hp0 _) (hr.nonneg e))
      (fun e => mul_le_mul_of_nonneg_right (hpε _) (hr.nonneg e)) (hr.hasSum.summable.mul_left ε)
  calc ∑' e, p (n - e) * r e ≤ ∑' e, ε * r e :=
        Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_right (hpε _) (hr.nonneg e)) hs
          (hr.hasSum.summable.mul_left ε)
    _ = ε := by rw [tsum_mul_left, hr.hasSum.tsum_eq, mul_one]

/-- The convolution has atoms at most those of its first factor. -/
theorem conv_le_left {ε : ℝ} {p r : ℤ → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hpε : ∀ j, p j ≤ ε)
    (hr : IsPMF r) (j : ℤ) : conv p r j ≤ ε := by
  have h1 : HasSum (fun k => r (j - k)) 1 := by
    have := (Equiv.subLeft j).hasSum_iff.mpr hr.hasSum
    simpa [Function.comp_def] using this
  have hs : Summable fun k => p k * r (j - k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hp0 k) (hr.nonneg _))
      (fun k => mul_le_mul_of_nonneg_right (hpε k) (hr.nonneg _)) (h1.summable.mul_left ε)
  unfold conv
  calc ∑' k, p k * r (j - k) ≤ ∑' k, ε * r (j - k) :=
        Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hpε k) (hr.nonneg _)) hs
          (h1.summable.mul_left ε)
    _ = ε := by rw [tsum_mul_left, h1.tsum_eq, mul_one]

/-- The law of the schedule `q :: qs` has atoms at most those of its first step. -/
theorem stepsLaw_le {ρ : ℕ → ℤ → ℝ} (hρ : ∀ q, IsPMF (ρ q)) {q : ℕ} {qs : List ℕ} {ε : ℝ}
    (hq : ∀ j, ρ q j ≤ ε) (j : ℤ) : stepsLaw ρ (q :: qs) j ≤ ε := by
  show conv (ρ q) (stepsLaw ρ qs) j ≤ ε
  exact conv_le_left (hρ q).nonneg hq (stepsLaw_isPMF hρ qs) j

/-- The step law `⌊N(0, q/2)⌋` has atoms at most `(√(2π · q/2))⁻¹`. -/
theorem stepLaw_le {q : ℕ} (hq : q ≠ 0) (j : ℤ) :
    stepLaw q j ≤ (√(2 * π * (((q : ℝ≥0) / 2 : ℝ≥0) : ℝ)))⁻¹ :=
  GaussianFloorAtom.gaussian_floor_atom_real 0 (div_ne_zero (Nat.cast_ne_zero.mpr hq) two_ne_zero) j

/-- **The composed consumer.** For `θ > 1` and a schedule whose first step is `q ≠ 0`, the
calendar-shifted envelope `g ≥ 0` averaged against the law of `J - i` costs at most the first
step's atom bound times `‖g‖₁`. -/
theorem calendar_stepsLaw_le {θ : ℝ} (hθ : 1 < θ) {q : ℕ} (hq : q ≠ 0) (qs : List ℕ)
    {g : ℤ → ℝ} (hg0 : ∀ s, 0 ≤ g s) (hgs : Summable g) (c i : ℤ) :
    ∑' j, stepsLaw stepLaw (q :: qs) j * g (c + 2 * ⌊θ * ((i + j : ℤ) : ℝ)⌋) ≤
      (√(2 * π * (((q : ℝ≥0) / 2 : ℝ≥0) : ℝ)))⁻¹ * ∑' s, g s := by
  have hinj : Function.Injective fun j : ℤ => c + 2 * ⌊θ * ((i + j : ℤ) : ℝ)⌋ := by
    intro x y h
    have h' := CalendarShiftAtoms.calendar_injective hθ c
      (show c + 2 * ⌊θ * ((i + x : ℤ) : ℝ)⌋ = c + 2 * ⌊θ * ((i + y : ℤ) : ℝ)⌋ from h)
    omega
  exact tsum_mul_comp_le hinj (stepsLaw_isPMF stepLaw_isPMF _).nonneg
    (stepsLaw_le stepLaw_isPMF (stepLaw_le hq)) hg0 hgs

end CollatzConjecture.TsumCalendarAtoms
