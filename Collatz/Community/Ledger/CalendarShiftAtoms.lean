import Mathlib

/-! # Calendar-shift atoms (model facts A and B of n-2012ff4782)

Two elementary facts about integer mass functions, used in the anticoncentration step of
n-2012ff4782 (Dingus158), i.e. "the calendar shift `2⌊θj⌋` has atoms `O(1/√k)`, average the
envelope over `j` first" (n-35a7408435) and the counting step of n-d567952f7e (3).

* `calendar_shift_le` (fact A): for `θ > 1`, `0 ≤ p ≤ ε` and `g ≥ 0`,
  `∑_{j ∈ S} p j · g (c + 2⌊θ j⌋) ≤ ε · ∑_{s ∈ T} g s` for every finset `S` and every finset `T`
  containing the support of `g`. The map `j ↦ c + 2⌊θ j⌋` is injective (`floor_mul_strictMono`).
  `calendar_shift_le_supp` is the finite-support form of the draft (sums over the supports).
* `conv_atom_le` (fact B): for `p ≤ ε` and a nonnegative `r` with total mass `1` on `R`,
  `∑_{e ∈ R} p (n - e) · r e ≤ ε`; `conv_atom_le_supp` is the finite-support form.

No trajectories here: the inputs W (9)/(19) and C1358 that connect this to Collatz orbits are not
included. Collatz is not proved and `noNontrivialCycle`, `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.CalendarShiftAtoms
open Finset

/-- For `θ > 1`, `j ↦ ⌊θ j⌋` is strictly increasing on `ℤ` (`θ (j + 1) ≥ θ j + 1`). -/
theorem floor_mul_strictMono {θ : ℝ} (hθ : 1 < θ) : StrictMono (fun j : ℤ => ⌊θ * j⌋) := by
  intro i j hij
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : θ * i + 1 ≤ θ * j := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ.le) (sub_nonneg.mpr h1)]
  have h3 : ⌊θ * i + 1⌋ ≤ ⌊θ * j⌋ := Int.floor_mono h2
  rw [Int.floor_add_one] at h3
  show ⌊θ * i⌋ < ⌊θ * j⌋
  omega

/-- The calendar shift `j ↦ c + 2⌊θ j⌋` is injective for `θ > 1`. -/
theorem calendar_injective {θ : ℝ} (hθ : 1 < θ) (c : ℤ) :
    Function.Injective (fun j : ℤ => c + 2 * ⌊θ * j⌋) := by
  intro i j h
  have h' : ⌊θ * i⌋ = ⌊θ * j⌋ := by
    have : c + 2 * ⌊θ * i⌋ = c + 2 * ⌊θ * j⌋ := h
    omega
  exact (floor_mul_strictMono hθ).injective h'

/-- **Fact A (calendar shift).** For `θ > 1`, `0 ≤ p ≤ ε`, `g ≥ 0` supported in `T`:
`∑_{j ∈ S} p j · g (c + 2⌊θ j⌋) ≤ ε · ∑_{s ∈ T} g s`. -/
theorem calendar_shift_le {θ ε : ℝ} (hθ : 1 < θ) {p g : ℤ → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hpε : ∀ j, p j ≤ ε) (hg0 : ∀ s, 0 ≤ g s) (S T : Finset ℤ)
    (hT : ∀ s, g s ≠ 0 → s ∈ T) (c : ℤ) :
    ∑ j ∈ S, p j * g (c + 2 * ⌊θ * j⌋) ≤ ε * ∑ s ∈ T, g s := by
  set f : ℤ → ℤ := fun j => c + 2 * ⌊θ * j⌋ with hf
  have hinj : Function.Injective f := calendar_injective hθ c
  have hε : 0 ≤ ε := le_trans (hp0 0) (hpε 0)
  have step1 : ∑ j ∈ S, p j * g (f j) ≤ ∑ j ∈ S, ε * g (f j) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hpε j) (hg0 _)
  have step2 : ∑ j ∈ S, g (f j) = ∑ s ∈ S.image f, g s :=
    (sum_image fun i _ j _ h => hinj h).symm
  have step3 : ∑ s ∈ S.image f, g s = ∑ s ∈ (S.image f).filter (· ∈ T), g s := by
    refine (sum_subset (filter_subset _ _) fun s hs hns => ?_).symm
    by_contra hne
    exact hns (mem_filter.mpr ⟨hs, hT s hne⟩)
  have step4 : ∑ s ∈ (S.image f).filter (· ∈ T), g s ≤ ∑ s ∈ T, g s :=
    sum_le_sum_of_subset_of_nonneg (fun s hs => (mem_filter.mp hs).2) fun s _ _ => hg0 s
  calc ∑ j ∈ S, p j * g (c + 2 * ⌊θ * j⌋) = ∑ j ∈ S, p j * g (f j) := rfl
    _ ≤ ∑ j ∈ S, ε * g (f j) := step1
    _ = ε * ∑ j ∈ S, g (f j) := by rw [mul_sum]
    _ ≤ ε * ∑ s ∈ T, g s := by
        rw [step2, step3]
        exact mul_le_mul_of_nonneg_left step4 hε

/-- **Fact A, finite-support form** (as in the draft): sums over the supports of `p` and `g`. -/
theorem calendar_shift_le_supp {θ ε : ℝ} (hθ : 1 < θ) {p g : ℤ → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hpε : ∀ j, p j ≤ ε) (hg0 : ∀ s, 0 ≤ g s) (hp : (Function.support p).Finite)
    (hg : (Function.support g).Finite) (c : ℤ) :
    ∑ j ∈ hp.toFinset, p j * g (c + 2 * ⌊θ * j⌋) ≤ ε * ∑ s ∈ hg.toFinset, g s :=
  calendar_shift_le hθ hp0 hpε hg0 hp.toFinset hg.toFinset
    (fun s hs => (Set.Finite.mem_toFinset hg).mpr hs) c

/-- **Fact B (convolution does not raise atoms).** If `p ≤ ε`, `r ≥ 0` and `∑_{e ∈ R} r e = 1`,
then `∑_{e ∈ R} p (n - e) · r e ≤ ε` for every `n`. -/
theorem conv_atom_le {ε : ℝ} {p r : ℤ → ℝ} (hpε : ∀ j, p j ≤ ε) (hr0 : ∀ e, 0 ≤ r e)
    (R : Finset ℤ) (hR : ∑ e ∈ R, r e = 1) (n : ℤ) :
    ∑ e ∈ R, p (n - e) * r e ≤ ε := by
  calc ∑ e ∈ R, p (n - e) * r e ≤ ∑ e ∈ R, ε * r e :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hpε _) (hr0 e)
    _ = ε := by rw [← mul_sum, hR, mul_one]

/-- **Fact B, finite-support form** (as in the draft). -/
theorem conv_atom_le_supp {ε : ℝ} {p r : ℤ → ℝ} (hpε : ∀ j, p j ≤ ε) (hr0 : ∀ e, 0 ≤ r e)
    (hr : (Function.support r).Finite) (hR : ∑ e ∈ hr.toFinset, r e = 1) (n : ℤ) :
    ∑ e ∈ hr.toFinset, p (n - e) * r e ≤ ε :=
  conv_atom_le hpε hr0 hr.toFinset hR n

end CollatzConjecture.CalendarShiftAtoms
