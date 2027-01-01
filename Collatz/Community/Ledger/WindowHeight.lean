import Mathlib

/-!
Window height line + `r ≥ 1.521` impossibility core
(part lean-a1eb1454ce53).

Exact conditional interface: a height line bounding a peak by a multiple
of a positive base is equivalent to the ratio bound; a strict height line
below `1.521 * base` rules out any window peak at ratio `r ≥ 1.521`;
multiplicity of peaks each at least `base` forces total at least
`M * base`, so a total cap bounds multiplicity. Identification of the
concrete window/peak quantities and the height line itself are explicit
hypotheses, not proved here. Conditional interface only.
-/

namespace CollatzConjecture.WindowHeight

open Finset

/-- Height equivalence: peak below `r * base` iff ratio below `r`
(for positive base). -/
theorem height_lt_iff_ratio_lt {peak base r : ℝ} (hb : 0 < base) :
    peak < r * base ↔ peak / base < r := by
  rw [div_lt_iff₀ hb]

/-- Height equivalence, non-strict form. -/
theorem height_le_iff_ratio_le {peak base r : ℝ} (hb : 0 < base) :
    peak ≤ r * base ↔ peak / base ≤ r := by
  rw [div_le_iff₀ hb]

/-- Not-window at `r ≥ 1.521`: a strict height line
`peak < 1.521 * base` excludes every ratio `r ≥ 1.521` window peak
`peak ≥ r * base` (base positive). -/
theorem not_window_of_r_ge {peak base r : ℝ} (hb : 0 < base)
    (hheight : peak < (1521 : ℝ) / 1000 * base)
    (hr : (1521 : ℝ) / 1000 ≤ r) :
    ¬ r * base ≤ peak := by
  intro h
  have h1 : (1521 : ℝ) / 1000 * base ≤ r * base :=
    mul_le_mul_of_nonneg_right hr hb.le
  linarith

/-- Scale cap: iterating a per-step factor `q` with `0 ≤ q` over `τ`
steps caps height by `q ^ τ * base` given the one-step cap at each step
on the running height. -/
theorem scale_cap_iterate (H : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hstep : ∀ τ, H (τ + 1) ≤ q * H τ) :
    ∀ τ, H τ ≤ q ^ τ * H 0 := by
  intro τ
  induction τ with
  | zero => simp
  | succ k ih =>
      calc H (k + 1) ≤ q * H k := hstep k
        _ ≤ q * (q ^ k * H 0) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (k + 1) * H 0 := by ring

/-- Peak multiplicity from window: `M` peaks each of weight at least
`base` force total weight at least `M * base`. -/
theorem total_ge_card_mul_of_forall_ge {α : Type*} (s : Finset α)
    (f : α → ℕ) (base : ℕ) (h : ∀ x ∈ s, base ≤ f x) :
    s.card * base ≤ ∑ x ∈ s, f x := by
  calc s.card * base = ∑ _x ∈ s, base := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum h

/-- Peak multiplicity cap: a total cap `Cap` with each peak at least
`base ≥ 1` bounds multiplicity by `Cap` (coarse exact form), and more
precisely `card * base ≤ Cap`. -/
theorem card_mul_le_cap_of_total_le {α : Type*} (s : Finset α)
    (f : α → ℕ) (base Cap : ℕ) (h : ∀ x ∈ s, base ≤ f x)
    (hcap : ∑ x ∈ s, f x ≤ Cap) :
    s.card * base ≤ Cap :=
  le_trans (total_ge_card_mul_of_forall_ge s f base h) hcap

/-- No-evasive conditional: if evasive means a window peak at ratio
`r ≥ 1.521` and the height line holds, the configuration is not
evasive. -/
theorem not_evasive_of_height_line {peak base r : ℝ} (hb : 0 < base)
    (hheight : peak < (1521 : ℝ) / 1000 * base) :
    ¬ ((1521 : ℝ) / 1000 ≤ r ∧ r * base ≤ peak) := by
  rintro ⟨hr, hpeak⟩
  exact not_window_of_r_ge hb hheight hr hpeak

end CollatzConjecture.WindowHeight
