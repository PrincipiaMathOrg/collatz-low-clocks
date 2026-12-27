import Mathlib

/-!
# Adaptive selector: second-moment and count bounds over finitely many candidate windows

Finite form.  `Ω` is a finite sample space with nonnegative weights `p` (any finite measure; a
probability space when `∑ p = 1`), `T` a finite set of candidate windows, `S : T → Ω → E` the
window statistics in a normed group, and `τ : Ω → T` an *arbitrary* selector (no measurability
or stopping condition is needed in the finite setting).

* `selector_sq_le_sum`: `E‖S_τ‖² ≤ ∑_t E‖S_t‖²`.
* `selector_sq_le_card_mul_sup`: `E‖S_τ‖² ≤ |T| · sup_t E‖S_t‖²`, in the form
  `(∀ t, E‖S_t‖² ≤ M) → E‖S_τ‖² ≤ |T| M`.
* `selector_count_le_sum` / `selector_count_le_card_mul`: the same for tail masses
  `P(‖S_τ‖ ≥ λ) ≤ ∑_t P(‖S_t‖ ≥ λ) ≤ |T| sup_t P(‖S_t‖ ≥ λ)`.
* `selector_sq_sharp`: the factor `|T|` cannot be lowered: with `Ω = T`, uniform weights,
  `S_t = 1_{ω = t}` and `τ = id`, `E‖S_τ‖² = 1` while every `E‖S_t‖² = 1/|T|`.
The pointwise fact behind all of them is `‖f (τ ω) ω‖ ≤ ...` summed over the one selected index.
-/

namespace CollatzConjecture.AdaptiveSelectorMoment

open Finset

variable {Ω T E : Type*} [Fintype Ω] [Fintype T] [SeminormedAddCommGroup E]

omit [Fintype Ω] in
/-- Pointwise: a nonnegative family evaluated at one selected index is at most its sum. -/
theorem sel_le_sum (f : T → Ω → ℝ) (hf : ∀ t ω, 0 ≤ f t ω) (τ : Ω → T) (ω : Ω) :
    f (τ ω) ω ≤ ∑ t, f t ω :=
  single_le_sum (fun t _ => hf t ω) (mem_univ (τ ω))

/-- General selector bound for any nonnegative functional `f t ω`. -/
theorem selector_le_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (f : T → Ω → ℝ)
    (hf : ∀ t ω, 0 ≤ f t ω) (τ : Ω → T) :
    ∑ ω, p ω * f (τ ω) ω ≤ ∑ t, ∑ ω, p ω * f t ω := by
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sel_le_sum f hf τ ω) (hp ω)

theorem selector_le_card_mul (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (f : T → Ω → ℝ)
    (hf : ∀ t ω, 0 ≤ f t ω) (τ : Ω → T) {M : ℝ} (hM : ∀ t, ∑ ω, p ω * f t ω ≤ M) :
    ∑ ω, p ω * f (τ ω) ω ≤ Fintype.card T * M := by
  calc ∑ ω, p ω * f (τ ω) ω ≤ ∑ t, ∑ ω, p ω * f t ω := selector_le_sum p hp f hf τ
    _ ≤ ∑ _t : T, M := sum_le_sum fun t _ => hM t
    _ = Fintype.card T * M := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- Second moment of the selected window: `E‖S_τ‖² ≤ ∑_t E‖S_t‖²`. -/
theorem selector_sq_le_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (S : T → Ω → E) (τ : Ω → T) :
    ∑ ω, p ω * ‖S (τ ω) ω‖ ^ 2 ≤ ∑ t, ∑ ω, p ω * ‖S t ω‖ ^ 2 :=
  selector_le_sum p hp (fun t ω => ‖S t ω‖ ^ 2) (fun _ _ => by positivity) τ

/-- `E‖S_τ‖² ≤ |T| · sup_t E‖S_t‖²`. -/
theorem selector_sq_le_card_mul_sup (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (S : T → Ω → E)
    (τ : Ω → T) {M : ℝ} (hM : ∀ t, ∑ ω, p ω * ‖S t ω‖ ^ 2 ≤ M) :
    ∑ ω, p ω * ‖S (τ ω) ω‖ ^ 2 ≤ Fintype.card T * M :=
  selector_le_card_mul p hp (fun t ω => ‖S t ω‖ ^ 2) (fun _ _ => by positivity) τ hM

open Classical in
/-- Count version: `P(‖S_τ‖ ≥ λ) ≤ ∑_t P(‖S_t‖ ≥ λ)`. -/
theorem selector_count_le_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (S : T → Ω → E)
    (τ : Ω → T) (lam : ℝ) :
    ∑ ω, p ω * (if lam ≤ ‖S (τ ω) ω‖ then 1 else 0) ≤
      ∑ t, ∑ ω, p ω * (if lam ≤ ‖S t ω‖ then 1 else 0) :=
  selector_le_sum p hp (fun t ω => if lam ≤ ‖S t ω‖ then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) τ

open Classical in
theorem selector_count_le_card_mul (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (S : T → Ω → E)
    (τ : Ω → T) (lam : ℝ) {M : ℝ}
    (hM : ∀ t, ∑ ω, p ω * (if lam ≤ ‖S t ω‖ then 1 else 0) ≤ M) :
    ∑ ω, p ω * (if lam ≤ ‖S (τ ω) ω‖ then 1 else 0) ≤ Fintype.card T * M :=
  selector_le_card_mul p hp (fun t ω => if lam ≤ ‖S t ω‖ then 1 else 0)
    (fun _ _ => by split_ifs <;> norm_num) τ hM

open Classical in
/-- Sharpness of the factor `|T|`: indicator windows on `Ω = T` with uniform weights. -/
theorem selector_sq_sharp [Nonempty T] :
    let p : T → ℝ := fun _ => 1 / Fintype.card T
    let S : T → T → ℝ := fun t ω => if ω = t then 1 else 0
    (∑ ω, p ω * ‖S ω ω‖ ^ 2 = 1) ∧ ∀ t, ∑ ω, p ω * ‖S t ω‖ ^ 2 = 1 / Fintype.card T := by
  intro p S
  have hc : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · simp only [p, S, ↓reduceIte, norm_one, one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · intro t
    simp only [p, S]
    rw [sum_eq_single t]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ t) h

end CollatzConjecture.AdaptiveSelectorMoment
