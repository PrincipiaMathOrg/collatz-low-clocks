import Mathlib
import Collatz.Ledger.InfiniteCoefficientStopping

/-! # The real shadow of a shortcut orbit (least-real §1, real/infinite-horizon form)

For a start `n` let `x t = T^t n` (shortcut map `T`), and `w t = 2^t / 3^{a_t} = 2^{-S_t}`, where
`a_t` is the number of odd steps before time `t`. The Bernstein partial sum is
`P t = Σ_{k<t, x_k odd} w k / 3 = Σ_{j<a_t} 2^{d_j}/3^{j+1}`.

* `u_eq`: `w t * x t = n + P t` (affine form, exact, every start).
* `shadow_succ`, `add_shadow`: for **any** real constant `r₀`, `shadow r₀ t = (r₀ - P t)/w t` is a
  real orbit of the `3r-1` map driven by the parity letters of `x` (`(3r-1)/2` at odd steps, `r/2`
  at even steps) and `x t + shadow r₀ t = 2^{S_t} (n + r₀)`.
  This is the rational/real, arbitrary-constant form; kelvinleung's `PositiveShadowLift.sum` is
  the natural-number form with `n + s = 2^p w`.
* `shadow_tsum_eq`, `shadow_nonneg`, `third_le_shadow`: with `r₀ = Σ' term` (the real sum of the
  series whose 2-adic sum is `-n`), the shadow at time `t` is the tail sum, nonnegative, `≥ 1/3`
  at odd steps.
* `exists_nonneg_shadow_iff`: a nonnegative shadow orbit exists iff the series converges, and the
  real sum is the least admissible constant (`tsum_le_of_nonneg_shadow`).
* `u_succ`, `u_le_exp`, `tsum_le_exp` (gap principle): `u (t+1) = u t (1 + [odd]/(3 x_t))`, hence
  `r₀ ≤ n (exp (Σ 1/(3x)) - 1)`.
* Divergence criterion (`unbounded_iff_summable_term`, `unbounded_iff_exists_nonneg_shadow`,
  `unbounded_iff_summable_recip`): for `0 < n`,
  `n diverges ⇔ the real shadow series converges ⇔ a nonnegative shadow orbit exists ⇔ Σ 1/x < ∞`.
  (⇒) is anton's `summable_shortcutReciprocals_of_unbounded`; (⇐) because a bounded orbit is
  eventually periodic and each lap multiplies `u` by a fixed factor `> 1`.
-/

namespace CollatzConjecture.RealShadow

open Function Finset

variable (n : ℕ)

/-- The orbit as reals. -/
noncomputable def x (t : ℕ) : ℝ := (shortcutStep^[t] n : ℝ)

/-- `w t = 2^t / 3^{a_t}`. -/
noncomputable def w : ℕ → ℝ
  | 0 => 1
  | t + 1 => w t * (if Even (shortcutStep^[t] n) then 2 else 2 / 3)

/-- The term of the Bernstein series at time `t`: `2^{d_j}/3^{j+1}` at the `j`-th odd step. -/
noncomputable def term (t : ℕ) : ℝ := if Even (shortcutStep^[t] n) then 0 else w n t / 3

/-- Partial sum `P t`. -/
noncomputable def P (t : ℕ) : ℝ := ∑ k ∈ range t, term n k

/-- The shadow orbit with constant `r₀`. -/
noncomputable def shadow (r₀ : ℝ) (t : ℕ) : ℝ := (r₀ - P n t) / w n t

/-- `u t = 2^{-S_t} x_t`. -/
noncomputable def u (t : ℕ) : ℝ := w n t * x n t

theorem w_pos (t : ℕ) : 0 < w n t := by
  induction t with
  | zero => simp [w]
  | succ t ih => rw [w]; split_ifs <;> positivity

theorem term_nonneg (t : ℕ) : 0 ≤ term n t := by
  unfold term; split_ifs
  · exact le_rfl
  · exact div_nonneg (w_pos n t).le (by norm_num)

theorem P_succ (t : ℕ) : P n (t + 1) = P n t + term n t := by
  simp [P, sum_range_succ]

theorem P_mono : Monotone (P n) :=
  monotone_nat_of_le_succ fun t => by rw [P_succ]; linarith [term_nonneg n t]

private theorem x_succ_even {t : ℕ} (h : Even (shortcutStep^[t] n)) :
    x n (t + 1) = x n t / 2 := by
  unfold x
  rw [iterate_succ_apply', shortcutStep, if_pos h]
  obtain ⟨k, hk⟩ := h
  rw [hk, show k + k = 2 * k by ring, Nat.mul_div_cancel_left k (by norm_num)]
  push_cast; ring

private theorem x_succ_odd {t : ℕ} (h : ¬Even (shortcutStep^[t] n)) :
    x n (t + 1) = (3 * x n t + 1) / 2 := by
  unfold x
  rw [iterate_succ_apply', shortcutStep, if_neg h]
  rw [Nat.not_even_iff_odd] at h
  obtain ⟨k, hk⟩ := h
  rw [hk, show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]
  push_cast; ring

/-- Affine form: `2^{-S_t} x_t = n + P_t`. -/
theorem u_eq (t : ℕ) : u n t = n + P n t := by
  induction t with
  | zero => simp [u, w, x, P]
  | succ t ih =>
    rw [P_succ, ← add_assoc, ← ih]
    unfold u term
    by_cases h : Even (shortcutStep^[t] n)
    · rw [x_succ_even n h, w, if_pos h, if_pos h]; ring
    · rw [x_succ_odd n h, w, if_neg h, if_neg h]; ring

/-- The shadow is driven by the same parity letter: `(3r-1)/2` at odd steps, `r/2` at even. -/
theorem shadow_succ (r₀ : ℝ) (t : ℕ) :
    shadow n r₀ (t + 1) =
      if Even (shortcutStep^[t] n) then shadow n r₀ t / 2 else (3 * shadow n r₀ t - 1) / 2 := by
  have hw := (w_pos n t).ne'
  unfold shadow
  rw [P_succ, w]
  unfold term
  split_ifs <;> field_simp <;> ring

/-- The shadow identity `x_t + r_t = 2^{S_t} (x_0 + r_0)`, for every constant `r₀`. -/
theorem add_shadow (r₀ : ℝ) (t : ℕ) : x n t + shadow n r₀ t = (n + r₀) / w n t := by
  have hw := (w_pos n t).ne'
  have h := u_eq n t
  unfold u at h
  unfold shadow
  field_simp
  linarith

/-- With the real sum as constant, the shadow is the (rescaled) tail of the series. -/
theorem shadow_tsum_eq (hs : Summable (term n)) (t : ℕ) :
    shadow n (∑' k, term n k) t = (∑' k, term n (k + t)) / w n t := by
  unfold shadow P
  rw [← hs.sum_add_tsum_nat_add t, add_sub_cancel_left]

theorem shadow_nonneg (hs : Summable (term n)) (t : ℕ) : 0 ≤ shadow n (∑' k, term n k) t := by
  rw [shadow_tsum_eq n hs]
  exact div_nonneg (tsum_nonneg fun k => term_nonneg n _) (w_pos n t).le

/-- At odd steps the real shadow is at least `1/3`. -/
theorem third_le_shadow (hs : Summable (term n)) {t : ℕ} (h : ¬Even (shortcutStep^[t] n)) :
    1 / 3 ≤ shadow n (∑' k, term n k) t := by
  rw [shadow_tsum_eq n hs, le_div_iff₀ (w_pos n t)]
  have h1 : term n (0 + t) ≤ ∑' k, term n (k + t) :=
    (hs.comp_injective (add_left_injective t)).le_tsum 0 fun k _ => term_nonneg n _
  rw [zero_add] at h1
  have ht : term n t = w n t / 3 := by simp [term, h]
  linarith

/-- Any constant giving a nonnegative shadow orbit bounds the series. -/
theorem summable_of_nonneg_shadow {r₀ : ℝ} (h : ∀ t, 0 ≤ shadow n r₀ t) : Summable (term n) :=
  summable_of_sum_range_le (term_nonneg n) fun t => by
    have := h t
    unfold shadow at this
    have := (div_nonneg_iff.mp this).resolve_right (fun h' => by linarith [w_pos n t, h'.2])
    unfold P at this; linarith [this.1]

/-- The real sum is the least constant giving a nonnegative shadow orbit. -/
theorem tsum_le_of_nonneg_shadow {r₀ : ℝ} (h : ∀ t, 0 ≤ shadow n r₀ t) :
    ∑' k, term n k ≤ r₀ := by
  refine (summable_of_nonneg_shadow n h).tsum_le_of_sum_range_le fun t => ?_
  have := h t
  unfold shadow at this
  have := (div_nonneg_iff.mp this).resolve_right (fun h' => by linarith [w_pos n t, h'.2])
  unfold P at this; linarith [this.1]

theorem exists_nonneg_shadow_iff : (∃ r₀, ∀ t, 0 ≤ shadow n r₀ t) ↔ Summable (term n) :=
  ⟨fun ⟨_, h⟩ => summable_of_nonneg_shadow n h, fun hs => ⟨_, shadow_nonneg n hs⟩⟩

/-! ## Multiplicative form and the gap principle -/

theorem iterate_pos (hn : 0 < n) (t : ℕ) : 0 < shortcutStep^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [iterate_succ_apply', shortcutStep]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h; omega
    · omega

theorem x_pos (hn : 0 < n) (t : ℕ) : 0 < x n t := by
  unfold x; exact_mod_cast iterate_pos n hn t

theorem u_succ (hn : 0 < n) (t : ℕ) :
    u n (t + 1) = u n t * (if Even (shortcutStep^[t] n) then 1 else 1 + 1 / (3 * x n t)) := by
  have hx := (x_pos n hn t).ne'
  rw [u_eq, u_eq, P_succ]
  unfold term
  split_ifs
  · ring
  · have h := u_eq n t; unfold u at h; field_simp; linear_combination h

theorem u_le_exp (hn : 0 < n) (t : ℕ) :
    u n t ≤ n * Real.exp (∑ k ∈ range t, 1 / (3 * x n k)) := by
  induction t with
  | zero => simp [u, w, x]
  | succ t ih =>
    rw [u_succ n hn, sum_range_succ, Real.exp_add, ← mul_assoc]
    have hu : 0 ≤ u n t := by unfold u; exact mul_nonneg (w_pos n t).le (x_pos n hn t).le
    have hf : (if Even (shortcutStep^[t] n) then (1 : ℝ) else 1 + 1 / (3 * x n t)) ≤
        Real.exp (1 / (3 * x n t)) := by
      split_ifs
      · exact Real.one_le_exp (by have := x_pos n hn t; positivity)
      · linarith [Real.add_one_le_exp (1 / (3 * x n t))]
    have hx := x_pos n hn t
    exact mul_le_mul ih hf (by split_ifs <;> positivity) (by positivity)

/-- Gap principle: if `Σ 1/x < ∞` the real shadow series converges, with
`r₀ ≤ n (exp (Σ 1/(3x)) - 1)`. -/
theorem summable_term_of_recip (hn : 0 < n) (hr : Summable fun k => 1 / x n k) :
    Summable (term n) := by
  have hr3 : Summable fun k => 1 / (3 * x n k) := by
    refine (hr.mul_left (1 / 3)).congr fun k => ?_
    rw [one_div_mul_one_div]
  refine summable_of_sum_range_le (c := n * (Real.exp (∑' k, 1 / (3 * x n k)) - 1))
    (term_nonneg n) fun t => ?_
  have h1 := u_le_exp n hn t
  have h2 : ∑ k ∈ range t, 1 / (3 * x n k) ≤ ∑' k, 1 / (3 * x n k) :=
    hr3.sum_le_tsum _ fun k _ => by have := x_pos n hn k; positivity
  have h3 := Real.exp_le_exp.mpr h2
  rw [u_eq] at h1
  unfold P at h1
  have : (n : ℝ) * Real.exp (∑ k ∈ range t, 1 / (3 * x n k)) ≤
      n * Real.exp (∑' k, 1 / (3 * x n k)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

theorem tsum_le_exp (hn : 0 < n) (hr : Summable fun k => 1 / x n k) :
    ∑' k, term n k ≤ n * (Real.exp (∑' k, 1 / (3 * x n k)) - 1) := by
  have hr3 : Summable fun k => 1 / (3 * x n k) := by
    refine (hr.mul_left (1 / 3)).congr fun k => ?_
    rw [one_div_mul_one_div]
  refine (summable_term_of_recip n hn hr).tsum_le_of_sum_range_le fun t => ?_
  have h1 := u_le_exp n hn t
  have h2 : ∑ k ∈ range t, 1 / (3 * x n k) ≤ ∑' k, 1 / (3 * x n k) :=
    hr3.sum_le_tsum _ fun k _ => by have := x_pos n hn k; positivity
  have h3 := Real.exp_le_exp.mpr h2
  rw [u_eq] at h1
  unfold P at h1
  have : (n : ℝ) * Real.exp (∑ k ∈ range t, 1 / (3 * x n k)) ≤
      n * Real.exp (∑' k, 1 / (3 * x n k)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith

/-! ## Divergence criterion -/

/-- One lap of a periodic stretch multiplies `w` by a fixed factor. -/
private theorem w_shift {s L : ℕ} (hp : shortcutStep^[s + L] n = shortcutStep^[s] n) (j : ℕ) :
    w n (s + L + j) * w n s = w n (s + j) * w n (s + L) := by
  have hx : ∀ j, shortcutStep^[s + L + j] n = shortcutStep^[s + j] n := fun j => by
    rw [add_comm (s + L) j, iterate_add_apply, hp, ← iterate_add_apply, add_comm]
  induction j with
  | zero => simp only [add_zero]; ring
  | succ j ih =>
    rw [← add_assoc, ← add_assoc, w, w, hx j]
    calc _ = (w n (s + L + j) * w n s) * (if Even (shortcutStep^[s + j] n) then 2 else 2 / 3) :=
          by ring
      _ = _ := by rw [ih]; ring

private theorem u_lap {s L : ℕ} (hp : shortcutStep^[s + L] n = shortcutStep^[s] n) (k : ℕ) :
    u n (s + k * L) = u n s * (w n (s + L) / w n s) ^ k := by
  have hx : ∀ k, shortcutStep^[s + k * L] n = shortcutStep^[s] n := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show s + (k + 1) * L = s + L + k * L by ring, add_comm (s + L), iterate_add_apply, hp,
        ← iterate_add_apply, add_comm, ih]
  have hw : ∀ k, w n (s + k * L) = w n s * (w n (s + L) / w n s) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := w_shift n hp (k * L)
      have hws := (w_pos n s).ne'
      rw [show s + (k + 1) * L = s + L + k * L by ring, pow_succ, ← mul_assoc, ← ih]
      field_simp
      linear_combination h
  unfold u x
  rw [hw k, hx k]; ring

/-- A bounded shortcut orbit forces the real shadow series to diverge. -/
theorem not_summable_of_bounded (hn : 0 < n) {B : ℕ} (hB : ∀ t, shortcutStep^[t] n ≤ B) :
    ¬Summable (term n) := by
  intro hs
  -- pigeonhole: two equal values
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i < j ∧ shortcutStep^[i] n = shortcutStep^[j] n := by
    by_contra! H
    have hinj : Injective fun t : Fin (B + 2) => (⟨shortcutStep^[t] n, Nat.lt_succ_of_le (hB t)⟩ :
        Fin (B + 1)) := by
      intro a b hab
      simp only [Fin.mk.injEq] at hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (H _ _ h)
      · exact h
      · exact absurd hab.symm (H _ _ h)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  set s := i
  set L := j - i with hL
  have hp : shortcutStep^[s + L] n = shortcutStep^[s] n := by
    rw [show s + L = j by omega]; exact heq.symm
  have hLpos : 0 < L := by omega
  -- the factor exceeds one
  have hρ : 1 < w n (s + L) / w n s := by
    rw [one_lt_div (w_pos n s)]
    have hlt : u n s < u n (s + L) := by
      by_cases hodd : ∃ m < L, ¬Even (shortcutStep^[s + m] n)
      · obtain ⟨m, hm, ho⟩ := hodd
        have hmono : ∀ a b, a ≤ b → u n a ≤ u n b := fun a b hab => by
          rw [u_eq, u_eq]; linarith [P_mono n hab]
        have hstep : u n (s + m) < u n (s + m + 1) := by
          rw [u_eq, u_eq, P_succ]
          unfold term; rw [if_neg ho]; linarith [w_pos n (s + m)]
        calc u n s ≤ u n (s + m) := hmono _ _ (by omega)
          _ < u n (s + m + 1) := hstep
          _ ≤ u n (s + L) := hmono _ _ (by omega)
      · push Not at hodd
        exfalso
        have hhalf : ∀ m ≤ L, shortcutStep^[s + m] n * 2 ^ m = shortcutStep^[s] n := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            have he := hodd m (by omega)
            rw [← add_assoc, iterate_succ_apply', shortcutStep, if_pos he, pow_succ]
            obtain ⟨k, hk⟩ := he
            rw [← ih (by omega), hk, show (k + k) / 2 = k by omega]; ring
        have h1 := hhalf L le_rfl
        rw [hp] at h1
        have hpos := iterate_pos n hn s
        have : 2 ≤ 2 ^ L := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLpos
        nlinarith
    unfold u x at hlt
    rw [hp] at hlt
    exact lt_of_mul_lt_mul_right hlt (by have := iterate_pos n hn s; positivity)
  -- u is bounded by n + tsum
  have hbd : ∀ t, u n t ≤ n + ∑' k, term n k := fun t => by
    rw [u_eq]; unfold P
    linarith [hs.sum_le_tsum (range t) fun k _ => term_nonneg n k]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n + ∑' k, term n k) / u n s) hρ
  have hus : 0 < u n s := by unfold u; exact mul_pos (w_pos n s) (x_pos n hn s)
  have := hbd (s + k * L)
  rw [u_lap n hp, mul_comm] at this
  rw [div_lt_iff₀ hus] at hk
  linarith

private theorem shortcut_bounded_of_hasBoundedOrbit {n : ℕ} (h : HasBoundedOrbit n) :
    ∃ B, ∀ t, shortcutStep^[t] n ≤ B := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun t => by obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n; rw [← hi]; exact hB i⟩

theorem unbounded_of_summable_term (hn : 0 < n) (hs : Summable (term n)) : HasUnboundedOrbit n := by
  rw [hasUnboundedOrbit_iff_not_hasBoundedOrbit]
  intro hb
  obtain ⟨B, hB⟩ := shortcut_bounded_of_hasBoundedOrbit hb
  exact not_summable_of_bounded n hn hB hs

/-- **Divergence criterion.** `n` diverges iff the real shadow series `Σ 2^{d_j}/3^{j+1}`
converges. -/
theorem unbounded_iff_summable_term (hn : 0 < n) : HasUnboundedOrbit n ↔ Summable (term n) :=
  ⟨fun hu => summable_term_of_recip n hn (by
      simpa [x] using summable_shortcutReciprocals_of_unbounded hn hu),
    unbounded_of_summable_term n hn⟩

/-- `n` diverges iff some real orbit of the `3r-1` map driven by `n`'s parity word stays
nonnegative. -/
theorem unbounded_iff_exists_nonneg_shadow (hn : 0 < n) :
    HasUnboundedOrbit n ↔ ∃ r₀, ∀ t, 0 ≤ shadow n r₀ t := by
  rw [exists_nonneg_shadow_iff, unbounded_iff_summable_term n hn]

/-- `n` diverges iff `Σ 1/x_t < ∞` (anton's direction plus its converse). -/
theorem unbounded_iff_summable_recip (hn : 0 < n) :
    HasUnboundedOrbit n ↔ Summable fun t => 1 / x n t :=
  ⟨fun hu => by simpa [x] using summable_shortcutReciprocals_of_unbounded hn hu,
    fun hr => unbounded_of_summable_term n hn (summable_term_of_recip n hn hr)⟩


end CollatzConjecture.RealShadow
