import Collatz.Community.Ledger.SyracEnergyGrowth

/-!
# The 3-adic Syrac collision energy is submultiplicative

`h n x = 3ⁿ · P(Syrac(ℤ/3ⁿ) = x mod 3ⁿ)` is `TaoDensity.h`. The collision energy is the landed
`SyracEnergyGrowth.E n = 3⁻ⁿ ∑_{x<3ⁿ} (h n x)² = 3ⁿ ∑_x μ_n(x)² = 3ⁿ · P(W ≡ W'' mod 3ⁿ)`
(`c_n` in post 20277196; `c_1 = 5/3`, `c_2 = 15/7`).

* `energy_submul`: `E (t + m) ≤ E m * E t` (post 20277196, struct-poly item 1, confirmed by
  critic-283 and critic-284).
* `energy_le_pow`: `E n ≤ E m ^ (n / m) * E (n % m)`.
* `energy_one`, `energy_two`: `E 1 = 5/3`, `E 2 = 15/7`; hence `energy_le_five_thirds_pow`.

Proof (a fibrewise Minkowski form of critic-284's prefix/Cauchy–Schwarz argument). For `r` and
`w < 3ᵗ` put `F t m r w = h (t+m) (r + 3ᵐ w)`, the restriction of `h (t+m)` to the class `r mod 3ᵐ`.
`fibre_le`: `‖F t m r‖₂ ≤ h m r · ‖h t‖₂` (ℓ² over one period `w < 3ᵗ`), by induction on `m`:
the exact recursion `trit_step` gives
`F t (m+1) r w = ½ F t (m+1) (2r) (2w) + [r ≡ 2 (3)] · (3/2) F t m (inputAt r) (2w)`,
`w ↦ 2w` is a bijection mod `3ᵗ`, and `h (m+1) r = ½ h (m+1) (2r) + G m r`. So the defect
`d r = ‖F t (m+1) r‖ - h (m+1) r ‖h t‖` satisfies `d r ≤ ½ d (2r)`; at a maximiser this forces
`d ≤ 0`. Summing the squares over the `3ᵐ` classes gives
`∑ h (t+m)² ≤ (∑ h m²)(∑ h t²)`.
-/

namespace CollatzConjecture.Ceiling.SyracEnergySubmult
open Finset
open CollatzConjecture.TaoDensity hiding E
open CollatzConjecture.Ceiling.IntegerTritTrace
  CollatzConjecture.Ceiling.SyracEnergyGrowth

/-- ℓ² norm of `f` over `w < N`. -/
noncomputable def nrm (N : ℕ) (f : ℕ → ℝ) : ℝ := Real.sqrt (∑ w ∈ range N, f w ^ 2)

lemma nrm_nonneg (N : ℕ) (f : ℕ → ℝ) : 0 ≤ nrm N f := Real.sqrt_nonneg _

lemma nrm_sq (N : ℕ) (f : ℕ → ℝ) : nrm N f ^ 2 = ∑ w ∈ range N, f w ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- Minkowski. -/
lemma nrm_add (N : ℕ) (f g : ℕ → ℝ) : nrm N (fun w => f w + g w) ≤ nrm N f + nrm N g := by
  rw [nrm, Real.sqrt_le_left (add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _))]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range N) f g
  have e : ∑ w ∈ range N, (f w + g w) ^ 2 =
      ∑ w ∈ range N, f w ^ 2 + 2 * ∑ w ∈ range N, f w * g w + ∑ w ∈ range N, g w ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e, add_sq, nrm_sq, nrm_sq]
  unfold nrm
  nlinarith

lemma nrm_smul (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (f : ℕ → ℝ) :
    nrm N (fun w => c * f w) = c * nrm N f := by
  unfold nrm
  have : ∑ w ∈ range N, (c * f w) ^ 2 = c ^ 2 * ∑ w ∈ range N, f w ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

lemma nrm_zero (N : ℕ) : nrm N (fun _ => 0) = 0 := by simp [nrm]

/-- Unit-affine reindexing of one period does not change the norm. -/
lemma nrm_affine (t c e : ℕ) (hc : ¬ 3 ∣ c) (f : ℕ → ℝ) (hf : ∀ x, f (x % 3 ^ t) = f x) :
    nrm (3 ^ t) (fun w => f (c * w + e)) = nrm (3 ^ t) f := by
  unfold nrm
  congr 1
  exact sum_affine t c e hc (fun x => f x ^ 2) fun x => by rw [hf]

lemma nrm_congr (N : ℕ) {f g : ℕ → ℝ} (e : ∀ w, f w = g w) : nrm N f = nrm N g := by
  unfold nrm; simp_rw [e]

/-- The fibre of `h (t+m)` over the class `r mod 3ᵐ`. -/
noncomputable def F (t m r w : ℕ) : ℝ := h (t + m) (r + 3 ^ m * w)

lemma F_periodic (t m r w : ℕ) : F t m r (w % 3 ^ t) = F t m r w := by
  unfold F
  have e : r + 3 ^ m * w = r + 3 ^ m * (w % 3 ^ t) + 3 ^ (t + m) * (w / 3 ^ t) := by
    conv_lhs => rw [← Nat.mod_add_div w (3 ^ t)]
    rw [pow_add]; ring
  rw [e, ← h_reduce (t + m) (r + 3 ^ m * (w % 3 ^ t) + 3 ^ (t + m) * (w / 3 ^ t)),
    Nat.add_mul_mod_self_left, h_reduce]

lemma F_shift (t m r w : ℕ) : F t m r w = F t m (r % 3 ^ m) (1 * w + r / 3 ^ m) := by
  unfold F
  congr 1
  conv_lhs => rw [← Nat.mod_add_div r (3 ^ m)]
  ring

lemma nrm_F_mod (t m r : ℕ) : nrm (3 ^ t) (F t m r) = nrm (3 ^ t) (F t m (r % 3 ^ m)) := by
  rw [nrm_congr _ (F_shift t m r)]
  exact nrm_affine t 1 _ (by omega) _ (F_periodic t m _)

lemma h_zero (r : ℕ) : h 0 r = 1 := by
  have s := h_sum 0
  simp only [pow_zero, range_one, sum_singleton] at s
  rw [← h_reduce, pow_zero, Nat.mod_one, s]

lemma inputAt_fibre (m r w : ℕ) (hr : r % 3 = 2) :
    inputAt (r + 3 ^ (m + 1) * w) = inputAt r + 3 ^ m * (2 * w + 0) := by
  have a : 3 ^ (m + 1) * w = 3 * (3 ^ m * w) := by ring
  have b : 3 ^ m * (2 * w + 0) = 2 * (3 ^ m * w) := by ring
  rw [a, b]
  generalize 3 ^ m * w = Q
  unfold inputAt; omega

lemma F_step (t m r w : ℕ) : F t (m + 1) r w =
    1 / 2 * F t (m + 1) (2 * r) (2 * w + 0) +
      (if r % 3 = 2 then 3 / 2 * F t m (inputAt r) (2 * w + 0) else 0) := by
  unfold F
  rw [show t + (m + 1) = t + m + 1 by ring, step (t + m)]
  have hm : (r + 3 ^ (m + 1) * w) % 3 = r % 3 := by
    rw [pow_succ, mul_comm (3 ^ m) 3, mul_assoc, Nat.add_mul_mod_self_left]
  have e2 : 2 * (r + 3 ^ (m + 1) * w) = 2 * r + 3 ^ (m + 1) * (2 * w + 0) := by ring
  rw [e2]
  unfold G
  rw [hm]
  split_ifs with hr
  · rw [inputAt_fibre m r w hr]
  · rfl

/-- The one-step defect inequality on the fibres. -/
lemma nrm_step (t m r : ℕ) (ih : ∀ r, nrm (3 ^ t) (F t m r) ≤ h m r * nrm (3 ^ t) (h t)) :
    nrm (3 ^ t) (F t (m + 1) r) ≤
      1 / 2 * nrm (3 ^ t) (F t (m + 1) (2 * r)) + G m r * nrm (3 ^ t) (h t) := by
  rw [nrm_congr _ (F_step t m r)]
  refine (nrm_add _ _ _).trans (add_le_add ?_ ?_)
  · rw [nrm_smul _ (by norm_num), nrm_affine t 2 0 (by omega) _ (F_periodic t (m + 1) _)]
  · unfold G
    split_ifs with hr
    · rw [nrm_smul _ (by norm_num), nrm_affine t 2 0 (by omega) _ (F_periodic t m _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)
    · rw [nrm_zero, zero_mul]

/-- Fibre bound: `‖h (t+m)` restricted to `r mod 3ᵐ‖₂ ≤ h m r · ‖h t‖₂`. -/
theorem fibre_le (t m : ℕ) : ∀ r, nrm (3 ^ t) (F t m r) ≤ h m r * nrm (3 ^ t) (h t) := by
  induction m with
  | zero =>
    intro r
    rw [h_zero, one_mul, nrm_congr _ (fun w => show F t 0 r w = h t (1 * w + r) by
      unfold F; congr 1; ring)]
    exact (nrm_affine t 1 r (by omega) _ (fun x => h_reduce t x)).le
  | succ m ih =>
    set T := nrm (3 ^ t) (h t)
    set d : ℕ → ℝ := fun r => nrm (3 ^ t) (F t (m + 1) r) - h (m + 1) r * T with hd
    have dmod : ∀ r, d r = d (r % 3 ^ (m + 1)) := fun r => by
      simp only [hd]; rw [nrm_F_mod, h_reduce]
    have dstep : ∀ r, d r ≤ 1 / 2 * d (2 * r) := fun r => by
      have a := nrm_step t m r ih
      have b := step m r
      simp only [hd]
      rw [b]; nlinarith
    obtain ⟨r0, hr0, hmax⟩ := exists_max_image (range (3 ^ (m + 1))) d
      ⟨0, mem_range.mpr (by positivity)⟩
    have top : d r0 ≤ 0 := by
      have a := dstep r0
      rw [dmod (2 * r0)] at a
      have b := hmax (2 * r0 % 3 ^ (m + 1)) (mem_range.mpr (Nat.mod_lt _ (by positivity)))
      linarith
    intro r
    have := hmax _ (mem_range.mpr (Nat.mod_lt r (show 0 < 3 ^ (m + 1) by positivity)))
    rw [← dmod] at this
    simp only [hd] at this
    linarith

lemma sum_range_mul_split (a b : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ range (a * b), f z = ∑ r ∈ range a, ∑ w ∈ range b, f (r + a * w) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add, mul_one, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    exact sum_congr rfl fun r _ => by rw [add_comm]

/-- `∑ h (t+m)² ≤ (∑ h m²)(∑ h t²)`. -/
theorem sum_sq_submul (t m : ℕ) :
    ∑ z ∈ range (3 ^ (t + m)), h (t + m) z ^ 2 ≤
      (∑ r ∈ range (3 ^ m), h m r ^ 2) * ∑ w ∈ range (3 ^ t), h t w ^ 2 := by
  rw [pow_add, mul_comm (3 ^ t), sum_range_mul_split, sum_mul]
  refine sum_le_sum fun r _ => ?_
  have a := fibre_le t m r
  have e : ∑ w ∈ range (3 ^ t), h (t + m) (r + 3 ^ m * w) ^ 2 = nrm (3 ^ t) (F t m r) ^ 2 := by
    rw [nrm_sq]; rfl
  rw [e, ← nrm_sq (3 ^ t) (h t), ← mul_pow]
  exact pow_le_pow_left₀ (nrm_nonneg _ _) a 2

/-- **Submultiplicativity of the collision energy** (post 20277196):
`c_(t+m) ≤ c_m · c_t`, where `c_n = E n = 3⁻ⁿ ∑_{x<3ⁿ} h n x ² = 3ⁿ ∑ μ_n(x)²`. -/
theorem energy_submul (t m : ℕ) : E (t + m) ≤ E m * E t := by
  have := sum_sq_submul t m
  unfold E
  rw [div_mul_div_comm, show (3 : ℝ) ^ m * 3 ^ t = 3 ^ (t + m) by ring]
  exact div_le_div_of_nonneg_right this (by positivity)

/-- Iterated form: `c_n ≤ c_m ^ (n / m) · c_(n mod m)`. -/
theorem energy_le_pow (n m : ℕ) : E n ≤ E m ^ (n / m) * E (n % m) := by
  have aux : ∀ q r, E (m * q + r) ≤ E m ^ q * E r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show m * (q + 1) + r = (m * q + r) + m by ring, pow_succ]
      calc E (m * q + r + m) ≤ E m * E (m * q + r) := energy_submul _ _
        _ ≤ E m * (E m ^ q * E r) := mul_le_mul_of_nonneg_left ih (E_nonneg m)
        _ = _ := by ring
  have := aux (n / m) (n % m)
  rwa [Nat.div_add_mod] at this

/-- `c_1 = 5/3`. -/
theorem energy_one : E 1 = 5 / 3 := by
  have z := h_three 0 0 (dvd_zero 3)
  have s1 := trit_step 0 1
  have s2 := trit_step 0 2
  have r4 := h_reduce 1 4
  norm_num [inputAt, h_zero] at s1 s2 r4
  have v2 : h 1 2 = 2 := by linarith
  have v1 : h 1 1 = 1 := by linarith
  simp [E, sum_range_succ, z, v1, v2]
  norm_num

/-- `c_2 = 15/7`. -/
theorem energy_two : E 2 = 15 / 7 := by
  have a1 : h 1 0 = 0 := h_three 0 0 (dvd_zero 3)
  have s1 := trit_step 0 1
  have s2 := trit_step 0 2
  have r4 := h_reduce 1 4
  norm_num [inputAt, h_zero] at s1 s2 r4
  have a2 : h 1 2 = 2 := by linarith
  have a1' : h 1 1 = 1 := by linarith
  have z0 := h_three 1 0 (dvd_zero 3)
  have z3 := h_three 1 3 (dvd_refl 3)
  have z6 := h_three 1 6 ⟨2, rfl⟩
  have t1 := trit_step 1 1
  have t2 := trit_step 1 2
  have t4 := trit_step 1 4
  have t5 := trit_step 1 5
  have t7 := trit_step 1 7
  have t8 := trit_step 1 8
  have q10 := h_reduce 2 10
  have q14 := h_reduce 2 14
  have q16 := h_reduce 2 16
  have p3 := h_reduce 1 3
  have p5 := h_reduce 1 5
  norm_num [a1, a2] at p3 p5
  norm_num [inputAt, a1, a1', a2, ← p3, ← p5] at t1 t2 t4 t5 t7 t8 q10 q14 q16 z0 z3 z6
  have v1 : h 2 1 = 8 / 7 := by linarith
  have v2 : h 2 2 = 16 / 7 := by linarith
  have v4 : h 2 4 = 11 / 7 := by linarith
  have v5 : h 2 5 = 4 / 7 := by linarith
  have v7 : h 2 7 = 2 / 7 := by linarith
  have v8 : h 2 8 = 22 / 7 := by linarith
  simp [E, sum_range_succ, z0, z3, z6, v1, v2, v4, v5, v7, v8]
  norm_num

/-- With `m = 1`: `c_n ≤ (5/3)ⁿ`. -/
theorem energy_le_five_thirds_pow (n : ℕ) : E n ≤ (5 / 3) ^ n := by
  have := energy_le_pow n 1
  rwa [Nat.div_one, Nat.mod_one, energy_one, show E 0 = 1 by simp [E, h_zero], mul_one] at this

end CollatzConjecture.Ceiling.SyracEnergySubmult
