import Mathlib
import Collatz.Community.Ledger.TimeWindowUnconditional

/-!
# The gap-end certificate (level-bound §1, critic-91 items 1a–1b)

Notation as in `TimeWindowUnconditional` (lean-42): `K = |w|`, `S = Σ w`, periodic letters,
extended prefix sums `P_j = eP w j` (`P_{j+K} = P_j + S`), rotation sums
`A b = Σ_{k<K} 2^{P_{b+k}} 3^{K−1−k} = 2^{P_b}·N_b`, and `σ, μ` with `σS = μK + 1`.

* `Nrot w b = N_b = Σ_{k<K} 2^{P_{b+k} − P_b} 3^{K−1−k}` is the numerator of rotation `b`
  (`A_eq_Nrot`). For a cycle `N_b = D·x_b`, with `D = 2^S − 3^K` and `x_b` the orbit.
* `gapDelta w σ μ b = Δ_b = P_{b+σ} − P_b − μ` (in `ℤ`; `K`-periodic, `gapDelta_add_len`).
* A zero-run of `Δ` of length `g` ending at `a` is encoded forwards as
  `Δ_a = 0` and `Δ_{a+k} = 0` for `K − g < k < K` (`gap_of_backward` converts the
  backward form `Δ_{a−j} = 0`, `j < g`).

Results.
* `three_pow_dvd_gapInt` (any letters, only the forward zero-run): `3^{g−1} ∣ A(a+σ) − 2^μ A(a)`.
* `gapInt_ne_zero` (from `A_ne`): `A(a+σ) − 2^μ A(a) ≠ 0`.
* `gapInt_eq` (`Δ_a = 0`): `A(a+σ) − 2^μ A(a) = 2^{P_a+μ}(N_{a+σ} − N_a)`.
* `gapEnd_dvd`, `gapEnd_ne_zero`: `3^{g−1} ∣ N_{a+σ} − N_a ≠ 0`.
* `cycle_dvd_Nrot`: a cycle (`D ∣ N_0`) has `D ∣ N_b` for every rotation `b`.
* **`gapEnd_cycle`** (item (i)): for a cycle, `N_{a+σ} − N_a = D·y` with `y ≠ 0` and
  `3^{g−1} ∣ y`; `y = x_{a+σ} − x_a`. Either sign of `D`.
* **Certificate** (item (ii)): `not_dvd_of_gapEnd`, `not_cycle_of_gapEnd`:
  `|N_{a+σ} − N_a| < 3^{g−1}|D|` ⇒ not a cycle; `not_cycle_of_gapEnd_real`: any real `B` with
  `|N_{a+σ} − N_a| ≤ B·|D|` and `B < 3^{g−1}` (i.e. `|x_{a+σ} − x_a| ≤ B < 3^{g−1}`).

The D < 0 mirror (`s = σ − K`) of level-bound concerns only the exactness of the size bound
`B(a)`; the integer `x_{a+σ} − x_a` is the same for both (a cycle has `x_{b+K} = x_b`), so the
statements here cover both signs.
-/

namespace CollatzConjecture.GapEndCertificate

open Finset CollatzConjecture.TimeWindowCertificate CollatzConjecture.TimeWindowUnconditional

section Defs

variable (w : List ℕ)

/-- `Δ_b = P_{b+σ} − P_b − μ`. -/
def gapDelta (σ μ b : ℕ) : ℤ := (eP w (b + σ) : ℤ) - eP w b - μ

/-- The rotation numerator `N_b = Σ_{k<K} 2^{P_{b+k} − P_b} 3^{K−1−k}`. -/
def Nrot (b : ℕ) : ℕ := ∑ k ∈ range w.length, 2 ^ (eP w (b + k) - eP w b) * 3 ^ (w.length - 1 - k)

/-- The integer `A(a+σ) − 2^μ A(a)` (`= 2^{P_a+μ}(N_{a+σ} − N_a)` when `Δ_a = 0`). -/
def gapInt (σ μ a : ℕ) : ℤ := (A w (a + σ) : ℤ) - 2 ^ μ * (A w a : ℤ)

theorem A_eq_sum (b : ℕ) :
    (A w b : ℤ) = ∑ k ∈ range w.length, (2 : ℤ) ^ eP w (b + k) * 3 ^ (w.length - 1 - k) := by
  show ((∑ k ∈ range w.length, 2 ^ eP w (b + k) * 3 ^ (w.length - 1 - k) : ℕ) : ℤ) = _
  push_cast; rfl

theorem A_eq_Nrot (b : ℕ) : A w b = 2 ^ eP w b * Nrot w b := by
  show ∑ k ∈ range w.length, 2 ^ eP w (b + k) * 3 ^ (w.length - 1 - k) = _
  unfold Nrot
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (eP_mono w (by omega))]

theorem gapDelta_add_len (σ μ b : ℕ) : gapDelta w σ μ (b + w.length) = gapDelta w σ μ b := by
  unfold gapDelta
  rw [show b + w.length + σ = b + σ + w.length by omega, eP_add_len, eP_add_len]
  push_cast; ring

/-- The backward zero-run `Δ_{a−j} = 0` (`j < g ≤ a+1`) gives the forward form. -/
theorem gap_of_backward (σ μ a g : ℕ) (hg : g ≤ a + 1)
    (hback : ∀ j < g, gapDelta w σ μ (a - j) = 0) :
    ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0 := by
  intro k h1 h2
  have := hback (w.length - k) (by omega)
  rwa [← gapDelta_add_len, show a - (w.length - k) + w.length = a + k by omega] at this

end Defs

/-! ## The congruence `3^{g−1} ∣ A(a+σ) − 2^μ A(a)` and nonvanishing -/

theorem gapInt_eq_sum (w : List ℕ) (σ μ a : ℕ) :
    gapInt w σ μ a = ∑ k ∈ range w.length,
      (3 : ℤ) ^ (w.length - 1 - k) * (2 ^ eP w (a + k + σ) - 2 ^ (μ + eP w (a + k))) := by
  unfold gapInt
  rw [A_eq_sum, A_eq_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show a + σ + k = a + k + σ by omega, pow_add]; ring

/-- **`3^{g−1} ∣ A(a+σ) − 2^μ A(a)`** when `Δ_{a+k} = 0` for `K − g < k < K` (any letters). -/
theorem three_pow_dvd_gapInt (w : List ℕ) (σ μ a g : ℕ)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0) :
    (3 : ℤ) ^ (g - 1) ∣ gapInt w σ μ a := by
  rw [gapInt_eq_sum]
  refine Finset.dvd_sum fun k hk => ?_
  have hk := mem_range.1 hk
  by_cases h : w.length < k + g
  · have h0 := hgap k h hk
    unfold gapDelta at h0
    have he : eP w (a + k + σ) = μ + eP w (a + k) := by omega
    rw [he, sub_self, mul_zero]
    exact dvd_zero _
  · exact Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _

/-- **`A(a+σ) − 2^μ A(a) ≠ 0`** (positive letters, `K ≥ 2`, coprime; lean-42 `A_ne`). -/
theorem gapInt_ne_zero (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a : ℕ) (hσ : σ * w.sum = μ * w.length + 1) :
    gapInt w σ μ a ≠ 0 := by
  unfold gapInt
  intro h
  exact A_ne w hpos hK2 hcop a σ μ hσ (by exact_mod_cast sub_eq_zero.1 h)

/-- At a gap end (`Δ_a = 0`): `A(a+σ) − 2^μ A(a) = 2^{P_a+μ}(N_{a+σ} − N_a)`. -/
theorem gapInt_eq (w : List ℕ) (σ μ a : ℕ) (hΔ : gapDelta w σ μ a = 0) :
    gapInt w σ μ a = 2 ^ (eP w a + μ) * ((Nrot w (a + σ) : ℤ) - Nrot w a) := by
  unfold gapDelta at hΔ
  have he : eP w (a + σ) = eP w a + μ := by omega
  unfold gapInt
  rw [A_eq_Nrot, A_eq_Nrot, he]
  push_cast; ring

theorem isCoprime_three_pow_two_pow (m n : ℕ) : IsCoprime ((3 : ℤ) ^ m) ((2 : ℤ) ^ n) :=
  (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow

/-- **`3^{g−1} ∣ N_{a+σ} − N_a`** at a gap end (any letters). -/
theorem gapEnd_dvd (w : List ℕ) (σ μ a g : ℕ) (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0) :
    (3 : ℤ) ^ (g - 1) ∣ (Nrot w (a + σ) : ℤ) - Nrot w a := by
  have h := three_pow_dvd_gapInt w σ μ a g hgap
  rw [gapInt_eq w σ μ a hΔ, mul_comm] at h
  exact (isCoprime_three_pow_two_pow _ _).dvd_of_dvd_mul_right h

/-- **`N_{a+σ} − N_a ≠ 0`** at a gap end (positive letters, `K ≥ 2`, coprime). -/
theorem gapEnd_ne_zero (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0) :
    (Nrot w (a + σ) : ℤ) - Nrot w a ≠ 0 := by
  intro h
  apply gapInt_ne_zero w hpos hK2 hcop σ μ a hσ
  rw [gapInt_eq w σ μ a hΔ, h, mul_zero]

/-! ## Cycles: `D ∣ N_b` for every rotation -/

theorem A_zero (w : List ℕ) : (A w 0 : ℤ) = wordNumerator w := by
  rw [A_eq_sum, wordNumerator_eq_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [zero_add, eP_eq_prefixSum w (mem_range.1 hk).le, mul_comm]

theorem cycle_dvd_A (w : List ℕ) (hcyc : cycleDenominator w ∣ (wordNumerator w : ℤ)) (b : ℕ) :
    cycleDenominator w ∣ (A w b : ℤ) := by
  induction b with
  | zero => rw [A_zero]; exact hcyc
  | succ b ih =>
    have h := A_succ w b
    have hz : (A w (b + 1) : ℤ) = 3 * A w b + 2 ^ eP w b * cycleDenominator w := by
      have : ((A w (b + 1) + 2 ^ eP w b * 3 ^ w.length : ℕ) : ℤ) =
          ((3 * A w b + 2 ^ (eP w b + w.sum) : ℕ) : ℤ) := by rw [h]
      push_cast at this
      delta cycleDenominator
      rw [pow_add] at this
      linear_combination this
    rw [hz]
    exact dvd_add (Dvd.dvd.mul_left ih _) (Dvd.intro_left _ rfl)

theorem odd_cycleDenominator (w : List ℕ) (hS : 0 < w.sum) : Odd (cycleDenominator w) := by
  delta cycleDenominator
  obtain ⟨r, hr⟩ : Odd ((3 : ℤ) ^ w.length) := Odd.pow (by decide)
  refine ⟨2 ^ (w.sum - 1) - r - 1, ?_⟩
  rw [hr, show w.sum = (w.sum - 1) + 1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

theorem cycleDenominator_ne_zero (w : List ℕ) (hS : 0 < w.sum) : cycleDenominator w ≠ 0 := by
  intro h
  have := odd_cycleDenominator w hS
  rw [h, Int.odd_iff] at this
  norm_num at this

theorem isCoprime_cycleDenominator_two_pow (w : List ℕ) (hS : 0 < w.sum) (n : ℕ) :
    IsCoprime (cycleDenominator w) ((2 : ℤ) ^ n) := by
  obtain ⟨m, hm⟩ := odd_cycleDenominator w hS
  exact IsCoprime.pow_right ⟨1, -m, by rw [hm]; ring⟩

theorem isCoprime_three_pow_cycleDenominator (w : List ℕ) (hK : 0 < w.length) (n : ℕ) :
    IsCoprime ((3 : ℤ) ^ n) (cycleDenominator w) := by
  apply IsCoprime.pow_left
  rw [Prime.coprime_iff_not_dvd Int.prime_three]
  intro h
  have h3 : (3 : ℤ) ∣ 3 ^ w.length := dvd_pow_self 3 (by omega)
  have h2 : (3 : ℤ) ∣ 2 ^ w.sum := by
    have hD : cycleDenominator w = 2 ^ w.sum - 3 ^ w.length := rfl
    have := dvd_add h h3
    rw [hD] at this
    simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h2
  norm_num at this

/-- A cycle (`D ∣ N_0`) has `D ∣ N_b` for every rotation `b`. -/
theorem cycle_dvd_Nrot (w : List ℕ) (hS : 0 < w.sum)
    (hcyc : cycleDenominator w ∣ (wordNumerator w : ℤ)) (b : ℕ) :
    cycleDenominator w ∣ (Nrot w b : ℤ) := by
  have h := cycle_dvd_A w hcyc b
  rw [A_eq_Nrot] at h
  push_cast at h
  exact (isCoprime_cycleDenominator_two_pow w hS _).dvd_of_dvd_mul_left h

/-! ## The gap-end certificate -/

/-- **Gap-end congruence for cycles** (level-bound §1, critic-91 1b). For a cycle word and a
zero-run of `Δ` of length `g` ending at `a`: `N_{a+σ} − N_a = D·y` with `y ≠ 0` and
`3^{g−1} ∣ y`, where `y = x_{a+σ} − x_a`. Either sign of `D`. -/
theorem gapEnd_cycle (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (hcyc : cycleDenominator w ∣ (wordNumerator w : ℤ)) :
    ∃ y : ℤ, (Nrot w (a + σ) : ℤ) - Nrot w a = cycleDenominator w * y ∧ y ≠ 0 ∧
      (3 : ℤ) ^ (g - 1) ∣ y := by
  have hS := sum_pos_of_pos w hpos (by omega)
  obtain ⟨y, hy⟩ := dvd_sub (cycle_dvd_Nrot w hS hcyc (a + σ)) (cycle_dvd_Nrot w hS hcyc a)
  refine ⟨y, hy, ?_, ?_⟩
  · rintro rfl
    exact gapEnd_ne_zero w hpos hK2 hcop σ μ a hσ hΔ (by rw [hy, mul_zero])
  · have h := gapEnd_dvd w σ μ a g hΔ hgap
    rw [hy] at h
    exact (isCoprime_three_pow_cycleDenominator w (by omega) _).dvd_of_dvd_mul_left h

/-- For a cycle, `3^{g−1}·|D| ≤ |N_{a+σ} − N_a|`. -/
theorem three_pow_mul_abs_le (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (hcyc : cycleDenominator w ∣ (wordNumerator w : ℤ)) :
    (3 : ℤ) ^ (g - 1) * |cycleDenominator w| ≤ |(Nrot w (a + σ) : ℤ) - Nrot w a| := by
  obtain ⟨y, hy, hy0, hdvd⟩ := gapEnd_cycle w hpos hK2 hcop σ μ a g hσ hΔ hgap hcyc
  have hle : (3 : ℤ) ^ (g - 1) ≤ |y| := by
    exact Int.le_of_dvd (abs_pos.2 hy0) ((dvd_abs _ _).2 hdvd)
  rw [hy, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- **Gap-end certificate (divisibility form).** `|N_{a+σ} − N_a| < 3^{g−1}|D|`
(i.e. `|x_{a+σ} − x_a| < 3^{g−1}`) ⇒ `D ∤ N_0`. -/
theorem not_dvd_of_gapEnd (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (hbound : |(Nrot w (a + σ) : ℤ) - Nrot w a| < (3 : ℤ) ^ (g - 1) * |cycleDenominator w|) :
    ¬ cycleDenominator w ∣ (wordNumerator w : ℤ) := fun hcyc =>
  absurd (three_pow_mul_abs_le w hpos hK2 hcop σ μ a g hσ hΔ hgap hcyc) (not_le.2 hbound)

/-- **Gap-end certificate.** -/
theorem not_cycle_of_gapEnd (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (hbound : |(Nrot w (a + σ) : ℤ) - Nrot w a| < (3 : ℤ) ^ (g - 1) * |cycleDenominator w|)
    (x : ℕ) : ¬ AffineWord w x x := by
  intro h
  apply not_dvd_of_gapEnd w hpos hK2 hcop σ μ a g hσ hΔ hgap hbound
  have hf : (2 : ℤ) ^ w.sum * x = 3 ^ w.length * x + wordNumerator w := by
    exact_mod_cast affineWord_formula h
  exact ⟨x, by delta cycleDenominator; linarith⟩

/-- **Gap-end certificate, explicit bound**: any real `B` with `|N_{a+σ} − N_a| ≤ B·|D|`
(i.e. `|x_{a+σ} − x_a| ≤ B`, e.g. level-bound's `B(a)`) and `B < 3^{g−1}`. -/
theorem not_cycle_of_gapEnd_real (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (B : ℝ) (hB : |(((Nrot w (a + σ) : ℤ) - Nrot w a : ℤ) : ℝ)| ≤ B * |((cycleDenominator w : ℤ) : ℝ)|)
    (hlt : B < 3 ^ (g - 1)) (x : ℕ) : ¬ AffineWord w x x := by
  apply not_cycle_of_gapEnd w hpos hK2 hcop σ μ a g hσ hΔ hgap _ x
  have hD : (0 : ℝ) < |((cycleDenominator w : ℤ) : ℝ)| := by
    rw [abs_pos, Int.cast_ne_zero]
    exact cycleDenominator_ne_zero w (sum_pos_of_pos w hpos (by omega))
  have : |(((Nrot w (a + σ) : ℤ) - Nrot w a : ℤ) : ℝ)| <
      (((3 : ℤ) ^ (g - 1) * |cycleDenominator w| : ℤ) : ℝ) := by
    push_cast at hB ⊢
    exact lt_of_le_of_lt hB (mul_lt_mul_of_pos_right hlt hD)
  rw [← Int.cast_abs] at this
  exact_mod_cast this

end CollatzConjecture.GapEndCertificate
