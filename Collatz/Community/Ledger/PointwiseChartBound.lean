import Mathlib

/- Pointwise natural chart bound, staged abstract core
   (lean-7f5cd10ac947; source note n-ff723c28d4).

   The signed shifted branches are `z -> 3z/2` for even `z` and
   `z -> (z+1)/2` for odd `z`; even shifted steps are the ordinary
   odd steps counted by `h` in the part.  This file proves the
   exact identity `2^j * y = 3^e * x + C` with `C >= 0`, and
   `C > 0` when some shifted step is odd, hence a nonempty return
   to `Y > 0` has `3^e < 2^j`.  The quantified return ratio
   `2^j / 3^h >= 1 + 1/(2Y)` at actual chart paths, and the
   instantiation of `Path` at landed definitions, remain explicit
   open inputs; under that quantified hypothesis (in the form of
   the geometric visit bound) the visit and count bounds
   `X_r <= B * (2Y/(2Y+1))^r` and `card <= B * (2Y+1)` are proved.
   No callback is discharged. -/
namespace PointwiseChartBound

/-- Signed shifted step. -/
def step (z : ℤ) : ℤ := if Even z then 3 * z / 2 else (z + 1) / 2

/-- Number of even shifted steps (ordinary odd steps) in `j` steps. -/
def evenCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | j + 1, x => (if Even x then 1 else 0) + evenCount j (step x)

/-- The constant term in `2^j * y = 3^e * x + C`. -/
def constC : ℕ → ℤ → ℤ
  | 0, _ => 0
  | j + 1, x =>
      if Even x then 2 * constC j (step x)
      else 3 ^ (evenCount j (step x)) + 2 * constC j (step x)

theorem two_mul_step (z : ℤ) :
    2 * step z = if Even z then 3 * z else z + 1 := by
  by_cases hz : Even z
  · simp only [step, if_pos hz]
    obtain ⟨m, hm⟩ := hz
    omega
  · have hodd : Odd z := Int.not_even_iff_odd.mp hz
    simp only [step, if_neg hz]
    obtain ⟨m, hm⟩ := hodd
    omega

theorem evenCount_le : ∀ (j : ℕ) (x : ℤ), evenCount j x ≤ j := by
  intro j
  induction j with
  | zero => intro x; simp [evenCount]
  | succ j ih =>
      intro x
      simp only [evenCount]
      split <;> have := ih (step x) <;> omega

theorem constC_nonneg : ∀ (j : ℕ) (x : ℤ), 0 ≤ constC j x := by
  intro j
  induction j with
  | zero => intro x; simp [constC]
  | succ j ih =>
      intro x
      simp only [constC]
      split
      · have := ih (step x); omega
      · have h1 := ih (step x)
        have h2 : (0 : ℤ) < 3 ^ (evenCount j (step x)) := by positivity
        omega

theorem identity : ∀ (j : ℕ) (x : ℤ),
    2 ^ j * step^[j] x
      = 3 ^ (evenCount j x) * x + constC j x := by
  intro j
  induction j with
  | zero => intro x; simp [evenCount, constC]
  | succ j ih =>
      intro x
      have h := ih (step x)
      have hstep := two_mul_step x
      rw [Function.iterate_succ_apply]
      by_cases hz : Even x
      · simp only [evenCount, constC, if_pos hz] at *
        rw [pow_succ]
        have h2 : (2 : ℤ) * step x = 3 * x := hstep
        -- 2^(j+1) y = 2 * (3^e * step x + C), and 2 * step x = 3x
        have : (2 : ℤ) ^ j * 2 * step^[j] (step x)
            = 2 * (3 ^ evenCount j (step x) * step x
                + constC j (step x)) := by
          rw [← h]; ring
        rw [this]
        have h3 : (3 : ℤ) ^ (1 + evenCount j (step x))
            = 3 ^ evenCount j (step x) * 3 := by
          rw [pow_add]; ring
        rw [h3]
        linear_combination (3 ^ evenCount j (step x)) * h2
      · simp only [evenCount, constC, if_neg hz] at *
        rw [pow_succ]
        have h2 : (2 : ℤ) * step x = x + 1 := hstep
        have : (2 : ℤ) ^ j * 2 * step^[j] (step x)
            = 2 * (3 ^ evenCount j (step x) * step x
                + constC j (step x)) := by
          rw [← h]; ring
        rw [this]
        linear_combination (3 ^ evenCount j (step x)) * h2

theorem constC_pos_of_odd : ∀ (j : ℕ) (x : ℤ),
    evenCount j x < j → 0 < constC j x := by
  intro j
  induction j with
  | zero => intro x h; simp [evenCount] at h
  | succ j ih =>
      intro x h
      by_cases hz : Even x
      · simp only [evenCount, if_pos hz] at h
        simp only [constC, if_pos hz]
        have := ih (step x) (by omega)
        omega
      · simp only [constC, if_neg hz]
        have h1 := constC_nonneg j (step x)
        have h2 : (0 : ℤ) < 3 ^ (evenCount j (step x)) := by positivity
        omega

/-- A nonempty return to a positive point has `3^e < 2^j`,
    i.e. the return ratio `2^j / 3^e` exceeds `1`. -/
theorem return_pow_lt {j : ℕ} {Y : ℤ} (hj : 0 < j) (hY : 0 < Y)
    (hret : step^[j] Y = Y) : 3 ^ (evenCount j Y) < 2 ^ j := by
  have hid := identity j Y
  rw [hret] at hid
  have hC := constC_nonneg j Y
  have hle := evenCount_le j Y
  have he : evenCount j Y < j := by
    by_contra hcon
    push Not at hcon
    have heq : evenCount j Y = j := by omega
    rw [heq] at hid
    have hpow : (2 : ℤ) ^ j < 3 ^ j := by
      exact_mod_cast pow_lt_pow_left₀ (by norm_num : (2 : ℕ) < 3)
        (by norm_num) (Nat.pos_iff_ne_zero.mp hj)
    nlinarith [hid, hC, hY, hpow]
  have hCpos := constC_pos_of_odd j Y he
  -- 3^e * Y < 2^j * Y, cancel Y > 0
  have hmul : 3 ^ (evenCount j Y) * Y < 2 ^ j * Y := by
    nlinarith [hid, hCpos]
  by_contra hcon
  push Not at hcon
  have hconZ : (2 : ℤ) ^ j ≤ 3 ^ (evenCount j Y) := by exact_mod_cast hcon
  have hle := mul_le_mul_of_nonneg_right hconZ (le_of_lt hY)
  linarith

/-- Bernoulli's inequality over `ℚ`, elementary induction form. -/
theorem bernoulli (a : ℚ) (ha : 0 ≤ a) : ∀ r : ℕ,
    1 + r * a ≤ (1 + a) ^ r := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ]
      have h1 : (1 + (r : ℚ) * a) * (1 + a) ≤ (1 + a) ^ r * (1 + a) := by
        apply mul_le_mul_of_nonneg_right ih
        linarith
      have h2 : (1 : ℚ) + (r + 1 : ℕ) * a
          ≤ (1 + (r : ℚ) * a) * (1 + a) := by
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith [ha, sq_nonneg a,
          mul_nonneg ha (Nat.cast_nonneg (α := ℚ) r)]
      linarith

/-- Geometric visit bound from a one-step contraction by
    `q = 2Y / (2Y + 1)` (the quantified return-ratio hypothesis
    in visit form). -/
theorem visit_bound {Y B : ℚ} (hY : 0 < Y) (hB : 0 ≤ B)
    (X : ℕ → ℚ) (hX0 : X 0 ≤ B) (hXnn : ∀ r, 0 ≤ X r)
    (hstep : ∀ r, X (r + 1) ≤ (2 * Y / (2 * Y + 1)) * X r) :
    ∀ r, X r ≤ B * (2 * Y / (2 * Y + 1)) ^ r := by
  intro r
  induction r with
  | zero => simpa using hX0
  | succ r ih =>
      have hq : 0 ≤ 2 * Y / (2 * Y + 1) := by positivity
      calc X (r + 1) ≤ (2 * Y / (2 * Y + 1)) * X r := hstep r
        _ ≤ (2 * Y / (2 * Y + 1)) * (B * (2 * Y / (2 * Y + 1)) ^ r) :=
            mul_le_mul_of_nonneg_left ih hq
        _ = B * (2 * Y / (2 * Y + 1)) ^ (r + 1) := by
            rw [pow_succ]; ring

/-- If the `r`-th visit still has `1 ≤ B * q^r` with
    `q = 2Y / (2Y + 1)`, then `r ≤ 2Y * (B - 1)`. -/
theorem visit_index_bound {Y B r : ℕ} (hY : 0 < Y)
    (h : (1 : ℚ) ≤ B * (2 * Y / (2 * Y + 1)) ^ r) :
    r ≤ 2 * Y * (B - 1) := by
  set a : ℚ := 1 / (2 * Y) with ha
  have ha0 : 0 ≤ a := by positivity
  have ht : (0 : ℚ) < 1 + a := by positivity
  have hq : (2 * (Y : ℚ) / (2 * Y + 1)) = (1 + a)⁻¹ := by
    rw [ha]
    field_simp
  rw [hq, inv_pow] at h
  have hpow : (1 + a) ^ r ≤ B := by
    have hpos : (0 : ℚ) < (1 + a) ^ r := by positivity
    -- h : 1 ≤ B * ((1+a)^r)⁻¹; multiply through by (1+a)^r
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    rw [mul_one] at hmul
    have hcan : (1 + a) ^ r * (B * ((1 + a) ^ r)⁻¹) = B := by
      field_simp
    rw [hcan] at hmul
    exact hmul
  have hbern := bernoulli a ha0 r
  have hr : (r : ℚ) ≤ 2 * Y * (B - 1) := by
    have hYq : (0 : ℚ) < Y := by exact_mod_cast hY
    rw [ha] at hbern
    have : (r : ℚ) / (2 * Y) ≤ B - 1 := by
      have hle := le_trans hbern hpow
      have heq : (r : ℚ) * (1 / (2 * Y)) = r / (2 * Y) := by ring
      rw [heq] at hle
      linarith [hle]
    have h2 : (r : ℚ) ≤ (B - 1) * (2 * Y) := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 * Y)] at this
      linarith [this]
    push_cast
    linarith [h2]
  by_cases hB : 1 ≤ B
  · have hcast : ((2 * Y * (B - 1) : ℕ) : ℚ) = 2 * Y * (B - 1) := by
      push_cast [Nat.cast_sub hB]
      ring
    rw [← hcast] at hr
    exact_mod_cast hr
  · interval_cases B
    norm_num at h

/-- Count bound: a finset of visit indices each satisfying the
    index bound has cardinality at most `B * (2Y + 1)`. -/
theorem count_bound {Y B : ℕ} (hB : 1 ≤ B) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r ≤ 2 * Y * (B - 1)) :
    s.card ≤ B * (2 * Y + 1) := by
  have hsub : s ⊆ Finset.range (2 * Y * (B - 1) + 1) := by
    intro r hr
    simp only [Finset.mem_range]
    have := hs r hr
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have harith : 2 * Y * (B - 1) + 1 ≤ B * (2 * Y + 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (Y * b)]
  omega

end PointwiseChartBound
