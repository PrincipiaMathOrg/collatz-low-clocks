import Collatz.Ledger.SignedShortcutClock

/-! # Compressing the low-odd-count part of an injective orbit -/

namespace CollatzConjecture

open Function

/-- The affine remainder of a shortcut word is bounded by the growth from
taking an odd step at every position. -/
theorem shortcutIterate_add_one_le_affine (h v : ℕ) :
    (shortcutStep^[h] v : ℝ) + 1 ≤
      (shortcutSlope h v : ℝ) / (2 : ℝ)^h * (v : ℝ) + (3 / 2 : ℝ)^h := by
  have hb := (shortcutIterate_add_one_bounds h v).2
  have hbR : (2 : ℝ)^h * ((shortcutStep^[h] v : ℝ) + 1) ≤
      (shortcutSlope h v : ℝ) * v + (3 : ℝ)^h := by exact_mod_cast hb
  calc
    _ ≤ ((shortcutSlope h v : ℝ) * v + (3 : ℝ)^h) / (2 : ℝ)^h := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^h)).2
      rwa [mul_comm]
    _ = _ := by rw [add_div, div_pow]; ring

/-- On an injective orbit the low-odd-count states below a cutoff have
distinct images below a smaller cutoff. An explicit tail estimate for the
remaining parity words bounds the total count. -/
theorem shortcutOrbit_smallHeightCount_le_of_oddCountTail {n : ℕ}
    (hinj : Injective (fun j : ℕ => shortcutStep^[j] n))
    (htail : ∀ m : ℕ,
      (((Finset.range (2 ^ (10 * m))).filter
        fun v => 3 * m < shortcutOddCount (5 * m) v).card : ℝ) ≤
          (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ)^m)
    (k m : ℕ) :
    (((Finset.range k).filter fun j => shortcutStep^[j] n < 2 ^ (10 * m)).card : ℝ) ≤
      (2 : ℝ) ^ (10 * m) * (3 * (3125 / 3456 : ℝ)^m) := by
  let x := fun j : ℕ => shortcutStep^[j] n
  let h := 5 * m
  let Y : ℕ := 2 ^ (10 * m)
  let S := (Finset.range k).filter fun j => x j < Y
  let B := S.filter fun j => 3 * m < shortcutOddCount h (x j)
  let G := S.filter fun j => ¬ (3 * m < shortcutOddCount h (x j))
  let W := (Finset.range Y).filter fun v => 3 * m < shortcutOddCount h v
  let V : ℝ := (27 / 32 : ℝ)^m * (Y : ℝ) + (243 / 32 : ℝ)^m
  have hbad :
      (B.card : ℝ) ≤ (Y : ℝ) * (3125 / 3456 : ℝ)^m := by
    have hcard : B.card ≤ W.card := by
      refine Finset.card_le_card_of_injOn x ?_ hinj.injOn
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj₁).2, hj₂⟩
    refine (show (B.card : ℝ) ≤ W.card by exact_mod_cast hcard).trans ?_
    simpa only [W, Y, h, Nat.cast_pow, Nat.cast_ofNat] using htail m
  have hLt (v : ℕ) (hv : v < Y) (hg : shortcutOddCount h v ≤ 3*m) :
      (shortcutStep^[h] v : ℝ) + 1 ≤ V := by
    have hS : (shortcutSlope h v : ℝ) ≤ (3 : ℝ)^(3*m) := by
      rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hg
    calc
      _ ≤ (shortcutSlope h v : ℝ) / (2 : ℝ)^h * (v : ℝ) + (3 / 2 : ℝ)^h :=
        shortcutIterate_add_one_le_affine h v
      _ ≤ (3 : ℝ)^(3*m) / (2 : ℝ)^h * (Y : ℝ) + (3 / 2 : ℝ)^h := by
        gcongr
      _ = V := by
        dsimp only [V, h]
        rw [pow_mul (3 : ℝ) 3 m, pow_mul (2 : ℝ) 5 m, ← div_pow, pow_mul (3 / 2 : ℝ) 5 m]
        norm_num
  have hgood : (G.card : ℝ) ≤ V := by
    have hcard : G.card ≤ (Finset.range ⌊V⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun j => x (h+j))
      · intro j hj
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
        have hf : shortcutStep^[h] (x j) = x (h+j) := (iterate_add_apply _ _ _ _).symm
        have hbound := hLt (x j) (Finset.mem_filter.mp hj₁).2 (Nat.le_of_not_gt hj₂)
        rw [hf] at hbound
        have hn : x (h+j) + 1 ≤ ⌊V⌋₊ := Nat.le_floor (by exact_mod_cast hbound)
        exact Finset.mem_range.mpr hn
      · intro a _ b _ hab
        have hh := hinj hab
        omega
    rw [Finset.card_range] at hcard
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by dsimp only [V]; positivity))
  have hV : V ≤ (Y : ℝ) * (2 * (3125 / 3456 : ℝ)^m) := by
    have heq : (243 / 32 : ℝ)^m = (Y : ℝ) * (243 / 32768 : ℝ)^m := by
      simp only [Y, Nat.cast_pow, Nat.cast_ofNat, pow_mul (2 : ℝ) 10 m, ← mul_pow]
      norm_num
    have hA : (27 / 32 : ℝ)^m ≤ (3125 / 3456 : ℝ)^m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hB : (243 / 32768 : ℝ)^m ≤ (3125 / 3456 : ℝ)^m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    dsimp only [V]
    rw [heq]
    calc
      _ ≤ (3125 / 3456 : ℝ)^m * (Y : ℝ) + (Y : ℝ) * (3125 / 3456 : ℝ)^m :=
        add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
          (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = _ := by ring
  have hs : B.card + G.card = S.card := Finset.card_filter_add_card_filter_not _
  have hsR : (B.card : ℝ) + (G.card : ℝ) = S.card := by exact_mod_cast hs
  have htot : (S.card : ℝ) ≤ (Y : ℝ) * (3 * (3125 / 3456 : ℝ)^m) := by
    rw [← hsR]
    nlinarith only [hbad, hgood.trans hV]
  simpa only [S, x, Y, Nat.cast_pow, Nat.cast_ofNat] using htot

/-- The parity-tail estimate and interval compression give a uniform dyadic count. -/
theorem shortcutOrbit_dyadicCount_le_of_oddCountTail {n : ℕ}
    (hinj : Injective (fun j : ℕ => shortcutStep^[j] n))
    (htail : ∀ m : ℕ,
      (((Finset.range (2 ^ (10 * m))).filter
        fun v => 3 * m < shortcutOddCount (5 * m) v).card : ℝ) ≤
          (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ)^m) (k b : ℕ) :
    (((Finset.range k).filter fun j => shortcutStep^[j] n < 2^(b+1)).card : ℝ) ≤
      (3 * (99 / 50 : ℝ)^10) * (99 / 50 : ℝ)^b := by
  let m := b / 10 + 1
  let x := fun j : ℕ => shortcutStep^[j] n
  have hleft : b + 1 ≤ 10 * m := by dsimp [m]; omega
  have hright : 10 * m ≤ b + 10 := by dsimp [m]; omega
  have hsubset : (Finset.range k).filter (fun j => x j < 2^(b+1)) ⊆
      (Finset.range k).filter (fun j => x j < 2^(10*m)) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj₁, hj₂.trans_le (Nat.pow_le_pow_right (by decide) hleft)⟩
  have hcard : (((Finset.range k).filter fun j => x j < 2^(b+1)).card : ℝ) ≤
      (2 : ℝ)^(10*m) * (3 * (3125 / 3456 : ℝ)^m) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
      (shortcutOrbit_smallHeightCount_le_of_oddCountTail hinj htail k m)
  change (((Finset.range k).filter fun j => x j < 2^(b+1)).card : ℝ) ≤ _
  calc
    _ ≤ (2 : ℝ)^(10*m) * (3 * (3125 / 3456 : ℝ)^m) := hcard
    _ ≤ (2 : ℝ)^(10*m) * (3 * ((99 / 100 : ℝ)^10)^m) := by
      gcongr
      norm_num
    _ = 3 * (99 / 50 : ℝ)^(10*m) := by
      rw [← pow_mul (99 / 100 : ℝ) 10 m, mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ 3 * (99 / 50 : ℝ)^(b+10) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hright) (by norm_num)
    _ = _ := by rw [pow_add]; ring

/-- Group reciprocal heights using the uniform dyadic count. -/
theorem summable_shortcutReciprocals_of_oddCountTail {n : ℕ} (hn : 0 < n)
    (hinj : Injective (fun j : ℕ => shortcutStep^[j] n))
    (htail : ∀ m : ℕ,
      (((Finset.range (2 ^ (10 * m))).filter
        fun v => 3 * m < shortcutOddCount (5 * m) v).card : ℝ) ≤
          (2 : ℝ) ^ (10 * m) * (3125 / 3456 : ℝ)^m) :
    Summable (fun j : ℕ => 1 / (shortcutStep^[j] n : ℝ)) :=
  summable_shortcutReciprocals_of_dyadicCounts hn
    (by positivity) (by norm_num) (by norm_num)
    (shortcutOrbit_dyadicCount_le_of_oddCountTail hinj htail)

end CollatzConjecture
