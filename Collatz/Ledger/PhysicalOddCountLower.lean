import Collatz.Ledger.PhysicalOddCountMean

/-! # Lower odd counts after a low, balanced prefix -/

namespace CollatzConjecture

open Filter Function
open scoped Topology

/-- The endpoint of a full dyadic representative is already bounded by
the associated ternary modulus. The extra factor allows induction. -/
theorem shortcut_height_le_ternary_of_dyadic_input {n B h : ℕ} (hn : n ≤ B*2^h) :
    shortcutStep^[h] n ≤ B*3^shortcutOddCount h n := by
  induction h generalizing n B with
  | zero => simpa [shortcutOddCount] using hn
  | succ h ih =>
    rw [iterate_succ_apply, shortcutOddCount]
    let L := B * 2^h
    have hbound : n ≤ 2 * L := by
      simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc, L] using hn
    by_cases he : Even n
    · rw [ite_eq_left he, add_zero]
      apply ih
      rw [shortcutStep, ite_eq_left he]
      change n / 2 ≤ L
      omega
    · rw [ite_eq_right he, pow_succ]
      have hstep : shortcutStep n ≤ (3*B) * 2^h := by
        rw [shortcutStep, ite_eq_right he, mul_assoc]
        change (3*n+1)/2 ≤ 3*L
        rw [Nat.even_iff] at he
        omega
      exact (ih hstep).trans_eq (by ac_rfl)

/-- An odd shortcut multiplies the height by at most two, and an even one
halves it. These two bounds give a uniform integer bound at every clock. -/
theorem shortcut_height_mul_two_pow_le_start_mul_four_pow_oddCount (n h : ℕ) :
    shortcutStep^[h] n * 2^h ≤ n * 4^shortcutOddCount h n := by
  induction h generalizing n with
  | zero => simp [shortcutOddCount]
  | succ h ih =>
    rw [iterate_succ_apply, pow_succ (2 : ℕ), ← mul_assoc, shortcutOddCount]
    apply (Nat.mul_le_mul_right 2 (ih (shortcutStep n))).trans
    by_cases he : Even n
    · rw [ite_eq_left he, add_zero, shortcutStep, ite_eq_left he]
      calc
        _ = (n / 2 * 2) * 4^shortcutOddCount h (n / 2) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    · rw [ite_eq_right he, pow_succ (4 : ℕ), shortcutStep, ite_eq_right he]
      have hstep : (3*n+1) / 2 * 2 ≤ n * 4 := by
        rw [Nat.even_iff] at he
        omega
      calc
        _ = ((3*n+1) / 2 * 2) * 4^shortcutOddCount h ((3*n+1)/2) := by ac_rfl
        _ ≤ (n * 4) * 4^shortcutOddCount h ((3*n+1)/2) := Nat.mul_le_mul_right _ hstep
        _ = _ := by ac_rfl

/-- Positivity and the uniform height bound put a lower limit on the total
odd count of an arbitrary continuation. -/
theorem shortcut_oddCount_half_lower_of_start_le {n H : ℕ} (hn : 0 < n) (hnH : n ≤ H) (h : ℕ) :
    (h : ℝ) / 2 - Real.log (H : ℝ) / (2 * Real.log 2) ≤ shortcutOddCount h n := by
  obtain ⟨t, ht⟩ := exists_collatzIterate_eq_shortcutIterate h n
  have hp : 1 ≤ shortcutStep^[h] n := ht ▸ iterate_collatzStep_pos hn t
  have h₁ := (Nat.mul_le_mul_right (2^h) hp).trans
    (shortcut_height_mul_two_pow_le_start_mul_four_pow_oddCount n h)
  have h₂ : (2 : ℝ)^h ≤ (H : ℝ) * (4 : ℝ)^shortcutOddCount h n := by
    have h₃ := h₁.trans (Nat.mul_le_mul_right _ hnH)
    exact_mod_cast (by simpa only [one_mul] using h₃ : 2^h ≤ H * 4^shortcutOddCount h n)
  have hlog := Real.log_le_log (by positivity) h₂
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hn.trans_le hnH
  rw [Real.log_mul hHpos.ne' (by positivity), Real.log_pow, Real.log_pow,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (h : ℝ) * Real.log 2 / (2 * Real.log 2) -
      Real.log (H : ℝ) / (2 * Real.log 2) ≤ shortcutOddCount h n := by
    rw [← sub_div]
    apply (div_le_iff₀ (by positivity)).2
    push_cast at hlog
    linarith only [hlog]
  have heq : (h : ℝ) * Real.log 2 / (2 * Real.log 2) = h / 2 := by
    field_simp [hl.ne']
  rwa [heq] at hdiv

/-- Once a balanced prefix lands low, every continuation retains a lower
odd-count bound, regardless of the eventual behavior of that landing. -/
theorem shortcut_oddCount_half_lower_of_balanced_low_prefix {n j m H : ℕ} (hn : 0 < n)
    (hjm : j ≤ m) (hH : shortcutStep^[j] n ≤ H) {err : ℝ}
    (hprefix : (j : ℝ) / 2 - err ≤ shortcutOddCount j n) :
    (m : ℝ) / 2 - (err + Real.log (H : ℝ) / (2 * Real.log 2)) ≤ shortcutOddCount m n := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
  have hv : 0 < shortcutStep^[j] n := hi ▸ iterate_collatzStep_pos hn i
  have hc := shortcut_oddCount_half_lower_of_start_le hv hH (m-j)
  have hsum := shortcutOddCount_add j (m-j) n
  rw [Nat.add_sub_of_le hjm] at hsum
  rw [Nat.cast_sub hjm] at hc
  rw [hsum, Nat.cast_add]
  linarith only [hprefix, hc]

/-- A density-one source set with a low balanced prefix gives the required
lower odd-count tail at the final clock. Its landing-height error and
prefix-imbalance error are kept separate. -/
theorem shortcut_oddCount_lower_tail_of_balanced_low_prefix
    (M H : ℕ → ℕ)
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
      Real.log (H Y : ℝ) / (2 * Real.log 2) ≤ ε * (M Y : ℝ))
    (hprefix : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      positiveStartsFraction (fun n => 0 < n → ¬ ∃ j ≤ M Y, shortcutStep^[j] n ≤ H Y ∧
        (j : ℝ) / 2 - ε * (M Y : ℝ) ≤ shortcutOddCount j n) Y ≤ δ) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      positiveStartsFraction (fun n =>
        (shortcutOddCount (M Y) n : ℝ) < (1/2 - ε) * (M Y : ℝ)) Y ≤ δ := by
  intro ε hε δ hδ
  filter_upwards [hheight (ε/2) (by positivity), hprefix (ε/2) (by positivity) δ hδ]
    with Y hh hp
  apply le_trans _ hp
  apply positiveStartsFraction_mono
  rintro n hn hnpos ⟨j, hj, hjH, hjK⟩
  have h := shortcut_oddCount_half_lower_of_balanced_low_prefix hnpos hj hjH hjK
  linarith only [h, hh, hn]

/-- A balanced low prefix on a density-one source set supplies the lower
tail. The remaining estimate is the mean at the late observation clock. -/
theorem collatz_of_balanced_low_prefix_and_cofinal_oddCount_mean
    (H : ℕ → ℕ)
    (hheight : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℕ in atTop,
      Real.log (H Y : ℝ) / (2 * Real.log 2) ≤ ε * (6 * Y.log2 : ℕ))
    (hprefix : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      positiveStartsFraction (fun n => 0 < n → ¬ ∃ j ≤ 6 * Y.log2,
        shortcutStep^[j] n ≤ H Y ∧
          (j : ℝ) / 2 - ε * (6 * Y.log2 : ℕ) ≤ shortcutOddCount j n) Y ≤ δ)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ Y ≥ N₀,
      physicalOddCountMean (6 * Y.log2) Y ≤ (1 / 2 + ε) * (6 * Y.log2 : ℕ))
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 :=
  collatz_of_cofinal_physical_oddCount_mean
    (shortcut_oddCount_lower_tail_of_balanced_low_prefix (fun Y => 6 * Y.log2) H hheight hprefix)
    hmean n hn

#print axioms shortcut_height_mul_two_pow_le_start_mul_four_pow_oddCount
#print axioms shortcut_height_le_ternary_of_dyadic_input
#print axioms shortcut_oddCount_half_lower_of_start_le
#print axioms shortcut_oddCount_half_lower_of_balanced_low_prefix
#print axioms shortcut_oddCount_lower_tail_of_balanced_low_prefix
#print axioms collatz_of_balanced_low_prefix_and_cofinal_oddCount_mean

end CollatzConjecture
