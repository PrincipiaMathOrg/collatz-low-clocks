import Collatz.Ledger.MatchedClockSourceSpan

/-! # First landings of a multiplicative sample -/

namespace CollatzConjecture.DilationReturns

open Finset Function

private theorem correction_le_of_high_prefix {Y H t x : ℕ} (hY : 0 < Y)
    (ht : t ≤ H) (hhigh : ∀ j < t, Y ≤ shortcutStep^[j] x) :
    matchedClockCorrection t x ≤ (H : ℝ) / (3 * (Y : ℝ)) := by
  unfold matchedClockCorrection
  calc
    _ ≤ ∑ _j ∈ range t, (1 : ℝ) / (3 * (Y : ℝ)) := by
      apply sum_le_sum
      intro j hj
      have hlarge : (Y : ℝ) ≤ shortcutStep^[j] x := by
        exact_mod_cast hhigh j (mem_range.mp hj)
      exact (shortcutLogCorrection_le _).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    _ = (t : ℝ) / (3 * (Y : ℝ)) := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

private theorem exp_third_sub_one_le_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Real.exp (r / 3) - 1 ≤ r / 2 := by
  have hpos : 0 < 1 + r / 2 := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hle : r / 3 ≤ Real.log (1 + r / 2) := by
    calc
      _ ≤ r / (2 + r) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hr' hr]
      _ = 1 - (1 + r / 2)⁻¹ := by
        field_simp
        ring
      _ ≤ _ := hlog
  have hexp := Real.exp_le_exp.mpr hle
  rw [Real.exp_log hpos] at hexp
  linarith

/-- At a fixed clock and endpoint, high prefixes from multiples of `n`
restrict the spread of the multipliers to `M * H / Y`. -/
theorem firstLanding_multiplier_le {n M Y H t a b : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hY : 0 < Y) (hsize : 2 * H ≤ Y) (ht : t ≤ H)
    (ha₁ : M ≤ a) (ha₂ : a ≤ 2 * M) (hb₁ : M ≤ b) (hb₂ : b ≤ 2 * M) (hab : a ≤ b)
    (haY : ∀ j < t, Y ≤ shortcutStep^[j] (a * n))
    (hbY : ∀ j < t, Y ≤ shortcutStep^[j] (b * n))
    (hit : shortcutStep^[t] (a * n) = shortcutStep^[t] (b * n)) :
    b ≤ a + M * H / Y := by
  let r : ℝ := (H : ℝ) / (Y : ℝ)
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (Y : ℝ))).2
    have hR : (2 : ℝ) * (H : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hsize
    linarith
  have hcap : r / 3 ≤ Real.log (4 / 3 : ℝ) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    norm_num at hlog
    linarith
  have hratio : r / 3 = (H : ℝ) / (3 * (Y : ℝ)) := by dsimp [r]; ring
  have haC : matchedClockCorrection t (a * n) ≤ r / 3 := by
    rw [hratio]
    exact correction_le_of_high_prefix hY ht haY
  have hbC : matchedClockCorrection t (b * n) ≤ r / 3 := by
    rw [hratio]
    exact correction_le_of_high_prefix hY ht hbY
  have haPos : 0 < a * n := Nat.mul_pos (hM.trans_le ha₁) hn
  have hbPos : 0 < b * n := Nat.mul_pos (hM.trans_le hb₁) hn
  have hfactor {u v : ℕ} (hu : u ≤ 2 * M) (hv : M ≤ v) : u * n ≤ 2 * (v * n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right n (by omega)
  have hgrade := shortcutOddCount_eq_of_common_clock_of_factor_two haPos hbPos
    (hfactor ha₂ hb₁) (hfactor hb₂ ha₁) hit (haC.trans hcap) (hbC.trans hcap)
  have hspan := matchedClock_source_span_le (X := 2 * M * n) hbPos haPos
    (Nat.mul_le_mul_right n hb₂) (Nat.mul_le_mul_right n ha₂) (by positivity)
    hit.symm hgrade.symm hbC haC
  have hspan' := (abs_le.mp hspan).2
  push_cast at hspan'
  have hwidth : ((b : ℝ) - (a : ℝ)) * (n : ℝ) ≤
      ((M : ℝ) * (H : ℝ) / (Y : ℝ)) * (n : ℝ) := by
    calc
      _ ≤ 2 * (M : ℝ) * (n : ℝ) * (Real.exp (r / 3) - 1) := by linarith only [hspan']
      _ ≤ 2 * (M : ℝ) * (n : ℝ) * (r / 2) :=
        mul_le_mul_of_nonneg_left (exp_third_sub_one_le_half hr₀ (by linarith)) (by positivity)
      _ = _ := by dsimp [r]; ring
  have hquot := le_of_mul_le_mul_right hwidth (by exact_mod_cast hn : 0 < (n : ℝ))
  rw [← Nat.cast_sub hab] at hquot
  have hmul := (le_div_iff₀ (by positivity : 0 < (Y : ℝ))).1 hquot
  have hnat : (b - a) * Y ≤ M * H := by exact_mod_cast hmul
  have hdiv := (Nat.le_div_iff_mul_le hY).2 hnat
  omega

/-- Count the actual landings after high prefixes of at most `H` steps.
When the clocks are first descents, this counts distinct first landings. -/
theorem firstLanding_card_budget (family : Finset ℕ) (clock : ℕ → ℕ) {n M Y H : ℕ}
    (hn : 0 < n) (hM : 0 < M) (hY : 0 < Y) (hsize : 2 * H ≤ Y)
    (hshell : ∀ a ∈ family, M ≤ a ∧ a ≤ 2 * M) (hclock : ∀ a ∈ family, clock a ≤ H)
    (hhigh : ∀ a ∈ family, ∀ j < clock a, Y ≤ shortcutStep^[j] (a * n)) :
    family.card ≤ (H + 1) * (M * H / Y + 1) *
      (family.image fun a => shortcutStep^[clock a] (a * n)).card := by
  let landing (a : ℕ) := shortcutStep^[clock a] (a * n)
  let key (a : ℕ) := (clock a, landing a)
  let keys := range (H + 1) ×ˢ family.image landing
  have hmap : (family : Set ℕ).MapsTo key keys := by
    intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hclock a ha)), mem_image_of_mem _ ha⟩
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _p ∈ keys, (M * H / Y + 1) := by
      apply sum_le_sum
      intro p _
      let fiber := family.filter fun a => key a = p
      change fiber.card ≤ _
      by_cases hf : fiber.Nonempty
      · let a₀ := fiber.min' hf
        obtain ⟨ha₀, hkey₀⟩ := mem_filter.mp (min'_mem fiber hf)
        have hsub : fiber ⊆ Icc a₀ (a₀ + M * H / Y) := by
          intro a ha
          have horder : a₀ ≤ a := min'_le fiber a ha
          obtain ⟨haf, hkey⟩ := mem_filter.mp ha
          have heq : key a₀ = key a := hkey₀.trans hkey.symm
          have hclockEq : clock a₀ = clock a := congrArg Prod.fst heq
          have hlandEq : landing a₀ = landing a := congrArg Prod.snd heq
          have hupper := firstLanding_multiplier_le hn hM hY hsize (hclock a₀ ha₀)
            (hshell a₀ ha₀).1 (hshell a₀ ha₀).2 (hshell a haf).1 (hshell a haf).2 horder
            (hhigh a₀ ha₀) (fun j hj => hhigh a haf j (hclockEq ▸ hj))
            (by simpa only [landing, ← hclockEq] using hlandEq)
          exact mem_Icc.mpr ⟨horder, hupper⟩
        simpa [Nat.card_Icc, Nat.add_assoc] using card_le_card hsub
      · rw [not_nonempty_iff_eq_empty.mp hf, card_empty]
        exact Nat.zero_le _
    _ = _ := by simp [keys, landing, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- For a deterministic map, distinct first landings below one threshold
force the two incoming prefixes to be disjoint at all pairs of clocks. -/
theorem firstLandings_ne_imp_no_early_meeting {f : ℕ → ℕ} {Y u v i j : ℕ}
    (hi : f^[i] u < Y) (hj : f^[j] v < Y)
    (hu : ∀ k < i, Y ≤ f^[k] u) (hv : ∀ k < j, Y ≤ f^[k] v)
    (hne : f^[i] u ≠ f^[j] v) {s t : ℕ} (hs : s ≤ i) (ht : t ≤ j) :
    f^[s] u ≠ f^[t] v := by
  intro hm
  have halign (k : ℕ) : f^[k + s] u = f^[k + t] v := by
    rw [iterate_add_apply, iterate_add_apply, hm]
  rcases lt_trichotomy (i - s) (j - t) with hlt | heq | hgt
  · have he := halign (i - s)
    rw [Nat.sub_add_cancel hs] at he
    rw [he] at hi
    exact (Nat.not_lt_of_ge (hv _ (by omega))) hi
  · apply hne
    have he := halign (i - s)
    rwa [Nat.sub_add_cancel hs, heq, Nat.sub_add_cancel ht] at he
  · have he := halign (j - t)
    rw [Nat.sub_add_cancel ht] at he
    rw [← he] at hj
    exact (Nat.not_lt_of_ge (hu _ (by omega))) hj

#print axioms firstLanding_multiplier_le
#print axioms firstLanding_card_budget
#print axioms firstLandings_ne_imp_no_early_meeting

end CollatzConjecture.DilationReturns
