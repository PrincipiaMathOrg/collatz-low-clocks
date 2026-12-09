import Collatz.Ledger.ShortcutDualFlux
import Collatz.Ledger.ShortcutDirichletTriples
import Collatz.Ledger.ShortcutFirstOddRelocation

/-! # Simultaneous removal of first-odd relocation packets -/

namespace CollatzConjecture

open Finset Function

private def firstOddRelocationParameters (R : ℕ) : Finset (ℕ × ℕ) :=
  ((range (R + 1)).product (range (R + 1))).filter fun q =>
    shortcutFirstOddRelocationStart q.1 q.2 0 ≤ R ∧
      shortcutFirstOddRelocationStart q.1 q.2 0 % 3 = 2

/-- All starts in the packets whose positive largest member belongs to the cutoff. -/
def firstOddRelocationUsed (R : ℕ) : Finset ℕ :=
  ((firstOddRelocationParameters R).product univ).image fun q =>
    shortcutFirstOddRelocationStart q.1.1 q.1.2 q.2

/-- Every cutoff-positive start of the form with odd exponent at least five
is removed, including at the last label of the cutoff. -/
theorem mem_firstOddRelocationUsed_of_shape {R k u : ℕ}
    (hR : 2 ^ k * (32 * u + 21) ≤ R) (hr : (2 ^ k * (32 * u + 21)) % 3 = 2) :
    2 ^ k * (32 * u + 21) ∈ firstOddRelocationUsed R := by
  unfold firstOddRelocationUsed
  have hpow : 0 < (2 : ℕ) ^ k := by positivity
  have hk : k ≤ R := (Nat.lt_two_pow_self (n := k)).le.trans
    ((Nat.le_mul_of_pos_right _ (by omega)).trans hR)
  have hu : u ≤ R := (show u ≤ 32 * u + 21 by omega).trans
    ((Nat.le_mul_of_pos_left _ hpow).trans hR)
  have hk' : k < R + 1 := by omega
  have hu' : u < R + 1 := by omega
  apply mem_image.mpr
  refine ⟨((k, u), 0), mem_product.mpr ⟨?_, mem_univ _⟩, ?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr hk', mem_range.mpr hu'⟩, ?_⟩
    exact ⟨hR, hr⟩
  · exact shortcutFirstOddRelocationStart_zero k u

private theorem firstOddRelocation_packet_sum_nonpos {p : ℕ → ℝ} {s : ℝ}
    (hnonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 ≤ s)
    {k u : ℕ} (hr : ((2 : ℕ) ^ k * (32 * u + 21)) % 3 = 2) :
    (∑ i : Fin 3, p (shortcutFirstOddRelocationStart k u i) *
      shortcutDualReward s (shortcutFirstOddRelocationStart k u i)) ≤ 0 := by
  obtain ⟨⟨hl, hkl⟩, ⟨hm, hkm⟩, ⟨hn, hkn⟩⟩ := shortcut_firstOddRelocation_paths k u
  obtain ⟨hlp, hlm, hmn, _, _, hmres, hlres⟩ := shortcut_firstOddRelocation_geometry k u
  have hlr : ((2 : ℕ) ^ k * (32 * u + 16)) % 3 ≠ 2 := fun h => hlres (h.trans hr.symm)
  have hmr : ((2 : ℕ) ^ k * (32 * u + 20)) % 3 ≠ 2 := fun h => hmres (h.trans hr.symm)
  have hterm := stationaryDirichletTerm_two_mul_le_of_largest_balanced_triple hp hlp
    (hlp.trans hlm) (hlm.le.trans hmn.le) hmn.le (hnonneg _) hs
    (hl.trans hn.symm) (hm.trans hn.symm) (hkl.trans hkn.symm) (hkm.trans hkn.symm)
  simp only [Fin.sum_univ_three, shortcutFirstOddRelocationStart_zero,
    shortcutFirstOddRelocationStart_one, shortcutFirstOddRelocationStart_two,
    shortcutDualReward, hr, hmr, hlr, ite_eq_left, ite_false]
  calc
    _ = (1 / 3 : ℝ) * (2 * stationaryDirichletTerm p s (2 ^ k * (32 * u + 21)) -
        stationaryDirichletTerm p s (2 ^ k * (32 * u + 16)) -
        stationaryDirichletTerm p s (2 ^ k * (32 * u + 20))) := by
      simp only [stationaryDirichletTerm]
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hterm])

set_option maxHeartbeats 800000 in
/-- Removing the disjoint high-exponent packets can only increase the finite
signed reward. The remaining positive labels have no high-exponent shape. -/
theorem shortcutDualReward_sum_le_after_firstOddRelocation {p : ℕ → ℝ} {s : ℝ}
    (hnonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (hs : 1 ≤ s) (R : ℕ) :
    (∑ n ∈ Icc 1 R, p n * shortcutDualReward s n) ≤
      ∑ n ∈ Icc 1 R \ firstOddRelocationUsed R, p n * shortcutDualReward s n := by
  let f (n : ℕ) := p n * shortcutDualReward s n
  have hspec {q : ℕ × ℕ} (hq : q ∈ firstOddRelocationParameters R) :
      shortcutFirstOddRelocationStart q.1 q.2 0 ≤ R ∧
        ((2 : ℕ) ^ q.1 * (32 * q.2 + 21)) % 3 = 2 := (mem_filter.mp hq).2
  have hsubset : firstOddRelocationUsed R ⊆ Icc 1 R := by
    intro n hn
    obtain ⟨⟨⟨k, u⟩, j⟩, hmem, rfl⟩ := mem_image.mp hn
    have hR := (hspec (mem_product.mp hmem).1).1
    change shortcutFirstOddRelocationStart k u 0 ≤ R at hR
    obtain ⟨hlp, hlm, hmn, _, _, _, _⟩ := shortcut_firstOddRelocation_geometry k u
    rw [shortcutFirstOddRelocationStart_zero] at hR
    change shortcutFirstOddRelocationStart k u j ∈ Icc 1 R
    fin_cases j
    · change shortcutFirstOddRelocationStart k u 0 ∈ Icc 1 R
      rw [shortcutFirstOddRelocationStart_zero, mem_Icc]
      exact ⟨Nat.succ_le_of_lt (hlp.trans (hlm.trans hmn)), hR⟩
    · change shortcutFirstOddRelocationStart k u 1 ∈ Icc 1 R
      rw [shortcutFirstOddRelocationStart_one, mem_Icc]
      exact ⟨Nat.succ_le_of_lt (hlp.trans hlm), hmn.le.trans hR⟩
    · change shortcutFirstOddRelocationStart k u 2 ∈ Icc 1 R
      rw [shortcutFirstOddRelocationStart_two, mem_Icc]
      exact ⟨Nat.succ_le_of_lt hlp, (hlm.trans hmn).le.trans hR⟩
  have hinj : Set.InjOn (fun q : (ℕ × ℕ) × Fin 3 =>
      shortcutFirstOddRelocationStart q.1.1 q.1.2 q.2)
      ↑((firstOddRelocationParameters R).product (univ : Finset (Fin 3))) := by
    rintro ⟨⟨k, u⟩, i⟩ hi ⟨⟨l, v⟩, j⟩ hj hij
    obtain ⟨rfl, rfl, rfl⟩ := shortcutFirstOddRelocation_rightResidueTwo_injective
      (hspec (mem_product.mp hi).1).2 (hspec (mem_product.mp hj).1).2 hij
    rfl
  have hused : (∑ n ∈ firstOddRelocationUsed R, f n) ≤ 0 := by
    unfold firstOddRelocationUsed
    rw [sum_image (fun _ hi _ hj he => hinj hi hj he)]
    change (∑ q ∈ firstOddRelocationParameters R ×ˢ (univ : Finset (Fin 3)),
      f (shortcutFirstOddRelocationStart q.1.1 q.1.2 q.2)) ≤ 0
    rw [sum_product]
    apply sum_nonpos
    intro q hq
    simpa only [f] using firstOddRelocation_packet_sum_nonpos hnonneg hp hs (hspec hq).2
  change (∑ n ∈ Icc 1 R, f n) ≤ ∑ n ∈ Icc 1 R \ firstOddRelocationUsed R, f n
  calc
    _ = (∑ n ∈ Icc 1 R \ firstOddRelocationUsed R, f n) +
        ∑ n ∈ firstOddRelocationUsed R, f n := (sum_sdiff (f := f) hsubset).symm
    _ ≤ _ := add_le_of_nonpos_right hused

#print axioms mem_firstOddRelocationUsed_of_shape
#print axioms shortcutDualReward_sum_le_after_firstOddRelocation

end CollatzConjecture
