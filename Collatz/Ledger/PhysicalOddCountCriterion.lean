import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.ShortcutLandingBudgetOddCount

/-! # A deterministic small-state test from the physical odd count -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Classical Topology

/-- If the odd count is too small to support the accumulated affine gain
above the cutoff, the prefix must have an actual odd input at that cutoff. -/
theorem exists_low_odd_input_of_shortcut_oddCount_le {n Y m R : ℕ} {p : ℝ}
    (hn : 0 < n) (hnY : n ≤ Y)
    (hc : (shortcutOddCount m n : ℝ) ≤ p * m)
    (hgap : p * m * Real.log 3 <
      (m : ℝ) * Real.log 2 - Real.log (Y : ℝ) - m / (3 * ((R : ℝ) + 1))) :
    ∃ j < m, Odd (shortcutStep^[j] n) ∧ shortcutStep^[j] n ≤ R := by
  by_contra! h
  have hpositive (j : ℕ) : 0 < shortcutStep^[j] n := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate j n
    exact hi ▸ iterate_collatzStep_pos hn i
  have hq : shortcutPrefixCorrection m n ≤ m / (3 * ((R : ℝ) + 1)) := by
    unfold shortcutPrefixCorrection
    calc
      _ ≤ ∑ _j ∈ range m, 1 / (3 * ((R : ℝ) + 1)) := by
        apply sum_le_sum
        intro j hj
        by_cases he : Even (shortcutStep^[j] n)
        · rw [shortcutLogCorrection, ite_eq_left he]
          positivity
        · have hgt := h j (mem_range.mp hj) (Nat.not_even_iff_odd.mp he)
          have hh : (R : ℝ) + 1 ≤ shortcutStep^[j] n := by
            exact_mod_cast Nat.succ_le_of_lt hgt
          have hp : (0 : ℝ) < 3 * ((R : ℝ) + 1) := by positivity
          exact (shortcutLogCorrection_le _).trans
            (div_le_div_of_nonneg_left zero_le_one hp (mul_le_mul_of_nonneg_left hh (by norm_num)))
      _ = _ := by simp [div_eq_mul_inv]
  have hK := shortcut_oddCount_log_lower_of_height_correction hn hnY Nat.one_pos
    (hpositive m) hq
  rw [Nat.cast_one, Real.log_one, add_zero] at hK
  exact (not_lt_of_ge (hK.trans (mul_le_mul_of_nonneg_right hc
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))))) hgap

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem shortcut_small_endpoint_after_128 :
    ∀ n : Fin 101, n.val = 0 ∨ shortcutStep^[128] n.val = 1 ∨ shortcutStep^[128] n.val = 2 := by
  intro n
  fin_cases n <;> decide

/-- The finite low set used for the odd-count threshold reaches one. -/
theorem reachesOne_of_pos_le_one_hundred {n : ℕ} (hn : 0 < n) (hR : n ≤ 100) :
    ReachesOne n := by
  obtain hzero | hone | htwo := shortcut_small_endpoint_after_128 ⟨n, by omega⟩
  · exact (hn.ne' hzero).elim
  · exact (reachesOne_iff_shortcut n).2 ⟨128, hone⟩
  · apply (reachesOne_iff_shortcut n).2
    refine ⟨129, ?_⟩
    rw [show 129 = 128 + 1 by decide, Nat.add_comm, iterate_add_apply, htwo]
    decide

private theorem eventually_shortcut_oddCount_six_log_margin :
    ∀ᶠ Y : ℕ in atTop, (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) * Real.log 3 <
      (6 * Y.log2 : ℕ) * Real.log 2 - Real.log (Y : ℝ) -
        (6 * Y.log2 : ℕ) / (3 * ((100 : ℝ) + 1)) := by
  let c := 5 * Real.log 2 - (78 / 25 : ℝ) * Real.log 3 - 2 / 101
  have hc : 0 < c := by
    have hpow : (3 : ℝ)^41 ≤ (2 : ℝ)^65 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at hlog h3
    dsimp [c]
    linarith only [hlog, h3]
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.log 2 / c)
  filter_upwards [eventually_ge_atTop (2^K : ℕ)] with Y hY
  have hYpos : 0 < Y := (Nat.pow_pos (by decide : 0 < 2)).trans_le hY
  have hK' : K ≤ Y.log2 := (Nat.le_log2 hYpos.ne').2 hY
  have hpow : Y ≤ 2 ^ (Y.log2 + 1) := by
    apply le_of_lt
    exact lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((Nat.le_log2 hYpos.ne').2 h)
  have hlogY := Real.log_le_log (by exact_mod_cast hYpos : (0 : ℝ) < Y)
    (by exact_mod_cast hpow : (Y : ℝ) ≤ (2 : ℝ) ^ (Y.log2+1))
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlogY
  have hKr : (K : ℝ) ≤ Y.log2 := by exact_mod_cast hK'
  have hL : Real.log 2 < (Y.log2 : ℝ) * c := (div_lt_iff₀ hc).1 (hK.trans_le hKr)
  dsimp [c] at hL
  push_cast
  linarith only [hL, hlogY]

/-- A low odd count at six times the binary rank certifies convergence on
every sufficiently large source sample. The finite check only uses labels
at most one hundred. -/
theorem eventually_reachesOne_of_shortcut_oddCount_six_log_le :
    ∀ᶠ Y : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y →
      (shortcutOddCount (6 * Y.log2) n : ℝ) ≤ (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) →
      ReachesOne n := by
  filter_upwards [eventually_shortcut_oddCount_six_log_margin] with Y hgap
  intro n hn hY hk
  obtain ⟨j, _, hodd, hsmall⟩ := exists_low_odd_input_of_shortcut_oddCount_le hn hY hk hgap
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut _).1 (reachesOne_of_pos_le_one_hundred hodd.pos hsmall)
  exact (reachesOne_iff_shortcut n).2 ⟨i+j, by rwa [iterate_add_apply]⟩

private theorem positiveStartsFraction_mono_on_range {P Q : ℕ → Prop} (Y : ℕ)
    (h : ∀ j, 0 < j → j ≤ Y → P j → Q j) :
    positiveStartsFraction P Y ≤ positiveStartsFraction Q Y := by
  classical
  unfold positiveStartsFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsubset : (range Y).filter (fun j => P (j + 1)) ⊆ (range Y).filter (fun j => Q (j + 1)) := by
    intro j hj
    obtain ⟨hmem, hP⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hmem, h (j+1) (by omega) (mem_range.mp hmem) hP⟩
  exact_mod_cast card_le_card hsubset

/-- A cofinal density-zero bound for the physical 52 percent odd-count tail
at six times the binary rank implies the full conjecture. This uses the
formal predecessor-density theorem and the finite check above. -/
theorem collatz_of_cofinally_small_physical_oddCount_tail
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ N₀ : ℕ, ∃ Y ≥ N₀,
      positiveStartsFraction (fun n =>
        (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) ≤ shortcutOddCount (6 * Y.log2) n) Y < δ)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_arbitrarily_small_badStartFraction positiveUnitPredecessorMass_fromMazur _ n hn
  obtain ⟨A, hA⟩ := eventually_atTop.mp eventually_reachesOne_of_shortcut_oddCount_six_log_le
  intro δ hδ N₀
  obtain ⟨Y, hY, htail⟩ := hsmall δ hδ (max N₀ A)
  refine ⟨Y, (le_max_left _ _).trans hY, lt_of_le_of_lt ?_ htail⟩
  apply positiveStartsFraction_mono_on_range Y
  intro j hj hjY hbad
  exact le_of_lt (lt_of_not_ge (fun h =>
    hbad (hA Y ((le_max_right _ _).trans hY) j hj hjY h)))

private noncomputable def positivePrefixCount (P : ℕ → Prop) (Y : ℕ) : ℕ :=
  ((range Y).filter (fun j => P (j+1))).card

private theorem positivePrefixCount_le (P : ℕ → Prop) (Y : ℕ) :
    positivePrefixCount P Y ≤ Y :=
  (card_filter_le _ _).trans_eq (card_range Y)

private theorem positivePrefixCount_le_add_shell {P Q : ℕ → Prop} {Y L : ℕ}
    (h : ∀ j, L < j → j ≤ Y → P j → Q j) :
    positivePrefixCount P Y ≤ positivePrefixCount P L +
      ((Ico L Y).filter (fun j => Q (j+1))).card := by
  classical
  unfold positivePrefixCount
  have hs : ((range Y).filter (fun j => P (j+1))) ⊆
      ((range L).filter (fun j => P (j+1))) ∪ ((Ico L Y).filter (fun j => Q (j+1))) := by
    intro j hj
    obtain ⟨hm, hp⟩ := mem_filter.mp hj
    apply mem_union.mpr
    by_cases hjL : j < L
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hjL, hp⟩)
    · have hjY := mem_range.mp hm
      exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hjY⟩,
        h (j+1) (by omega) (by omega) hp⟩)
  exact (card_le_card hs).trans (card_union_le _ _)

/-- Density zero in each sufficiently large factor-four shell also suffices.
The index `j` in the shell represents the actual start `j+1`. -/
theorem collatz_of_eventually_small_physical_oddCount_shell
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop,
      (((Ico (Y/4) Y).filter (fun j =>
        (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) ≤ shortcutOddCount (6 * Y.log2) (j+1))).card : ℝ)
        ≤ δ * Y)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  apply collatz_of_arbitrarily_small_badStartFraction positiveUnitPredecessorMass_fromMazur _ n hn
  intro ε hε N₀
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (eventually_reachesOne_of_shortcut_oddCount_six_log_le.and (hsmall (ε/4) (by positivity)))
  let P := fun x : ℕ => ¬ ReachesOne x
  have hpre (Y : ℕ) : (positivePrefixCount P Y : ℝ) ≤ (ε/2) * Y + A := by
    induction Y using Nat.strong_induction_on with
    | ind Y ih =>
      by_cases hYA : Y ≤ A
      · have hc := positivePrefixCount_le P Y
        have hcast : (positivePrefixCount P Y : ℝ) ≤ A := by exact_mod_cast hc.trans hYA
        linarith [mul_nonneg (show 0 ≤ ε / 2 by positivity) (show 0 ≤ (Y : ℝ) by positivity)]
      · have hlarge : A ≤ Y := by omega
        have hlow : Y/4 < Y := by omega
        have hlt (j : ℕ) (hj : Y/4 < j) (hjY : j ≤ Y) (hbad : P j) :
            (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) ≤ shortcutOddCount (6 * Y.log2) j := by
          exact le_of_lt (lt_of_not_ge (fun hk => hbad ((hA Y hlarge).1 j (by omega) hjY hk)))
        have hs := positivePrefixCount_le_add_shell hlt
        have hsR : (positivePrefixCount P Y : ℝ) ≤ (positivePrefixCount P (Y/4) : ℝ) +
            (((Ico (Y/4) Y).filter (fun j =>
              (13 / 25 : ℝ) * (6 * Y.log2 : ℕ) ≤ shortcutOddCount (6 * Y.log2) (j+1))).card : ℝ) :=
          by exact_mod_cast hs
        have hquarter : ((Y/4 : ℕ) : ℝ) ≤ (Y : ℝ) / 4 := by
          have hfour : (Y/4 : ℕ) * 4 ≤ Y := Nat.div_mul_le_self _ _
          exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by exact_mod_cast hfour)
        have heps := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ ε/2)
        nlinarith only [hsR, ih (Y/4) hlow, (hA Y hlarge).2, heps,
          mul_nonneg hε.le (show 0 ≤ (Y : ℝ) by positivity)]
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * (A : ℝ) / ε)
  let Y := max B (max N₀ 1)
  have hYpos : (0 : ℝ) < Y := by
    exact_mod_cast (show 0 < Y by dsimp [Y]; omega)
  have hgrowth : 2 * (A : ℝ) < (Y : ℝ) * ε := by
    apply (div_lt_iff₀ hε).1
    exact hB.trans_le (by exact_mod_cast (le_max_left B (max N₀ 1)))
  refine ⟨Y, (le_max_left N₀ 1).trans (le_max_right _ _), ?_⟩
  change (positivePrefixCount P Y : ℝ) / (Y : ℝ) < ε
  exact (div_lt_iff₀ hYpos).2 (by nlinarith only [hpre Y, hgrowth])

#print axioms exists_low_odd_input_of_shortcut_oddCount_le
#print axioms reachesOne_of_pos_le_one_hundred
#print axioms eventually_reachesOne_of_shortcut_oddCount_six_log_le
#print axioms collatz_of_cofinally_small_physical_oddCount_tail
#print axioms collatz_of_eventually_small_physical_oddCount_shell

end CollatzConjecture
