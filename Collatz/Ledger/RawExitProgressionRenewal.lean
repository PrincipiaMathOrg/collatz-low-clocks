import Collatz.Ledger.ProgressionAncestry
import Collatz.Ledger.RawExitBlockRenewal

/-! # An all-clock renewal inequality on complete source blocks -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

noncomputable def shortcutHitIndicator (z n : ℕ) : ℝ :=
  if shortcutReachesTarget z n then 1 else 0

private theorem blockProgressionMean_hit_eq_count (z p a J : ℕ) :
    blockProgressionMean (shortcutHitIndicator z) p a J =
      (shortcutProgressionHitCount z a p J : ℝ) / (J : ℝ) := by
  unfold blockProgressionMean shortcutProgressionHitCount shortcutHitIndicator
  rw [Finset.natCast_card_filter]

private theorem oddPredecessorFraction_le_shifted_block (z X m : ℕ) (hz : Odd z) :
    oddPredecessorFraction z X ≤
      blockWindowMean (fun n => if Odd n then shortcutHitIndicator z (shortcutStep^[m] n) else 0) X +
        (2 : ℝ)^(m+1)/(X : ℝ) := by
  unfold oddPredecessorFraction positiveStartsFraction blockWindowMean
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let A := (range X).filter (fun i => Odd (i+1) ∧ reachesTarget z (i+1))
  let B := (range X).filter (fun i => Odd (i+1) ∧ shortcutReachesTarget z (shortcutStep^[m] (i+1)))
  let E := (range X).filter (fun i => ∃ j ≤ m, shortcutStep^[j] (i+1) = z)
  have hsub : A ⊆ B ∪ E := by
    intro i hi
    obtain ⟨hr, ho, ht⟩ := mem_filter.mp hi
    obtain ⟨j, hj⟩ := (shortcutReachesTarget_iff_reachesTarget_of_odd hz).2 ht
    by_cases he : j ≤ m
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,j,he,hj⟩)
    · have ht' : shortcutStep^[j-m] (shortcutStep^[m] (i+1)) = z := by
        rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : m ≤ j)]
      exact mem_union_left _ (mem_filter.mpr ⟨hr,ho,j-m,ht'⟩)
  have hE : E.card ≤ 2^(m+1) := by
    apply le_trans _ (shortcut_hit_by_clock_card_le (X+1) z m)
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hr,j,hj,hz'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hr)), j,hj,hz'⟩
    · intro i _ j _ he
      exact Nat.add_right_cancel he
  have hB : (B.card : ℝ) = ∑ i ∈ range X,
      if Odd (i+1) then shortcutHitIndicator z (shortcutStep^[m] (i+1)) else 0 := by
    unfold B
    rw [Finset.natCast_card_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : Odd (i+1) <;> simp [h,shortcutHitIndicator]
  rw [← hB]
  have hc : A.card ≤ B.card + 2^(m+1) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hE _))
  have hcR : (A.card : ℝ) ≤ (B.card : ℝ) + (2 : ℝ)^(m+1) := by exact_mod_cast hc
  convert hcR using 1
  apply congrArg (fun S : Finset ℕ => (S.card : ℝ))
  ext j
  simp only [A, mem_filter]

/-- A uniform count bound on failed balanced coalescence implies a renewal
inequality for the original odd predecessor fraction. All targets can move
with the cutoff. The coalescence rate is an explicit hypothesis. -/
theorem rawOddExitAncestorFraction_le_progressionRenewal {m s L z : ℕ}
    (hm : 0 < m) (hL : 0 < L) (hz : Odd z) (e : ℕ → ℝ)
    (hFail : ∀ k d : ℕ, d < 3^k → (shortcutBalancedFailureCount s d : ℝ) ≤ (2 : ℝ)^s * e k) :
    let J := L*2^s
    oddPredecessorFraction z (2^m*J) ≤
      blockWindowMean (fun r => if Odd r then
        blockWindowMean (shortcutHitIndicator z) (3^shortcutOddCount m r*J) else 0) (2^m) +
      blockWindowMean (fun r => if Odd r then e (shortcutOddCount m r) +
        (2 : ℝ)^(s+1)/(J : ℝ) else 0) (2^m) +
      (2 : ℝ)^(m+1)/((2^m*J : ℕ) : ℝ) := by
  let J := L*2^s
  have hJ : (0 : ℝ) < J := by dsimp [J]; positivity
  have hshift₁ {k a d : ℕ} (hd : d < 3^k) :
      |blockProgressionMean (shortcutHitIndicator z) (3^k) a J -
        blockProgressionMean (shortcutHitIndicator z) (3^k) (a+d) J| ≤ e k + (2 : ℝ)^(s+1)/(J : ℝ) := by
    have hcop : ((2 : ℕ)^s).Coprime (3^k) :=
      ((by decide : Nat.Coprime 2 3).pow_left s).pow_right k
    have hdif := shortcut_progression_hitCount_difference_le s z a d (3^k) L (by positivity) hcop
    rw [blockProgressionMean_hit_eq_count, blockProgressionMean_hit_eq_count, ← sub_div,
      abs_div, abs_of_pos hJ]
    calc
      _ ≤ ((L : ℝ)*shortcutBalancedFailureCount s d + (2 : ℝ)^(s+1))/(J : ℝ) :=
        div_le_div_of_nonneg_right hdif hJ.le
      _ ≤ ((L : ℝ)*((2 : ℝ)^s*e k) + (2 : ℝ)^(s+1))/(J : ℝ) := by
        apply div_le_div_of_nonneg_right _ hJ.le
        exact add_le_add (mul_le_mul_of_nonneg_left (hFail k d hd) (by positivity : (0 : ℝ) ≤ L)) le_rfl
      _ = _ := by
        rw [add_div, show (J : ℝ) = (L : ℝ)*(2 : ℝ)^s by norm_cast]
        field_simp
  have hshift (k a b : ℕ) (ha : 0 < a) (ha' : a ≤ 3^k) (hb : 0 < b) (hb' : b ≤ 3^k) :
      |blockProgressionMean (shortcutHitIndicator z) (3^k) a J -
        blockProgressionMean (shortcutHitIndicator z) (3^k) b J| ≤ e k + (2 : ℝ)^(s+1)/(J : ℝ) := by
    rcases le_total a b with hab | hba
    · have he := hshift₁ (a := a) (show b-a < 3^k by omega)
      rwa [show a+(b-a)=b by omega] at he
    · rw [abs_sub_comm]
      have he := hshift₁ (a := b) (show a-b < 3^k by omega)
      rwa [show b+(a-b)=a by omega] at he
  have hrenew := shortcut_odd_fullBlock_renewal_bound hm J (shortcutHitIndicator z)
    (fun k => e k + (2 : ℝ)^(s+1)/(J : ℝ)) hshift
  have hraw := oddPredecessorFraction_le_shifted_block z (2^m*J) m hz
  linarith only [hraw, (abs_le.mp hrenew).2]

#print axioms rawOddExitAncestorFraction_le_progressionRenewal

end CollatzConjecture
