import Collatz.Ledger.LastExitSynchronization

/-! Counting genuine landing labels after early descent, with one exceptional
set across all synchronization bins. -/

namespace CollatzConjecture

open Function

/-- A successful descent changes the number of labels in a bin by at most
the largest landing fibre. The source and landing use the same bin label. -/
theorem lateDescent_bin_card_le_landing_card {α β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (A : Finset α) (B : Finset β) (landing : α → β) (srcBin : α → ι) (dstBin : β → ι)
    {M : ℕ} (hland : ∀ x ∈ A, landing x ∈ B)
    (hbin : ∀ x ∈ A, dstBin (landing x) = srcBin x)
    (hfiber : ∀ y ∈ B, (A.filter fun x => landing x = y).card ≤ M) (j : ι) :
    (A.filter fun x => srcBin x = j).card ≤ M * (B.filter fun y => dstBin y = j).card := by
  let A' := A.filter fun x => srcBin x = j
  let B' := B.filter fun y => dstBin y = j
  change A'.card ≤ M * B'.card
  have hmap : (A' : Set α).MapsTo landing B' := by
    intro x hx
    obtain ⟨hxA, hxj⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hland x hxA, (hbin x hxA).trans hxj⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _y ∈ B', M := by
      apply Finset.sum_le_sum
      intro y hy
      have hyB := (Finset.mem_filter.mp hy).1
      apply (Finset.card_le_card ?_).trans (hfiber y hyB)
      intro x hx
      obtain ⟨hx', hxy⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, hxy⟩
    _ = M * B'.card := by simp [Nat.mul_comm]

/-- The same set of failed descents supplies a single total error budget,
even when the bins were chosen after the source sample. -/
theorem lateDescent_sum_bad_bin_card_le {α ι : Type*} [DecidableEq ι]
    (E : Finset α) (J : Finset ι) (bin : α → ι) :
    (∑ j ∈ J, (E.filter fun x => bin x = j).card) ≤ E.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- In the rational-power test, keeping at least half the labels preserves
the score through the stated factor, provided the pair count only decreases. -/
theorem lateDescent_score_pow_le_majority {C c R K k : ℝ} {a d : ℕ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hR : 0 < R) (hk : 0 < k) (hK : k ≤ K)
    (hhalf : C ≤ 2 * c) :
    C ^ (2 * d - a) / (R ^ a * K ^ (d - a)) ≤
      2 ^ (2 * d - a) * (c ^ (2 * d - a) / (R ^ a * k ^ (d - a))) := by
  have hkK := hk.trans_le hK
  calc
    _ ≤ (2 * c) ^ (2 * d - a) / (R ^ a * K ^ (d - a)) := by gcongr
    _ ≤ (2 * c) ^ (2 * d - a) / (R ^ a * k ^ (d - a)) := by gcongr
    _ = _ := by rw [mul_pow, mul_div_assoc]

/-- Any actual visit at or below the lower boundary preserves the late
synchronization interval. This applies to a successful first low landing. -/
theorem lateDescent_interval_iff_of_low_visit {f : ℕ → ℕ} {a b y t X Y : ℕ}
    (ht : f^[t] b = y) (hy : y ≤ X) :
    ((∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ Y) ∧
      ¬ (∃ i j, f^[i] a = f^[j] b ∧ f^[i] a ≤ X)) ↔
    ((∃ i j, f^[i] a = f^[j] y ∧ f^[i] a ≤ Y) ∧
      ¬ (∃ i j, f^[i] a = f^[j] y ∧ f^[i] a ≤ X)) := by
  constructor
  · rintro ⟨hY, hX⟩
    have hoff (i : ℕ) (he : f^[i] a = y) : False :=
      hX ⟨i, t, he.trans ht.symm, he.symm ▸ hy⟩
    exact ⟨(commonState_below_iff_after_offRay_visit ht hoff).mp hY,
      fun h => hX ((commonState_below_iff_after_offRay_visit ht hoff).mpr h)⟩
  · rintro ⟨hY, hX⟩
    have hoff (i : ℕ) (he : f^[i] a = y) : False :=
      hX ⟨i, 0, by simpa using he, he.symm ▸ hy⟩
    exact ⟨(commonState_below_iff_after_offRay_visit ht hoff).mpr hY,
      fun h => hX ((commonState_below_iff_after_offRay_visit ht hoff).mp h)⟩

/-- A level set of a weighted sum of bin vectors is covered by the level
sets of the individual vectors when their allocated thresholds cost less. -/
theorem lateDescent_threshold_card_le_sum {ι κ : Type*} [DecidableEq ι]
    (J : Finset ι) (I : Finset κ) (x : ι → ℝ) (w level : κ → ℝ) (z : κ → ι → ℝ)
    {s : ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hx : ∀ j ∈ J, x j ≤ ∑ i ∈ I, w i * z i j)
    (hlevel : (∑ i ∈ I, w i * level i) < s) :
    (J.filter fun j => s ≤ x j).card ≤ ∑ i ∈ I, (J.filter fun j => level i ≤ z i j).card := by
  classical
  refine (Finset.card_le_card (t := I.biUnion fun i => J.filter fun j => level i ≤ z i j)
    ?_).trans Finset.card_biUnion_le
  intro j hj
  obtain ⟨hjJ, hsj⟩ := Finset.mem_filter.mp hj
  apply Finset.mem_biUnion.mpr
  by_contra hn
  have hb : (∑ i ∈ I, w i * z i j) ≤ ∑ i ∈ I, w i * level i := by
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact le_of_not_ge (fun h => hn ⟨i, hi, Finset.mem_filter.mpr ⟨hjJ, h⟩⟩)
  exact (not_lt_of_ge (hsj.trans ((hx j hjJ).trans hb))) hlevel

/-- Changing the exponent changes the level score by a computable factor
at the same threshold and with the same occupied bins. -/
theorem lateDescent_threshold_factor_of_exponent_change {p q s L : ℝ} {k : ℕ}
    (hs : 0 < s) (hL : L ≤ s ^ (q - p)) :
    L * (s ^ p * (k : ℝ)) ≤ s ^ q * (k : ℝ) := by
  have he : s ^ (q - p) * s ^ p = s ^ q := by rw [← Real.rpow_add hs]; congr 1; ring
  have hnon : 0 ≤ s ^ p * (k : ℝ) := mul_nonneg (Real.rpow_nonneg hs.le p) (Nat.cast_nonneg k)
  simpa only [← mul_assoc, he] using (mul_le_mul_of_nonneg_right hL hnon)

#print axioms lateDescent_bin_card_le_landing_card
#print axioms lateDescent_sum_bad_bin_card_le
#print axioms lateDescent_score_pow_le_majority
#print axioms lateDescent_interval_iff_of_low_visit
#print axioms lateDescent_threshold_card_le_sum
#print axioms lateDescent_threshold_factor_of_exponent_change

end CollatzConjecture
