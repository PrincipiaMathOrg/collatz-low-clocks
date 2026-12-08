import Collatz.Community.Ledger.QuantitativeOrbitSparsity
import Mathlib
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Collatz.Community.Ledger.InitialSiblingDepth

/-! Uniform power sparsity for the union of all positive shortcut cycles.
The large-deviation estimate and low-count contraction are taken from
QuantitativeOrbitSparsity. A common time shift is injective on periodic states
even when their return periods differ, so the induction works across cycles. -/

namespace CollatzConjecture.PeriodicOrbitSparsity

open Function Finset QuantitativeOrbitSparsity

private theorem rational_power_identity (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) ^ d = x ^ (d - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_mul_cancel₀ _ hdn, Real.rpow_natCast]

private theorem rational_power_bound (d : ℕ) (hd : 0 < d)
    {x C y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y)
    (hp : x ^ d ≤ C ^ d * y ^ (d - 1)) :
    x ≤ C * y ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  apply le_of_pow_le_pow_left₀ hd.ne'
    (mul_nonneg hC (Real.rpow_nonneg hy _))
  rw [mul_pow, rational_power_identity d hd y hy]
  exact hp

private theorem half_power_bound {x : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ (21 / 22 : ℝ) ≤ (3 / 4 : ℝ) * x ^ (21 / 22 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (22 : ℕ) ≠ 0)
    (by positivity : 0 ≤ (3 / 4 : ℝ) * x ^ (21 / 22 : ℝ))
  have h1 := rational_power_identity 22 (by decide) (x / 2) (by positivity)
  have h2 := rational_power_identity 22 (by decide) x hx
  norm_num only at h1 h2
  rw [h1, mul_pow, h2, div_pow]
  have hnum : (1 / 2 : ℝ) ^ 21 ≤ (3 / 4 : ℝ) ^ 22 := by norm_num
  have hh := mul_le_mul_of_nonneg_right hnum (pow_nonneg hx 21)
  simpa only [div_pow, one_pow, one_div, div_eq_mul_inv, one_mul, inv_pow, mul_comm] using hh

/-- Simultaneous sparsity for every finite collection of positive periodic
labels below a height threshold, allowing unrelated positive return clocks. -/
theorem periodic_set_card_le (M : ℕ) (S : Finset ℕ) (hn : ∀ n ∈ S, 0 < n)
    (hp : ∀ n ∈ S, ∃ k : ℕ, 0 < k ∧ shortcutStep^[k] n = n)
    (hbound : ∀ n ∈ S, n ≤ M) :
    (S.card : ℝ) ≤ 4096 * (M : ℝ) ^ (21 / 22 : ℝ) := by
  induction M using Nat.strong_induction_on generalizing S with
  | ind M ih =>
    have htriv : S.card ≤ M := by
      have hs : S ⊆ Icc 1 M := fun n h => mem_Icc.mpr ⟨hn n h, hbound n h⟩
      simpa using card_le_card hs
    by_cases hzero : M = 0
    · subst M
      have hs : S.card = 0 := by omega
      simp [hs, Real.zero_rpow (by norm_num : (21 / 22 : ℝ) ≠ 0)]
    have hM : 0 < M := by omega
    by_cases hsmall : M < 256 ^ 32
    · have hC : (M : ℝ) ≤ (4096 : ℝ) ^ 22 := by
        have hh : (M : ℝ) ≤ (256 : ℝ) ^ 32 := by exact_mod_cast hsmall.le
        exact hh.trans (by norm_num)
      have hpow : (M : ℝ) ^ 22 ≤ 4096 ^ 22 * (M : ℝ) ^ 21 := by
        calc
          _ = (M : ℝ) ^ 21 * M := by ring
          _ ≤ (M : ℝ) ^ 21 * 4096 ^ 22 :=
            mul_le_mul_of_nonneg_left hC (by positivity)
          _ = _ := by ring
      have hp := rational_power_bound 22 (by decide) (by norm_num : (0 : ℝ) ≤ 4096)
        (Nat.cast_nonneg M) hpow
      exact (Nat.cast_le.mpr htriv).trans (by simpa using hp)
    let m := Nat.log 256 M
    have hscale : 256 ^ m ≤ M := Nat.pow_log_le_self _ hzero
    have hupper : M < 256 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) M
    have hm : 32 ≤ m :=
      (Nat.le_log_iff_pow_le (by decide) hzero).mpr (by omega)
    let Bad := S.filter (fun t => 5 * m < shortcutOddCount (8 * m) t)
    let Good := S.filter (fun t => ¬5 * m < shortcutOddCount (8 * m) t)
    have hbad : (Bad.card : ℝ) ≤ 8 * (M : ℝ) ^ (21 / 22 : ℝ) := by
      have hcard : Bad.card ≤ ((range (M + 1)).filter
          (fun n => 5 * m < shortcutOddCount (8 * m) n)).card := by
        apply card_le_card
        intro n h
        obtain ⟨hn, hcount⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound n hn)), hcount⟩
      have hsR : (2 : ℝ) ^ (8 * m) ≤ M := by
        have he : (2 : ℕ) ^ (8 * m) = 256 ^ m := by rw [pow_mul]; norm_num
        exact_mod_cast (he ▸ hscale)
      have h3 : (M : ℝ) + 1 + 2 ^ (8 * m) ≤ 3 * M := by
        have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
        linarith
      have hfinite : (Bad.card : ℝ) ≤ 3 * M * (777 / 1000 : ℝ) ^ m :=
        (Nat.cast_le.mpr hcard).trans ((small_oddCount_card m (M + 1)).trans (by
          push_cast
          exact mul_le_mul_of_nonneg_right h3 (by positivity)))
      have hp := tail_envelope_to_power 22 m (by decide)
        (Nat.cast_nonneg M) (by norm_num : (0 : ℝ) ≤ 256)
        (by norm_num : (0 : ℝ) ≤ 777 / 1000)
        (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 8)
        (show (M : ℝ) ≤ (256 : ℝ) ^ (m + 1) by exact_mod_cast hupper.le)
        (by norm_num : (256 : ℝ) * (777 / 1000 : ℝ) ^ 22 ≤ 1) (by norm_num : (3 : ℝ) ^ 22 * 256 ≤ 8 ^ 22)
      exact hfinite.trans (by simpa using hp)
    let T := Good.image (shortcutStep^[8 * m])
    have hTcard : T.card = Good.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      obtain ⟨a, ha, hxa⟩ := hp x (mem_filter.mp hx).1
      obtain ⟨b, hb, hyb⟩ := hp y (mem_filter.mp hy).1
      have px : IsPeriodicPt shortcutStep a x := hxa
      have py : IsPeriodicPt shortcutStep b y := hyb
      exact (px.iterate _).eq_of_apply_eq (py.iterate _) ha hb he
    have hgood : (Good.card : ℝ) ≤ 4096 * ((M / 2 : ℕ) : ℝ) ^ (21 / 22 : ℝ) := by
      rw [← hTcard]
      apply ih (M / 2) (Nat.div_lt_self hM (by decide)) T
      · intro n hmem
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hmem
        exact shortcut_iterate_pos (hn x (mem_filter.mp hx).1) _
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        obtain ⟨a, ha, hxa⟩ := hp x (mem_filter.mp hx).1
        exact ⟨a, ha, (show IsPeriodicPt shortcutStep a x from hxa).apply_iterate _⟩
      · intro n hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        obtain ⟨hxS, hxG⟩ := mem_filter.mp hx
        exact small_low_count_contract hm hscale (hbound x hxS) (Nat.le_of_not_gt hxG)
    have hhalf : ((M / 2 : ℕ) : ℝ) ^ (21 / 22 : ℝ) ≤
        (3 / 4 : ℝ) * (M : ℝ) ^ (21 / 22 : ℝ) := by
      have hdiv : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        have hh : (2 : ℝ) * (M / 2 : ℕ) ≤ M := by
          exact_mod_cast (show 2 * (M / 2) ≤ M from Nat.mul_div_le _ _)
        simpa only [mul_comm] using hh
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv (by norm_num)).trans
        (half_power_bound (Nat.cast_nonneg M))
    have hparts : (Bad.card : ℝ) + Good.card = S.card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S)
        (fun t => 5 * m < shortcutOddCount (8 * m) t))
    have hp0 : 0 ≤ (M : ℝ) ^ (21 / 22 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hgood' := hgood.trans (mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 4096))
    linarith only [hbad, hgood', hparts, hp0]


end CollatzConjecture.PeriodicOrbitSparsity

namespace CollatzConjecture.CycleHarmonicTail

open Finset

/-- Absolute constant for the dyadic summation of the orbit counting bound. -/
noncomputable def tailConstant : ℝ :=
  (4096 * (2 : ℝ) ^ (21 / 22 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 22) : ℝ))

private theorem ratio_lt : (2 : ℝ) ^ (-(1 / 22) : ℝ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem tailConstant_pos : 0 < tailConstant := by
  unfold tailConstant
  exact div_pos (by positivity) (sub_pos.mpr ratio_lt)

private theorem tailConstant_eq :
    4096 * (2 : ℝ) ^ (21 / 22 : ℝ) + tailConstant * (2 : ℝ) ^ (-(1/22) : ℝ) =
    tailConstant := by
  have h : tailConstant * (1 - (2 : ℝ) ^ (-(1 / 22) : ℝ)) =
      4096 * (2 : ℝ) ^ (21 / 22 : ℝ) :=
    div_mul_cancel₀ _ (sub_pos.mpr ratio_lt).ne'
  linarith

private theorem low_shell_bound {ι : Type*} (S : Finset ι) (h : ι → ℕ)
    {M : ℕ} (hM : 0 < M) (hmin : ∀ i ∈ S, M ≤ h i)
    (hcount : ∀ X : ℕ, 0 < X → ((S.filter (fun i => h i ≤ X)).card : ℝ) ≤
      4096 * (X : ℝ) ^ (21 / 22 : ℝ)) :
    (∑ i ∈ S.filter (fun i => h i < 2 * M), 1 / (h i : ℝ)) ≤
      (4096 * (2 : ℝ) ^ (21 / 22 : ℝ)) * (M : ℝ) ^ (-(1/22) : ℝ) := by
  classical
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsub : S.filter (fun i => h i < 2*M) ⊆ S.filter (fun i => h i ≤ 2*M) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.le⟩
  have hcard : ((S.filter (fun i => h i < 2*M)).card : ℝ) ≤
      ((S.filter (fun i => h i ≤ 2*M)).card : ℝ) := by exact_mod_cast card_le_card hsub
  have hp : (M : ℝ) ^ (21 / 22 : ℝ) = (M : ℝ) ^ (-(1/22) : ℝ) * M := by
    rw [← Real.rpow_add_one hMR.ne']
    norm_num
  calc
    _ ≤ ∑ _i ∈ S.filter (fun i => h i < 2*M), (1 / (M : ℝ)) := by
      apply sum_le_sum
      intro i hi
      exact one_div_le_one_div_of_le hMR (by exact_mod_cast hmin i (mem_filter.mp hi).1)
    _ = ((S.filter (fun i => h i < 2*M)).card : ℝ) * (1 / (M : ℝ)) := by simp
    _ ≤ (4096 * ((2 * M : ℕ) : ℝ) ^ (21 / 22 : ℝ)) * (1 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (hcard.trans (hcount _ (by omega))) (by positivity)
    _ = _ := by push_cast; rw [Real.mul_rpow (by norm_num) hMR.le, hp]; field_simp

private theorem sum_reciprocal_aux {ι : Type*} (k : ℕ) (S : Finset ι) (h : ι → ℕ)
    {M : ℕ} (hM : 0 < M) (hmin : ∀ i ∈ S, M ≤ h i)
    (hmax : ∀ i ∈ S, h i < (2 : ℕ)^k * M)
    (hcount : ∀ X : ℕ, 0 < X → ((S.filter (fun i => h i ≤ X)).card : ℝ) ≤
      4096 * (X : ℝ) ^ (21 / 22 : ℝ)) :
    (∑ i ∈ S, 1 / (h i : ℝ)) ≤ tailConstant * (M : ℝ) ^ (-(1/22) : ℝ) := by
  classical
  induction k generalizing S M with
  | zero =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      have h₁ := hmin i hi
      have h₂ := hmax i hi
      simp at h₂
      omega)
    rw [hem, sum_empty]
    exact mul_nonneg tailConstant_pos.le (Real.rpow_nonneg (by positivity) _)
  | succ k ih =>
    let T := S.filter (fun i => ¬ h i < 2*M)
    have ht (i : ι) (hi : i ∈ T) : i ∈ S ∧ 2*M ≤ h i := by
      obtain ⟨hi', he⟩ := mem_filter.mp hi
      exact ⟨hi', Nat.le_of_not_gt he⟩
    have hminT (i : ι) (hi : i ∈ T) : 2*M ≤ h i := (ht i hi).2
    have hmaxT (i : ι) (hi : i ∈ T) : h i < 2^k * (2*M) := by
      simpa only [pow_succ, Nat.mul_assoc] using hmax i (ht i hi).1
    have hcountT (X : ℕ) (hX : 0 < X) :
        ((T.filter (fun i => h i ≤ X)).card : ℝ) ≤ 4096 * (X : ℝ) ^ (21/22 : ℝ) := by
      apply le_trans _ (hcount X hX)
      exact_mod_cast card_le_card (show T.filter (fun i => h i ≤ X) ⊆
        S.filter (fun i => h i ≤ X) from fun i hi =>
        mem_filter.mpr ⟨(ht i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩)
    have hh := ih T (M := 2*M) (by omega) hminT hmaxT hcountT
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)] at hh
    rw [← sum_filter_add_sum_filter_not S (fun i => h i < 2*M) (fun i => 1 / (h i : ℝ))]
    calc
      _ ≤ _ := add_le_add (low_shell_bound S h hM hmin hcount) hh
      _ = (4096 * (2 : ℝ) ^ (21/22 : ℝ) + tailConstant * (2 : ℝ) ^ (-(1/22) : ℝ)) *
            (M : ℝ) ^ (-(1/22) : ℝ) := by ring
      _ = _ := by rw [tailConstant_eq]

/-- A uniform reciprocal-sum bound for every finite family obeying the orbit counting law. -/
theorem sum_reciprocal_le {ι : Type*} (S : Finset ι) (h : ι → ℕ)
    {M : ℕ} (hM : 0 < M) (hmin : ∀ i ∈ S, M ≤ h i)
    (hcount : ∀ X : ℕ, 0 < X → ((S.filter (fun i => h i ≤ X)).card : ℝ) ≤
      4096 * (X : ℝ) ^ (21 / 22 : ℝ)) :
    (∑ i ∈ S, 1 / (h i : ℝ)) ≤ tailConstant * (M : ℝ) ^ (-(1/22) : ℝ) := by
  classical
  let K := S.sup h
  apply sum_reciprocal_aux K S h hM hmin _ hcount
  intro i hi
  have hk : h i ≤ K := le_sup hi
  have hpow : K < 2^K := Nat.lt_two_pow_self
  calc
    h i ≤ K := hk
    _ < 2^K := hpow
    _ ≤ 2^K * M := Nat.le_mul_of_pos_right _ hM

end CollatzConjecture.CycleHarmonicTail

namespace CollatzConjecture.CycleOrbitCounting

open Function Finset BinaryAlphabet PrimitiveCycleReduction

/-- Each actual odd phase returns after the same positive shortcut clock. -/
theorem phase_shortcut_return (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (i : Fin w.length) :
    0 < w.sum ∧ shortcutStep^[w.sum] (phaseHeight w i) = phaseHeight w i := by
  have hsum : 0 < w.sum := by
    cases w with
    | nil => exact Fin.elim0 i
    | cons a v => simpa only [List.sum_cons] using
        (show 0 < a + v.sum by have := ha a (by simp); omega)
  have hdr : 0 < cycleDenominator (w.rotate i.val) := by rwa [cycleDenominator_list_rotate]
  have hir : (cycleRoot (w.rotate i.val)).den = 1 := by rwa [cycleRoot_den_list_rotate w i.val hd]
  have hw := affineWord_of_integral_root (w := w.rotate i.val) hdr hir
  have hr := InitialSiblingMerger.shortcut_of_affineWord hw (fun a ha' => ha a (List.mem_rotate.mp ha'))
  rw [phaseHeight_eq_cycleValue_rotate w hd hi i]
  exact ⟨hsum, by simpa using hr⟩

/-- Distinct odd phases of a primitive integral word, filtered at any height. -/
theorem phase_count_from_periodic_count
    (bound : ∀ (M : ℕ) (S : Finset ℕ), (∀ n ∈ S, 0 < n) →
      (∀ n ∈ S, ∃ k : ℕ, 0 < k ∧ shortcutStep^[k] n = n) →
      (∀ n ∈ S, n ≤ M) → (S.card : ℝ) ≤ 4096 * (M : ℝ) ^ (21/22 : ℝ))
    (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hp : PrimitiveRotations w) (M : ℕ) :
    (((univ : Finset (Fin w.length)).filter (fun i => phaseHeight w i ≤ M)).card : ℝ)
      ≤ 4096 * (M : ℝ) ^ (21/22 : ℝ) := by
  classical
  let I := (univ : Finset (Fin w.length)).filter (fun i => phaseHeight w i ≤ M)
  let S := I.image (phaseHeight w)
  have hc : S.card = I.card := card_image_of_injective _ (phaseHeight_injective w hd ha hp)
  change (I.card : ℝ) ≤ _
  rw [← hc]
  apply bound M S
  · intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact phaseHeight_pos w hd i
  · intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact ⟨w.sum, phase_shortcut_return w ha hd hi i⟩
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hi).2

end CollatzConjecture.CycleOrbitCounting

/-! A simultaneous reciprocal tail estimate on the entire positive periodic
locus of the shortcut map, including all positive return periods. -/

namespace CollatzConjecture.PeriodicLocusTail

open Function Finset CycleHarmonicTail PeriodicOrbitSparsity

/-- The reciprocal weight of a periodic label at or above the cutoff. -/
noncomputable def weight (M n : ℕ) : ℝ := by
  classical
  exact if M ≤ n ∧ n ∈ periodicPts shortcutStep then 1 / (n : ℝ) else 0

theorem weight_nonneg (M n : ℕ) : 0 ≤ weight M n := by
  classical
  unfold weight
  split <;> positivity

theorem finite_locus_tail {M : ℕ} (hM : 0 < M) (S : Finset ℕ) :
    ∑ n ∈ S, weight M n ≤ tailConstant * (M : ℝ) ^ (-(1/22) : ℝ) := by
  classical
  let P := fun n : ℕ => M ≤ n ∧ n ∈ periodicPts shortcutStep
  let T := S.filter P
  have hm (n : ℕ) (hn : n ∈ T) : M ≤ n ∧ n ∈ periodicPts shortcutStep :=
    (mem_filter.mp hn).2
  have he : (∑ n ∈ S, weight M n) = ∑ n ∈ T, 1 / (n : ℝ) := by
    simp only [T, sum_filter, P, weight]
  rw [he]
  apply sum_reciprocal_le T id hM (fun n hn => (hm n hn).1)
  intro X _
  apply periodic_set_card_le
  · intro n hn
    exact hM.trans_le (hm n (mem_filter.mp hn).1).1
  · intro n hn
    exact (hm n (mem_filter.mp hn).1).2
  · intro n hn
    exact (mem_filter.mp hn).2

/-- The reciprocal series over all periodic labels at or above a positive
cutoff converges, with no bound on how many primitive cycles exist. -/
theorem periodic_reciprocals_summable {M : ℕ} (hM : 0 < M) :
    Summable (weight M) :=
  summable_of_sum_le (weight_nonneg M) (finite_locus_tail hM)

/-- The full sum of reciprocals across the high periodic locus. -/
theorem tsum_periodic_reciprocals_le {M : ℕ} (hM : 0 < M) :
    (∑' n : ℕ, weight M n) ≤ tailConstant * (M : ℝ) ^ (-(1/22) : ℝ) :=
  Real.tsum_le_of_sum_le (weight_nonneg M) (finite_locus_tail hM)

end CollatzConjecture.PeriodicLocusTail
