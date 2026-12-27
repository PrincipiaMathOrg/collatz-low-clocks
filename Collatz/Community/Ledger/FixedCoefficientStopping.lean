import Collatz.Community.Ledger.ProgressionDecoupling
import Collatz.Community.Ledger.QuantitativeOrbitSparsity
import Collatz.Ledger.ShortcutCriticalEntryTail
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A uniform finite coefficient certificate for bounded shortcut orbits. -/

namespace CollatzConjecture.FixedCoefficientStopping

open Function Finset

set_option maxRecDepth 4000

private theorem dyadic_base_le : (2 : ℝ) ^ (21 / 22 : ℝ) ≤ 97 / 50 := by
  apply le_of_pow_le_pow_left₀ (by decide : (22 : ℕ) ≠ 0) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [show (21 / 22 * (22 : ℝ)) = (21 : ℕ) by norm_num, Real.rpow_natCast]

private theorem tail_constant_le :
    (4096 * (97 / 50 : ℝ)) * (97 / 50 / 2) ^ (22 * 15 : ℕ) /
      (1 - 97 / 50 / 2) ≤ 12 := by
  calc
    _ = (4096 * (97 / 50 : ℝ)) * ((97 / 100 : ℝ) ^ 22) ^ 15 / (3 / 100) := by
      rw [show (97 / 50 / 2 : ℝ) = 97 / 100 by norm_num,
        show (1 - 97 / 100 : ℝ) = 3 / 100 by norm_num, pow_mul]
    _ ≤ (4096 * (97 / 50 : ℝ)) * (64 / 125 : ℝ) ^ 15 / (3 / 100) := by
      gcongr
      norm_num
    _ ≤ 12 := by norm_num

private theorem odd_reciprocals_le {x : ℕ → ℕ} {S : Finset ℕ} {M : ℕ}
    (hinj : Injective x) (hodd : ∀ j ∈ S, ¬ Even (x j))
    (hhigh : ∀ j ∈ S, x j < 2 * M) :
    (∑ j ∈ S, 1 / (x j : ℝ)) ≤ 1 + (1 + Real.log (M : ℝ)) / 2 := by
  let w : ℕ → ℝ := fun r => if r = 0 then 1 else (1 / 2 : ℝ) * (r : ℝ)⁻¹
  calc
    _ ≤ ∑ j ∈ S, w (x j / 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have ho : x j % 2 = 1 := by
        have hh := hodd j hj
        rw [Nat.even_iff] at hh
        omega
      by_cases hz : x j / 2 = 0
      · have hx : x j = 1 := by omega
        simp [w, hx]
      · have hr : (0 : ℝ) < ((x j / 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hz
        have h2 : (2 : ℝ) * ((x j / 2 : ℕ) : ℝ) ≤ x j := by
          exact_mod_cast (show 2 * (x j / 2) ≤ x j by omega)
        calc
          _ ≤ 1 / (2 * ((x j / 2 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) h2
          _ = _ := by simp [w, hz, div_eq_mul_inv, mul_comm]
    _ = ∑ r ∈ S.image (fun j => x j / 2), w r := by
      symm
      apply Finset.sum_image
      intro i hi j hj heq
      apply hinj
      have hi' := hodd i hi
      have hj' := hodd j hj
      rw [Nat.even_iff] at hi' hj'
      change x i / 2 = x j / 2 at heq
      omega
    _ ≤ ∑ r ∈ insert 0 (Icc 1 M), w r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro r hr
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
        have hj' := hhigh j hj
        simp only [mem_insert, mem_Icc]
        omega
      · intro r _ _
        dsimp [w]
        split <;> positivity
    _ = 1 + (harmonic M : ℝ) / 2 := by
      rw [Finset.sum_insert (by simp), harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [w, ite_eq_left rfl, add_right_inj, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
      simp [hr', mul_comm]
    _ ≤ _ := by linarith only [harmonic_le_one_add_log M]

private theorem dyadic_count {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (k b : ℕ) :
    (((range k).filter fun j => shortcutStep^[j] n < 2 ^ (b + 1)).card : ℝ) ≤
      (4096 * (97 / 50 : ℝ)) * (97 / 50 : ℝ) ^ b := by
  calc
    _ ≤ 4096 * (((2 ^ (b + 1) : ℕ) : ℝ) ^ (21 / 22 : ℝ)) :=
      QuantitativeOrbitSparsity.unbounded_time_set_card_le hn hu _
        (fun _ hj => (Finset.mem_filter.mp hj).2.le)
    _ = 4096 * ((2 : ℝ) ^ (21 / 22 : ℝ)) ^ (b + 1) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (((b + 1 : ℕ) : ℝ)) (21 / 22),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ 4096 * (97 / 50 : ℝ) ^ (b + 1) := by
      gcongr
      exact dyadic_base_le
    _ = _ := by rw [pow_succ']; ac_rfl

private theorem correction_lt {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (k : ℕ) :
    (∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n)) < 62 * Real.log 2 := by
  let x := fun j : ℕ => shortcutStep^[j] n
  let A := (range k).filter (fun j => ¬ Even (x j))
  let low := A.filter (fun j => x j < 2 ^ (22 * 15 : ℕ))
  let high := A.filter (fun j => ¬ x j < 2 ^ (22 * 15 : ℕ))
  have hsmall := odd_reciprocals_le (M := 2 ^ (22 * 15 - 1 : ℕ))
    (injective_shortcutIterates_of_hasUnboundedOrbit hu) (S := low)
    (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2)
    (fun j hj => by
      change x j < 2 * 2 ^ (22 * 15 - 1 : ℕ)
      rw [← pow_succ', Nat.sub_add_cancel (by decide : 1 ≤ 22 * 15)]
      exact (mem_filter.mp hj).2)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hsmall
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at hsmall
  have hlarge := shortcutReciprocalSum_le_of_dyadicCounts_on hn
    (C := 4096 * (97 / 50 : ℝ)) (q := 97 / 50) (k := k) (a := 22 * 15) (J := high)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1)
    (dyadic_count hn hu k) (fun j hj => Nat.le_of_not_gt (mem_filter.mp hj).2)
  have htail := hlarge.trans tail_constant_le
  change (∑ j ∈ range k, shortcutLogCorrection (x j)) < _
  calc
    _ = ∑ j ∈ A, shortcutLogCorrection (x j) := by
      rw [show A = (range k).filter (fun j => ¬Even (x j)) by rfl, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases he : Even (x j) <;> simp [he, shortcutLogCorrection]
    _ ≤ (∑ j ∈ A, 1 / (x j : ℝ)) / 3 := by
      simp only [div_eq_mul_inv, sum_mul]
      apply sum_le_sum
      intro j _
      simpa [div_eq_mul_inv, mul_comm] using shortcutLogCorrection_le (x j)
    _ = ((∑ j ∈ low, 1 / (x j : ℝ)) + ∑ j ∈ high, 1 / (x j : ℝ)) / 3 := by
      rw [sum_filter_add_sum_filter_not]
    _ < _ := by linarith only [hsmall, htail, Real.log_two_gt_d9]

/-- Retaining the endpoint height gives an upper bound on the contraction
of a positive escaping orbit at every shortcut clock. -/
theorem height_mul_two_pow_lt_of_unbounded {n : ℕ} (hn : 0 < n)
    (hu : HasUnboundedOrbit n) (k : ℕ) :
    2 ^ k * shortcutStep^[k] n < 2 ^ 62 * n * 3 ^ shortcutOddCount k n := by
  have hcorr := Real.exp_lt_exp.2 (correction_lt hn hu k)
  have hp : Real.exp (62 * Real.log 2) = (2 : ℝ) ^ 62 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.exp_log (show (0 : ℝ) < 2 ^ (62 : ℕ) by positivity)
  exact_mod_cast (show (2 : ℝ) ^ k * (shortcutStep^[k] n : ℝ) <
      (2 : ℝ) ^ 62 * (n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n from
    calc
      _ = ((n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n) *
          Real.exp (∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n)) := by
        rw [shortcutHeight_eq_coefficient_mul_exp hn k]
        field_simp
      _ < ((n : ℝ) * (3 : ℝ) ^ shortcutOddCount k n) * (2 : ℝ) ^ 62 := by
        rw [← hp]
        exact mul_lt_mul_of_pos_left hcorr (by positivity)
      _ = _ := by ac_rfl)

/-- Every positive escaping start has coefficient height strictly above `2⁻⁶²`. -/
theorem two_pow_lt_of_unbounded {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) (k : ℕ) :
    2 ^ k < 2 ^ 62 * n * 3 ^ shortcutOddCount k n :=
  (Nat.le_mul_of_pos_right _ (QuantitativeOrbitSparsity.shortcut_iterate_pos hn k)).trans_lt
    (height_mul_two_pow_lt_of_unbounded hn hu k)

/-- A single finite coefficient contraction certifies boundedness. -/
theorem hasBoundedOrbit_of_coefficient {n k : ℕ} (hn : 0 < n)
    (h : 2 ^ 62 * n * 3 ^ shortcutOddCount k n ≤ 2 ^ k) : HasBoundedOrbit n := by
  by_contra hb
  exact (not_lt_of_ge h)
    (two_pow_lt_of_unbounded hn ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hb) k)

/-- Certificate with a finite horizon, allowing the horizon to vary with the start. -/
def CertifiedWithin (H n : ℕ) : Prop :=
  ∃ k ≤ H, 2 ^ 62 * n * 3 ^ shortcutOddCount k n ≤ 2 ^ k

private theorem classCount_le {P Q : ℕ → Prop} (B A N : ℕ)
    (hPQ : ∀ n, 0 < n → P n → Q n) :
    SampledClass.classCount P B A N ≤ SampledClass.classCount Q B A N := by
  classical
  unfold SampledClass.classCount
  apply Finset.card_le_card
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, hPQ n (mem_Icc.mp hn.1).1 hn.2.2⟩

/-- If the starts missing a finite certificate have lower density zero in one
positive-modulus progression, then every positive orbit is bounded. -/
theorem noDivergentOrbit_of_progression_certificates (B A : ℕ) (hB : 0 < B) (H : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ CertifiedWithin (H n) n) B A N : ℝ) < ε * N) :
    NoDivergentOrbit := by
  apply (ProgressionDecoupling.noDivergentOrbit_iff_progression_admissible B A hB).1
  intro ε hε N₀
  obtain ⟨N, hN, hrare⟩ := h ε hε N₀
  refine ⟨N, hN, ?_⟩
  have hsub : SampledClass.classCount HasUnboundedOrbit B A N ≤
      SampledClass.classCount (fun n => ¬ CertifiedWithin (H n) n) B A N :=
    classCount_le B A N (fun n hn hu ⟨k, _, hk⟩ =>
      (not_lt_of_ge hk) (two_pow_lt_of_unbounded hn hu k))
  exact lt_of_le_of_lt (by exact_mod_cast hsub) hrare

#print axioms height_mul_two_pow_lt_of_unbounded
#print axioms two_pow_lt_of_unbounded
#print axioms hasBoundedOrbit_of_coefficient
#print axioms noDivergentOrbit_of_progression_certificates

end CollatzConjecture.FixedCoefficientStopping
