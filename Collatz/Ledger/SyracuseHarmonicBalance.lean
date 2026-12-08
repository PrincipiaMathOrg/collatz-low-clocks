import Collatz.Ledger.FiniteSyracuseKernel
import Collatz.Ledger.OddUnitParents
import Collatz.Ledger.ReturnFirstContact

/-! # Finite harmonic reindexing by the actual next odd state -/

namespace CollatzConjecture

open Function Finset Erdos1135.Tao Erdos1135.ND.PositiveDensity
open scoped Classical

/-- Actual terminal and valuation pairs whose odd parent lies in `(R,N]`. -/
noncomputable def syracuseHarmonicWindowPairs (P : ℕ → Prop) (R N : ℕ) :
    Finset (ℕ × ℕ) := by
  classical
  exact ((Icc 1 ((3 * N + 1) / 2)).product (Icc 1 (3 * N + 1).log2)).filter
    (fun (y, e) => Odd y ∧ P y ∧ 3 ∣ 2^e * y - 1 ∧
      3 * R + 1 < 2^e * y ∧ 2^e * y ≤ 3 * N + 1)

/-- Reindex an ordinary source window by the actual odd terminal and exponent.
The moving cutoff on each exponent is enforced by the exact affine constraint. -/
theorem syracuseHarmonicWindow_eq_pair_sum (P : ℕ → Prop) (R N : ℕ) :
    (∑ n ∈ (Ioc R N).filter (fun n => Odd n ∧ P (syracuse n)), 1 / (3 * (n : ℝ) + 1)) =
      ∑ p ∈ syracuseHarmonicWindowPairs P R N,
        (1 / (2 : ℝ)^p.2) / (p.1 : ℝ) := by
  classical
  apply Finset.sum_bij (fun n _ => (syracuse n, syracuseExponent n))
  · intro n hn
    obtain ⟨hnRN, hodd, hP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnR, hnN⟩ := Finset.mem_Ioc.mp hnRN
    have he := syracuseExponent_pos_of_odd hodd
    have hy := syracuse_pos n
    have haff := two_pow_syracuseExponent_mul_syracuse n
    have hu : 2 ^ syracuseExponent n * syracuse n ≤ 3 * N + 1 := by omega
    have hpow : 2 ^ syracuseExponent n ≤ 3 * N + 1 := by
      apply le_trans _ hu
      have hmul := Nat.mul_le_mul_left (2 ^ syracuseExponent n) hy
      change 2 ^ syracuseExponent n * 1 ≤ 2 ^ syracuseExponent n * syracuse n at hmul
      rwa [Nat.mul_one] at hmul
    have hlog := (Nat.le_log2 (by omega : 3 * N + 1 ≠ 0)).2 hpow
    have htwo : 2 ≤ 2 ^ syracuseExponent n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) he
    have hyN : syracuse n ≤ (3 * N + 1) / 2 := by
      have hmul := Nat.mul_le_mul_right (syracuse n) htwo
      omega
    have hlegal : 3 ∣ 2 ^ syracuseExponent n * syracuse n - 1 := ⟨n, by omega⟩
    unfold syracuseHarmonicWindowPairs
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hy, hyN⟩, Finset.mem_Icc.mpr ⟨he, hlog⟩⟩,
      syracuse_odd n, hP, hlegal, by omega, hu⟩
  · intro n _ m _ h
    have hy := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    have hn := two_pow_syracuseExponent_mul_syracuse n
    have hm := two_pow_syracuseExponent_mul_syracuse m
    change syracuse n = syracuse m at hy
    change syracuseExponent n = syracuseExponent m at he
    rw [hy, he] at hn
    omega
  · rintro ⟨y, e⟩ hp
    unfold syracuseHarmonicWindowPairs at hp
    obtain ⟨hpair, hyo, hP, hlegal, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, he⟩ := Finset.mem_product.mp hpair
    have he' : 0 < e := (Finset.mem_Icc.mp he).1
    let ep : ℕ+ := ⟨e, he'⟩
    let n := ndSyracuseFullReversePredecessor y ep
    obtain ⟨hno, haff, _⟩ := odd_predecessor_of_reverse_divisibility hyo.pos ep hlegal
    change 3 * n + 1 = 2^e * y at haff
    change Odd n at hno
    have hpow : 2 ^ syracuseExponent n * syracuse n = 2^e * y :=
      (two_pow_syracuseExponent_mul_syracuse n).trans haff
    obtain ⟨hexp, hny⟩ := two_pow_mul_odd_cancel (syracuse_odd n) hyo hpow
    have hn : n ∈ (Ioc R N).filter (fun n => Odd n ∧ P (syracuse n)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hno, ?_⟩
      rwa [hny]
    exact ⟨n, hn, Prod.ext hny hexp⟩
  · intro n _
    have haff : (2 : ℝ)^syracuseExponent n * (syracuse n : ℝ) = 3 * (n : ℝ) + 1 := by
      exact_mod_cast two_pow_syracuseExponent_mul_syracuse n
    change 1 / (3 * (n : ℝ) + 1) = (1 / (2 : ℝ)^syracuseExponent n) / (syracuse n : ℝ)
    rw [← haff, div_div]

/-- Landing failure means that every odd state stays above the cutoff. -/
theorem firstOddLanding_eq_none_iff_all_odd_above {R n : ℕ} :
    firstOddLanding R n = none ↔ ∀ j, Odd (collatzStep^[j] n) → R < collatzStep^[j] n := by
  classical
  constructor
  · intro h j hodd
    by_contra! hle
    have hlow : ∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n) := ⟨j, hle, hodd⟩
    simp [firstOddLanding, hlow] at h
  · intro h
    have hlow : ¬∃ i, collatzStep^[i] n ≤ R ∧ Odd (collatzStep^[i] n) :=
      fun ⟨j, hle, hodd⟩ => (not_lt_of_ge hle) (h j hodd)
    simp [firstOddLanding, hlow]

/-- A source belongs to the component of `a` and never lands at the odd cutoff `R`. -/
def componentAboveOddCutoff (a R n : ℕ) : Prop :=
  sameShortcutTail a n ∧ firstOddLanding R n = none

/-- The component condition and the cutoff guard propagate exactly by one actual odd step. -/
theorem componentAboveOddCutoff_iff_syracuse {a R n : ℕ} (hodd : Odd n) :
    componentAboveOddCutoff a R n ↔ R < n ∧ componentAboveOddCutoff a R (syracuse n) := by
  let e := syracuseExponent n
  have haff : 3 * n + 1 = 2^e * syracuse n := (two_pow_syracuseExponent_mul_syracuse n).symm
  have hstep : collatzStep^[e + 1] n = syracuse n :=
    iterate_collatzStep_of_odd_affine (Nat.not_even_iff_odd.mpr hodd) haff
  have hret : Odd (collatzStep^[e + 1] n) := hstep.symm ▸ syracuse_odd n
  obtain ⟨t, ht⟩ := exists_shortcutIterate_eq_oddCollatzIterate hret
  rw [hstep] at ht
  have hcomp : sameShortcutTail a n ↔ sameShortcutTail a (syracuse n) := by
    constructor
    · rintro ⟨i, j, hj⟩
      refine ⟨t + i, j, ?_⟩
      rw [iterate_add_apply, hj, ← ht, ← iterate_add_apply, Nat.add_comm t j]
      exact iterate_add_apply shortcutStep j t n
    · rintro ⟨i, j, hj⟩
      refine ⟨i, j + t, ?_⟩
      rw [iterate_add_apply, ht, hj]
  simp only [componentAboveOddCutoff, firstOddLanding_eq_none_iff_all_odd_above, hcomp]
  constructor
  · rintro ⟨hc, hhigh⟩
    refine ⟨by simpa using hhigh 0 (by simpa using hodd), hc, ?_⟩
    intro j hj
    rw [← hstep, ← iterate_add_apply] at hj ⊢
    exact hhigh _ hj
  · rintro ⟨hR, hc, hhigh⟩
    refine ⟨hc, ?_⟩
    intro j hj
    by_cases htime : e + 1 ≤ j
    · have he : collatzStep^[j] n = collatzStep^[j - (e + 1)] (syracuse n) := by
        rw [← hstep, ← iterate_add_apply, Nat.sub_add_cancel htime]
      exact he.symm ▸ hhigh _ (he ▸ hj)
    · by_cases hzero : j = 0
      · simpa [hzero] using hR
      · have he := collatzIterate_even_of_odd_affine_before_return hodd haff j (by omega) (by omega)
        exact ((Nat.not_even_iff_odd.mpr hj) he).elim

/-- The exact finite harmonic balance for the sources of one component which never land low. -/
theorem componentAboveOddCutoff_harmonic_eq_pair_sum (a R N : ℕ) :
    (∑ n ∈ (range (N + 1)).filter (fun n => Odd n ∧ componentAboveOddCutoff a R n),
      1 / (3 * (n : ℝ) + 1)) =
      ∑ p ∈ syracuseHarmonicWindowPairs (componentAboveOddCutoff a R) R N,
        (1 / (2 : ℝ)^p.2) / (p.1 : ℝ) := by
  classical
  rw [← syracuseHarmonicWindow_eq_pair_sum]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hN, ho, hcomp⟩
    obtain ⟨hR, hs⟩ := (componentAboveOddCutoff_iff_syracuse ho).1 hcomp
    exact ⟨⟨hR, by omega⟩, ho, hs⟩
  · rintro ⟨⟨hR, hN⟩, ho, hs⟩
    exact ⟨by omega, ho, (componentAboveOddCutoff_iff_syracuse ho).2 ⟨hR, hs⟩⟩

#print axioms collatzIterate_even_of_odd_affine_before_return
#print axioms syracuseHarmonicWindow_eq_pair_sum
#print axioms firstOddLanding_eq_none_iff_all_odd_above
#print axioms componentAboveOddCutoff_iff_syracuse
#print axioms componentAboveOddCutoff_harmonic_eq_pair_sum

end CollatzConjecture
