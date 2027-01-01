import Mathlib
import Collatz.Basic
import Collatz.Community.Ledger.TaoFineScaleTransfer

/-!
# Almost all Collatz orbits attain almost bounded values, in natural density

`natural_density_min`: for every `ε > 0` there is `Y₀` such that for all `Y ≥ Y₀` and all `n`, at most
`ε n` of the `N ≤ n` have a Collatz orbit staying above `Y`. `Y₀` does not depend on `n`.

`tao_natural_density`: Tao's Theorem 1.3 (arXiv 1909.03562) with natural density in place of
logarithmic density.

The method (integer weights with a summable one-step error, and stopped paths) is that of the note
n-11bdcbd5b3, pages 5-7. The lower bound for the weights (`low_rare`) is proved differently, and only
the qualitative statement is obtained: no rate for `Y₀` in terms of `ε` is given. Tao's Proposition
1.14 enters through Mazur's `explicitSyracuseMixing_six`. Nothing here excludes a cycle or a
divergent orbit.
-/

/-!
# Weights on the integers from Tao's Syracuse random variables

`h n a = 3ⁿ · P(Syrac(ℤ/3ⁿ) = a mod 3ⁿ)` for a natural number `a`. The facts proved here are the only
ones about the random model used in the natural-density version of Tao's theorem: the two one-sided
recursion inequalities `h_two`, `h_step`, the vanishing at multiples of `3`, and the `L¹` closeness
of different resolutions `h_osc`, which is Tao's Proposition 1.14 in Mazur's form
`explicitSyracuseMixing_six`. The weights follow the note n-11bdcbd5b3.
-/

namespace CollatzConjecture.TaoDensity
open Erdos1135.Tao

/-- `3ⁿ` times the probability that the Syracuse variable mod `3ⁿ` is `a`. -/
noncomputable def h (n a : ℕ) : ℝ := 3 ^ n * syracPMFMassVector n (a : ZMod (3 ^ n))

instance (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩

lemma h_nonneg (n a : ℕ) : 0 ≤ h n a :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

lemma h_le (n a : ℕ) : h n a ≤ 3 ^ n := by
  have : syracPMFMassVector n (a : ZMod (3 ^ n)) ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  exact mul_le_of_le_one_right (by positivity) this

lemma sum_range_zmod (n : ℕ) (f : ZMod (3 ^ n) → ℝ) :
    ∑ a ∈ Finset.range (3 ^ n), f (a : ZMod (3 ^ n)) = ∑ u, f u := by
  refine Finset.sum_nbij' (fun a => (a : ZMod (3 ^ n))) (fun u => u.val) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
  · intro a ha; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro u _; exact ZMod.natCast_zmod_val u
  · intros; rfl

lemma h_sum (n : ℕ) : ∑ a ∈ Finset.range (3 ^ n), h n a = 3 ^ n := by
  unfold h
  rw [← Finset.mul_sum, sum_range_zmod n (syracPMFMassVector n)]
  have : ∑ u, syracPMFMassVector n u = 1 := by
    unfold syracPMFMassVector
    rw [← ENNReal.toReal_sum fun a _ => PMF.apply_ne_top _ _, ← tsum_fintype (L := .unconditional _),
      PMF.tsum_coe, ENNReal.toReal_one]
  rw [this, mul_one]

lemma h_congr {n a b : ℕ} (e : (a : ZMod (3 ^ n)) = b) : h n a = h n b := by unfold h; rw [e]

/-- `L¹` closeness of two resolutions over one period (Tao, Proposition 1.14). -/
theorem h_osc : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
    ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| ≤ 3 ^ n * (C / (m : ℝ) ^ 6) := by
  refine ⟨Erdos1135.ND.PositiveDensity.explicitSyracuseMixingCoefficient + 1, by positivity,
    fun m n hm hmn => ?_⟩
  have key := Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six n m hm hmn
  have e : ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| =
      3 ^ n * syracFineScaleOscillation m n := by
    unfold syracFineScaleOscillation taoZModPowOscillation
    rw [← sum_range_zmod n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zmodPowFiberSum_syracPMFMassVector_eq_projection hmn, taoZModThreeProjection_natCast]
    unfold h zmodPowFiberAverageScale
    rw [← abs_of_pos (show (0 : ℝ) < 3 ^ n by positivity), ← abs_mul,
      abs_of_pos (show (0 : ℝ) < 3 ^ n by positivity)]
    congr 1
    push_cast
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
  gcongr
  linarith

/-! ### The recursion -/

lemma geo_apply (a : ℕ) : geom2PNat (Nat.succPNat a) = (2⁻¹ : ENNReal) ^ (a + 1) := by
  have := geom2PNat_apply_toReal (Nat.succPNat a)
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (by finiteness)).mp ?_
  rw [this]; simp

lemma two_inv (k : ℕ) : ((2 : ZMod (3 ^ (k + 1)))⁻¹) * 2 = 1 := by
  have : IsUnit ((2 : ℕ) : ZMod (3 ^ (k + 1))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right _ (by norm_num))
  exact ZMod.inv_mul_of_unit _ (by exact_mod_cast this)

lemma step_iff (k : ℕ) (y : ZMod (3 ^ k)) (a : ℕ) (z : ZMod (3 ^ (k + 1))) :
    z = syracStep k y (Nat.succPNat a) ↔
      2 ^ (a + 1) * z = 3 * (y.val : ZMod (3 ^ (k + 1))) + 1 := by
  have u : IsUnit ((2 : ZMod (3 ^ (k + 1))) ^ (a + 1)) :=
    (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact two_inv k)).pow _
  unfold syracStep
  constructor
  · intro e; rw [e, ← mul_assoc]; simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; rw [ZMod.mul_inv_of_unit _ u, one_mul]
  · intro e; rw [← e, ← mul_assoc]; simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; rw [ZMod.inv_mul_of_unit _ u, one_mul]

/-- The mass sent to `z` from a given residue `y`. -/
noncomputable def ms (k : ℕ) (y : ZMod (3 ^ k)) (z : ZMod (3 ^ (k + 1))) : ENNReal :=
  (geom2PNat.map fun a => syracStep k y a) z

open Classical in
lemma ms_eq (k : ℕ) (y : ZMod (3 ^ k)) (z : ZMod (3 ^ (k + 1))) :
    ms k y z = ∑' a : ℕ, if 2 ^ (a + 1) * z = 3 * (y.val : ZMod (3 ^ (k + 1))) + 1 then
      (2⁻¹ : ENNReal) ^ (a + 1) else 0 := by
  unfold ms
  rw [PMF.map_apply, ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun a => ?_
  have : (Equiv.pnatEquivNat.symm a : ℕ+) = (Nat.succPNat a) := rfl
  rw [this, geo_apply]
  by_cases c : z = syracStep k y (Nat.succPNat a)
  · rw [if_pos c, if_pos ((step_iff k y a z).mp c)]
  · rw [if_neg c, if_neg fun e => c ((step_iff k y a z).mpr e)]

open Classical in
lemma ms_rec (k : ℕ) (y : ZMod (3 ^ k)) (z : ZMod (3 ^ (k + 1))) :
    ms k y z = (if 2 * z = 3 * (y.val : ZMod (3 ^ (k + 1))) + 1 then 2⁻¹ else 0) +
      2⁻¹ * ms k y (2 * z) := by
  rw [ms_eq, ms_eq, tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun a => ?_
    rw [show (2 : ZMod (3 ^ (k + 1))) ^ (a + 1) * (2 * z) = 2 ^ (a + 1 + 1) * z by ring]
    split_ifs
    · rw [pow_succ' _ (a + 1)]
    · simp

lemma syr_succ (k : ℕ) (z : ZMod (3 ^ (k + 1))) :
    syracPMF (k + 1) z = ∑ y, syracPMF k y * ms k y z := by
  rw [syracPMF, PMF.bind_apply, tsum_fintype]; rfl

lemma ms_ne_top (k : ℕ) (y z) : ms k y z ≠ ⊤ := PMF.apply_ne_top _ _

/-- The even predecessor `2z` and the odd predecessor `x`, `3x + 1 = 2z`. -/
lemma q_step (k x z : ℕ) (e : 2 * z = 3 * x + 1) :
    2⁻¹ * syracPMF k (x : ZMod (3 ^ k)) + 2⁻¹ * syracPMF (k + 1) ((2 * z : ℕ) : ZMod (3 ^ (k + 1)))
      ≤ syracPMF (k + 1) (z : ZMod (3 ^ (k + 1))) := by
  classical
  rw [syr_succ, syr_succ, Finset.mul_sum]
  have r : ∀ y : ZMod (3 ^ k), syracPMF k y * ms k y (z : ZMod (3 ^ (k + 1))) =
      syracPMF k y * (if 2 * (z : ZMod (3 ^ (k + 1))) = 3 * (y.val : ZMod (3 ^ (k + 1))) + 1
        then 2⁻¹ else 0) +
      2⁻¹ * (syracPMF k y * ms k y ((2 * z : ℕ) : ZMod (3 ^ (k + 1)))) := by
    intro y
    rw [ms_rec, mul_add]; push_cast; ring
  rw [Finset.sum_congr rfl fun y _ => r y, Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y : ZMod (3 ^ k) =>
    syracPMF k y * (if 2 * (z : ZMod (3 ^ (k + 1))) = 3 * (y.val : ZMod (3 ^ (k + 1))) + 1
        then 2⁻¹ else 0)) (fun _ _ => zero_le) (Finset.mem_univ (x : ZMod (3 ^ k))))
  have c : 2 * (z : ZMod (3 ^ (k + 1))) = 3 * ((x : ZMod (3 ^ k)).val : ZMod (3 ^ (k + 1))) + 1 := by
    have h1 : ((2 * z : ℕ) : ZMod (3 ^ (k + 1))) = ((3 * (x : ZMod (3 ^ k)).val + 1 : ℕ)) := by
      rw [e, ZMod.natCast_eq_natCast_iff, ZMod.val_natCast, pow_succ']
      exact ((Nat.mod_modEq x _).symm.mul_left' 3).add_right 1
    push_cast at h1; exact h1
  simp only [if_pos c]
  rw [mul_comm]

lemma q_two (k z : ℕ) : 2⁻¹ * syracPMF (k + 1) ((2 * z : ℕ) : ZMod (3 ^ (k + 1)))
      ≤ syracPMF (k + 1) (z : ZMod (3 ^ (k + 1))) := by
  classical
  rw [syr_succ, syr_succ, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [ms_rec k y z, mul_add]; push_cast
  refine le_trans (le_of_eq ?_) (le_add_left le_rfl)
  ring

lemma h_two (k z : ℕ) : 1 / 2 * h (k + 1) (2 * z) ≤ h (k + 1) z := by
  have t := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (q_two k z)
  rw [ENNReal.toReal_mul] at t
  unfold h syracPMFMassVector
  have := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 3 ^ (k + 1) by positivity)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  linarith

lemma h_step (k x z : ℕ) (e : 2 * z = 3 * x + 1) :
    3 / 2 * h k x + 1 / 2 * h (k + 1) (2 * z) ≤ h (k + 1) z := by
  have t := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (q_step k x z e)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul] at t
  unfold h syracPMFMassVector
  have := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 3 ^ (k + 1) by positivity)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at this
  rw [pow_succ] at this ⊢
  linarith

lemma h_three (k a : ℕ) (ha : 3 ∣ a) : h (k + 1) a = 0 := by
  have : syracPMF (k + 1) (a : ZMod (3 ^ (k + 1))) = 0 := by
    rw [syr_succ]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [ms_eq, ENNReal.tsum_eq_zero.mpr, mul_zero]
    intro j
    rw [if_neg]
    intro c
    have c' := congrArg (ZMod.castHom (dvd_pow_self 3 k.succ_ne_zero) (ZMod 3)) c
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat] at c'
    rw [(ZMod.natCast_eq_zero_iff a 3).mpr ha, show (3 : ZMod 3) = 0 from rfl] at c'
    simp at c'
  unfold h syracPMFMassVector
  rw [this]; simp

end CollatzConjecture.TaoDensity

/-!
# The weights are rarely small

`low_rare`: for every `ε` there is `t > 0` such that, at every fine enough resolution `k`, at most
`ε 3ᵏ` residues `a` mod `3ᵏ` prime to `3` have `h k a < t`. The proof uses that `h k a ≥ ½ h k (2a)`,
that `2` generates the units mod `3ˡ`, and Tao's Proposition 1.14.
-/

namespace CollatzConjecture.TaoDensity

lemma order_two {l d : ℕ} (hd : 0 < d) (h : 3 ^ (l + 1) ∣ 2 ^ d - 1) : 2 * 3 ^ l ≤ d := by
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h3 : 2 ^ d % 3 = 1 := by
    have : 3 ∣ 2 ^ d - 1 := (dvd_pow_self 3 l.succ_ne_zero).trans h
    omega
  obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' d
  · have he : e ≠ 0 := by rintro rfl; simp at hd
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have v := padicValNat.pow_sub_pow (p := 3) (by decide) (x := 4) (y := 1) (by norm_num)
      (by norm_num) (by norm_num) he
    rw [one_pow, show (4 : ℕ) ^ e = 2 ^ (2 * e) by rw [pow_mul]; norm_num] at v
    have hne : 2 ^ (2 * e) - 1 ≠ 0 := by
      have : 2 ^ 1 ≤ 2 ^ (2 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have w := (padicValNat_dvd_iff_le hne).mp h
    rw [show (4 : ℕ) - 1 = 3 from rfl, padicValNat_self] at v
    rw [v] at w
    have := Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (p := 3) (n := l) he).mpr (by omega))
    omega
  · exfalso
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at h3; norm_num at h3

lemma orbit_sum {l a : ℕ} (ha : ¬ 3 ∣ a) (g : ℕ → ℝ) (hg : ∀ x, g (x % 3 ^ (l + 1)) = g x)
    (h0 : ∀ x, 3 ∣ x → g x = 0) :
    ∑ j ∈ Finset.range (2 * 3 ^ l), g (2 ^ j * a) = ∑ x ∈ Finset.range (3 ^ (l + 1)), g x := by
  have cop : ∀ x, (3 ^ (l + 1)).Coprime x ↔ ¬ 3 ∣ x := fun x => by
    rw [Nat.coprime_pow_left_iff (by omega), Nat.prime_three.coprime_iff_not_dvd]
  set U := (Finset.range (3 ^ (l + 1))).filter fun x => (3 ^ (l + 1)).Coprime x
  have cU : U.card = 2 * 3 ^ l := by
    have := Nat.totient_prime_pow_succ Nat.prime_three l
    rw [Nat.totient] at this
    rw [this]; ring
  have inj : Set.InjOn (fun j => 2 ^ j * a % 3 ^ (l + 1)) (Finset.range (2 * 3 ^ l) : Set ℕ) := by
    have key : ∀ i j, i < j → j < 2 * 3 ^ l → 2 ^ i * a ≡ 2 ^ j * a [MOD 3 ^ (l + 1)] → False := by
      intro i j hij hj e
      have e1 : 2 ^ i * 1 ≡ 2 ^ i * 2 ^ (j - i) [MOD 3 ^ (l + 1)] := by
        rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one]
        exact Nat.ModEq.cancel_right_of_coprime ((cop a).mpr ha) e
      have e2 := Nat.ModEq.cancel_left_of_coprime ((cop _).mpr fun h => by
        have := Nat.prime_three.dvd_of_dvd_pow h; omega) e1
      have := order_two (by omega) ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp e2)
      omega
    intro i hi j hj e
    rcases lt_trichotomy i j with c | c | c
    · exact (key i j c (by simpa using hj) e).elim
    · exact c
    · exact (key j i c (by simpa using hi) e.symm).elim
  have im : (Finset.range (2 * 3 ^ l)).image (fun j => 2 ^ j * a % 3 ^ (l + 1)) = U := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
      rw [cop, Nat.dvd_mod_iff (dvd_pow_self 3 l.succ_ne_zero), Nat.prime_three.dvd_mul]
      rintro (h | h)
      · have := Nat.prime_three.dvd_of_dvd_pow h; omega
      · exact ha h
    · rw [Finset.card_image_of_injOn inj, cU, Finset.card_range]
  have r : ∑ x ∈ Finset.range (3 ^ (l + 1)), g x = ∑ x ∈ U, g x := by
    refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
    rw [cop]; exact fun h => hx (h0 x h)
  rw [r, ← im, Finset.sum_image inj]
  exact Finset.sum_congr rfl fun j _ => (hg _).symm

lemma h_val {m n : ℕ} (hmn : m ≤ n) (a : ℕ) : h m ((a : ZMod (3 ^ n)).val) = h m a := by
  apply h_congr
  rw [ZMod.natCast_eq_natCast_iff, ZMod.val_natCast]
  exact (Nat.mod_modEq a _).of_dvd (pow_dvd_pow 3 hmn)

lemma osc_perm {m n : ℕ} (hmn : m ≤ n) (j : ℕ) :
    ∑ a ∈ Finset.range (3 ^ n), |h n (2 ^ j * a) - h m (2 ^ j * a)| =
      ∑ a ∈ Finset.range (3 ^ n), |h n a - h m a| := by
  set F : ZMod (3 ^ n) → ℝ := fun u => |h n u.val - h m u.val| with hF
  have e : ∀ a : ℕ, |h n a - h m a| = F (a : ZMod (3 ^ n)) := fun a => by
    rw [hF]; simp only [h_val le_rfl, h_val hmn]
  have u2 : IsUnit ((2 ^ j : ℕ) : ZMod (3 ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow _ _ (by norm_num))
  simp_rw [e]
  push_cast
  rw [sum_range_zmod n (fun u => F (2 ^ j * u)), sum_range_zmod n F]
  refine Fintype.sum_equiv (Units.mulLeft u2.unit) _ _ fun x => ?_
  simp

lemma h_two_pow (k a j : ℕ) : h (k + 1) (2 ^ j * a) ≤ 2 ^ j * h (k + 1) a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := h_two k (2 ^ j * a)
    rw [show 2 ^ (j + 1) * a = 2 * (2 ^ j * a) by ring, pow_succ]
    linarith

/-- Few residues prime to `3` carry a small weight, uniformly in the resolution. -/
theorem low_rare (ε : ℝ) (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧ ∃ k0 : ℕ, ∀ k, k0 ≤ k →
    (((Finset.range (3 ^ k)).filter fun a => ¬ 3 ∣ a ∧ h k a < t).card : ℝ) ≤ ε * 3 ^ k := by
  obtain ⟨C, hC, osc⟩ := h_osc
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * C / ε)
  have hl' : 2 * C / ((l + 1 : ℕ) : ℝ) ^ 6 ≤ ε := by
    have h1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by push_cast; linarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]
    have h2 : ((l + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 6 := le_self_pow₀ h1 (by norm_num)
    rw [div_lt_iff₀ hε] at hl
    rw [div_le_iff₀ (by positivity)]
    push_cast at h2 ⊢
    nlinarith
  set J := 2 * 3 ^ l with hJ
  have hJ0 : (0 : ℝ) < J := by positivity
  refine ⟨3 ^ (l + 1) / (2 * (J * 2 ^ J)), by positivity, l + 1, fun k hk => ?_⟩
  set t : ℝ := 3 ^ (l + 1) / (2 * (J * 2 ^ J)) with ht
  set A := (Finset.range (3 ^ k)).filter fun a => ¬ 3 ∣ a ∧ h k a < t
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have low : ∀ a ∈ A, (3 : ℝ) ^ (l + 1) / 2 ≤
      ∑ j ∈ Finset.range J, |h (k' + 1) (2 ^ j * a) - h (l + 1) (2 ^ j * a)| := by
    intro a ha
    obtain ⟨_, h3, hlt⟩ := Finset.mem_filter.mp ha
    have s1 := orbit_sum h3 (h (l + 1)) (fun x => h_congr (ZMod.natCast_mod x _)) (fun x => h_three l x)
    rw [h_sum] at s1
    have s2 : ∑ j ∈ Finset.range J, h (k' + 1) (2 ^ j * a) ≤ 3 ^ (l + 1) / 2 := by
      calc ∑ j ∈ Finset.range J, h (k' + 1) (2 ^ j * a)
          ≤ ∑ _j ∈ Finset.range J, 2 ^ J * t := Finset.sum_le_sum fun j hj => by
            refine (h_two_pow k' a j).trans ?_
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) hlt.le
              (h_nonneg _ _) (by positivity)
        _ = 3 ^ (l + 1) / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht]; field_simp
    calc (3 : ℝ) ^ (l + 1) / 2 ≤ ∑ j ∈ Finset.range J, (h (l + 1) (2 ^ j * a) -
          h (k' + 1) (2 ^ j * a)) := by rw [Finset.sum_sub_distrib, s1]; linarith
      _ ≤ _ := Finset.sum_le_sum fun j _ => by rw [abs_sub_comm]; exact le_abs_self _
  have up : (A.card : ℝ) * (3 ^ (l + 1) / 2) ≤ J * (3 ^ (k' + 1) * (C / ((l + 1 : ℕ) : ℝ) ^ 6)) := by
    calc (A.card : ℝ) * (3 ^ (l + 1) / 2) = ∑ _a ∈ A, (3 : ℝ) ^ (l + 1) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Finset.range (3 ^ (k' + 1)), ∑ j ∈ Finset.range J,
          |h (k' + 1) (2 ^ j * a) - h (l + 1) (2 ^ j * a)| :=
          (Finset.sum_le_sum low).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ = ∑ _j ∈ Finset.range J, ∑ a ∈ Finset.range (3 ^ (k' + 1)),
          |h (k' + 1) a - h (l + 1) a| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => osc_perm hk j
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (osc (l + 1) (k' + 1) (by omega) hk) hJ0.le
  have hJ' : (J : ℝ) ≤ 3 ^ (l + 1) := by
    rw [hJ, pow_succ]; push_cast; linarith [show (0 : ℝ) < 3 ^ l by positivity]
  have q0 : (0 : ℝ) < 3 ^ (l + 1) := by positivity
  have : (A.card : ℝ) * (3 ^ (l + 1) / 2) ≤
      3 ^ (l + 1) * (3 ^ (k' + 1) * (C / ((l + 1 : ℕ) : ℝ) ^ 6)) :=
    up.trans (mul_le_mul_of_nonneg_right hJ' (by positivity))
  have r : (A.card : ℝ) ≤ 2 * C / ((l + 1 : ℕ) : ℝ) ^ 6 * 3 ^ (k' + 1) := by
    refine le_of_mul_le_mul_right (this.trans (le_of_eq ?_)) (show (0 : ℝ) < 3 ^ (l + 1) / 2 by positivity)
    ring
  exact r.trans (mul_le_mul_of_nonneg_right hl' (by positivity))

end CollatzConjecture.TaoDensity

/-!
# Integer weights and their one-step error

`H n = h (k n) n / n` with `k n = ⌊log₃ n⌋ + 1`. `exists_err` provides a summable `E ≥ 0` such that the
total weight of the predecessors of `z` under `T(2u) = u`, `T(2u+1) = 3u+2` is at most `H z + E z`.
This is the one-sided form of (4) in the note n-11bdcbd5b3.
-/

namespace CollatzConjecture.TaoDensity

/-- Resolution used at `n`. -/
def kk (n : ℕ) : ℕ := Nat.log 3 n + 1

/-- The integer weight. -/
noncomputable def H (n : ℕ) : ℝ := h (kk n) n / n

lemma H_nonneg (n : ℕ) : 0 ≤ H n := div_nonneg (h_nonneg _ _) (Nat.cast_nonneg _)

/-- A nonnegative function with summable bounds on the shells `[bᴸ, bᴸ⁺¹)`, `L ≥ L0`, is summable. -/
lemma shell_summable {b : ℕ} (hb : 1 < b) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (c : ℕ → ℝ)
    (hc : Summable c) (h : ∀ L, 1 ≤ L → ∑ n ∈ Finset.Ico (b ^ L) (b ^ (L + 1)), f n ≤ c L) :
    Summable f := by
  have hc0 : ∀ L, 1 ≤ L → 0 ≤ c L := fun L hL => (Finset.sum_nonneg fun _ _ => hf _).trans (h L hL)
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range (b ^ (N + 1)), f n ≤
      ∑ n ∈ Finset.range b, f n + ∑ L ∈ Finset.range N, c (L + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ (fun L => c (L + 1)), ← Finset.sum_range_add_sum_Ico _
        (Nat.pow_le_pow_right hb.le (show N + 1 ≤ N + 1 + 1 by omega))]
      linarith [h (N + 1) (by omega)]
  have hc' : Summable fun L => c (L + 1) := (summable_nat_add_iff 1).mpr hc
  refine summable_of_sum_range_le (c := ∑ n ∈ Finset.range b, f n + ∑' L, c (L + 1)) hf fun N => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
    ((Nat.lt_pow_self hb).le.trans (Nat.pow_le_pow_right hb.le N.le_succ))) fun _ _ _ => hf _).trans
    ((key N).trans (add_le_add le_rfl (hc'.sum_le_tsum _ fun L _ => hc0 _ (by omega))))

/-- Error from changing the resolution at the even predecessor. -/
noncomputable def e1 (z : ℕ) : ℝ := |h (kk (2 * z)) (2 * z) - h (kk z) (2 * z)| / (2 * z : ℕ)

/-- Errors at the odd predecessor `x`: resolution and rounding, seen from `z` in shell `L`. -/
noncomputable def e2 (L x : ℕ) : ℝ := |h (kk x) x - h L x| / x + h L x / (x * (3 * x + 1))

noncomputable def E (z : ℕ) : ℝ :=
  e1 z + if 3 * ((2 * z - 1) / 3) + 1 = 2 * z then e2 (Nat.log 3 z) ((2 * z - 1) / 3) else 0

lemma e1_nonneg (z : ℕ) : 0 ≤ e1 z := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

lemma e2_nonneg (L x : ℕ) : 0 ≤ e2 L x :=
  add_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (div_nonneg (h_nonneg _ _) (by positivity))

lemma E_nonneg (z : ℕ) : 0 ≤ E z := by
  unfold E; split_ifs
  · exact add_nonneg (e1_nonneg _) (e2_nonneg _ _)
  · exact add_nonneg (e1_nonneg _) le_rfl

lemma H_two (z : ℕ) (hz : 0 < z) : H (2 * z) ≤ H z + E z := by
  have a := h_two (Nat.log 3 z) z
  have b := le_abs_self (h (kk (2 * z)) (2 * z) - h (kk z) (2 * z))
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have c : H (2 * z) ≤ H z + e1 z := by
    unfold H e1; push_cast
    rw [← sub_nonneg]
    have : h (kk z) z / z + |h (kk (2 * z)) (2 * z) - h (kk z) (2 * z)| / (2 * z) -
        h (kk (2 * z)) (2 * z) / (2 * z) = (2 * h (kk z) z +
        |h (kk (2 * z)) (2 * z) - h (kk z) (2 * z)| - h (kk (2 * z)) (2 * z)) / (2 * z) := by
      field_simp
    rw [this]; refine div_nonneg ?_ (by positivity)
    change _ ≤ h (kk z) z at a
    change 1 / 2 * h (kk z) (2 * z) ≤ _ at a
    linarith
  refine c.trans (add_le_add le_rfl ?_)
  unfold E; split_ifs
  · linarith [e2_nonneg (Nat.log 3 z) ((2 * z - 1) / 3)]
  · linarith

lemma H_step (x z : ℕ) (e : 2 * z = 3 * x + 1) : H (2 * z) + H x ≤ H z + E z := by
  have a := h_step (Nat.log 3 z) x z e
  have hx0 : 0 < x := by omega
  have ex : (2 * z - 1) / 3 = x := by omega
  have hx : (0 : ℝ) < x := by exact_mod_cast hx0
  have ez : (z : ℝ) = (3 * x + 1) / 2 := by
    have : (2 : ℝ) * z = 3 * x + 1 := by exact_mod_cast e
    linarith
  have b1 := le_abs_self (h (kk (2 * z)) (2 * z) - h (kk z) (2 * z))
  have b2 := le_abs_self (h (kk x) x - h (Nat.log 3 z) x)
  unfold E
  rw [ex, if_pos e.symm]
  unfold H e1 e2
  push_cast
  change 3 / 2 * h (Nat.log 3 z) x + 1 / 2 * h (kk z) (2 * z) ≤ h (kk z) z at a
  generalize h (kk (2 * z)) (2 * z) = p at *
  generalize h (kk z) (2 * z) = q at *
  generalize h (kk z) z = r at *
  generalize h (kk x) x = s at *
  generalize h (Nat.log 3 z) x = u at *
  generalize |p - q| = A at *
  generalize |s - u| = B at *
  rw [ez, ← sub_nonneg]
  have : r / ((3 * x + 1) / 2) + (A / (2 * ((3 * x + 1) / 2)) + (B / x + u / (x * (3 * x + 1)))) -
      (p / (2 * ((3 * x + 1) / 2)) + s / x) =
      (2 * (r - (3 / 2 * u + 1 / 2 * q)) + (A - (p - q))) / (3 * x + 1) + (B - (s - u)) / x := by
    field_simp; ring
  rw [this]
  exact add_nonneg (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) hx.le)

lemma shell_kk {L n : ℕ} (h1 : 3 ^ L ≤ n) (h2 : n < 3 ^ (L + 1)) : Nat.log 3 n = L :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem E_summable : Summable E := by
  obtain ⟨C, hC, osc⟩ := h_osc
  have s6 : Summable fun L : ℕ => 1 / (L : ℝ) ^ 6 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have s3 : Summable fun L : ℕ => (1 / 3 : ℝ) ^ L :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine shell_summable (b := 3) (by norm_num) E E_nonneg
    (fun L => (5 * C + 9 * C) * (1 / (L : ℝ) ^ 6) + 9 * (1 + C) * (1 / 3 : ℝ) ^ L)
    ((s6.mul_left _).add (s3.mul_left _)) fun L hL => ?_
  have p0 : (0 : ℝ) < 3 ^ L := by positivity
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold E
  rw [Finset.sum_add_distrib]
  have A : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), e1 z ≤ 5 * C * (1 / (L : ℝ) ^ 6) := by
    have : ∀ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), e1 z ≤
        1 / (2 * 3 ^ L) * |h (L + 2) (2 * z) - h (L + 1) (2 * z)| := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_Ico.mp hz
      have k1 : kk z = L + 1 := by unfold kk; rw [shell_kk z1 z2]
      have z1' : (3 : ℝ) ^ L ≤ z := by exact_mod_cast z1
      have k2 : kk (2 * z) = L + 1 ∨ kk (2 * z) = L + 2 := by
        unfold kk
        rcases lt_or_ge (2 * z) (3 ^ (L + 1)) with c | c
        · left; rw [shell_kk (by omega) c]
        · right; rw [shell_kk c (by rw [pow_succ]; omega)]
      unfold e1
      rw [k1]
      rcases k2 with k2 | k2 <;> rw [k2]
      · rw [sub_self, abs_zero, zero_div]; positivity
      · rw [div_eq_inv_mul, ← one_div]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        push_cast
        gcongr
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum]
    have s : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), |h (L + 2) (2 * z) - h (L + 1) (2 * z)| ≤
        3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by
      refine le_trans ?_ (osc (L + 1) (L + 2) (by omega) (by omega))
      rw [← Finset.sum_image (g := fun z => 2 * z) (f := fun a => |h (L + 2) a - h (L + 1) a|)
        (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => abs_nonneg _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      have := (Finset.mem_Ico.mp hz).2
      rw [Finset.mem_range, pow_succ]; omega
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans ?_
    have m : C / ((L + 1 : ℕ) : ℝ) ^ 6 ≤ C * (1 / (L : ℝ) ^ 6) := by
      rw [mul_one_div]; push_cast; gcongr; linarith
    have e : 1 / (2 * 3 ^ L) * (3 ^ (L + 2) * (C / ((L + 1 : ℕ) : ℝ) ^ 6)) =
        9 / 2 * (C / ((L + 1 : ℕ) : ℝ) ^ 6) := by rw [pow_add]; field_simp; norm_num
    rw [e]
    have : 0 ≤ C * (1 / (L : ℝ) ^ 6) := by positivity
    linarith
  have B : ∑ z ∈ Finset.Ico (3 ^ L) (3 ^ (L + 1)), (if 3 * ((2 * z - 1) / 3) + 1 = 2 * z then
      e2 (Nat.log 3 z) ((2 * z - 1) / 3) else 0) ≤
      9 * C * (1 / (L : ℝ) ^ 6) + 9 * (1 + C) * (1 / 3 : ℝ) ^ L := by
    rw [← Finset.sum_filter]
    set Z := (Finset.Ico (3 ^ L) (3 ^ (L + 1))).filter fun z => 3 * ((2 * z - 1) / 3) + 1 = 2 * z
    have b : ∀ z ∈ Z, e2 (Nat.log 3 z) ((2 * z - 1) / 3) ≤
        (fun x => 3 / 3 ^ L * |h (L + 1) x - h L x| + 3 / 9 ^ L * (h (L + 1) x + |h (L + 1) x - h L x|))
          ((2 * z - 1) / 3) := by
      intro z hz
      obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
      obtain ⟨z1, z2⟩ := Finset.mem_Ico.mp hz
      rw [shell_kk z1 z2]
      generalize (2 * z - 1) / 3 = x at *
      obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
      have x1 : 3 ^ M ≤ x := by rw [pow_succ] at z1; omega
      have x2 : x < 3 ^ (M + 1 + 1) := by omega
      have x1' : (3 : ℝ) ^ (M + 1) / 3 ≤ x := by
        rw [pow_succ, mul_div_assoc, div_self (by norm_num), mul_one]; exact_mod_cast x1
      have k : kk x = M + 1 ∨ kk x = M + 1 + 1 := by
        unfold kk
        rcases lt_or_ge x (3 ^ (M + 1)) with c | c
        · left; rw [shell_kk x1 c]
        · right; rw [shell_kk c x2]
      have hx : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) x1'
      unfold e2
      refine add_le_add ?_ ?_
      · rcases k with k | k <;> rw [k]
        · rw [sub_self, abs_zero, zero_div]; positivity
        · rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [inv_le_comm₀ hx (by positivity), inv_div]; exact x1'
      · rw [div_eq_inv_mul]
        refine mul_le_mul ?_ ?_ (h_nonneg _ _) (by positivity)
        · rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
          have : ((3 : ℝ) ^ (M + 1) / 3) * (3 * (3 ^ (M + 1) / 3)) ≤ x * (3 * x + 1) :=
            mul_le_mul x1' (by linarith) (by positivity) hx.le
          refine le_trans (le_of_eq ?_) this
          rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring
        · linarith [neg_abs_le (h (M + 1 + 1) x - h (M + 1) x)]
    refine (Finset.sum_le_sum b).trans ?_
    rw [← Finset.sum_image (s := Z) (g := fun z => (2 * z - 1) / 3)
      (f := fun x => 3 / 3 ^ L * |h (L + 1) x - h L x| +
        3 / 9 ^ L * (h (L + 1) x + |h (L + 1) x - h L x|)) (fun a ha b hb e => by
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp hb).2
          simp only at e; omega)]
    have o := osc L (L + 1) hL (by omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (3 ^ (L + 1)))
      (fun x hx => ?_) fun x _ _ => ?_).trans ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hz, e⟩ := Finset.mem_filter.mp hz
      have := (Finset.mem_Ico.mp hz).2
      rw [Finset.mem_range]; omega
    · have := h_nonneg (L + 1) x; positivity
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h_sum]
      have q6 : C / (L : ℝ) ^ 6 ≤ C := div_le_self hC.le (one_le_pow₀ (by exact_mod_cast hL))
      have o2 : (3 : ℝ) ^ (L + 1) + ∑ x ∈ Finset.range (3 ^ (L + 1)), |h (L + 1) x - h L x| ≤
          3 ^ (L + 1) * (1 + C) := by
        have := mul_le_mul_of_nonneg_left q6 (show (0 : ℝ) ≤ 3 ^ (L + 1) by positivity)
        linarith
      refine (add_le_add (mul_le_mul_of_nonneg_left o (by positivity))
        (mul_le_mul_of_nonneg_left o2 (by positivity))).trans (le_of_eq ?_)
      rw [show (9 : ℝ) ^ L = 3 ^ L * 3 ^ L by rw [← mul_pow]; norm_num, one_div_pow, pow_succ]
      field_simp
      ring
  refine (add_le_add A B).trans (le_of_eq (by ring))

end CollatzConjecture.TaoDensity

/-!
# Parity blocks

`T` is the shortcut map. In a dyadic shell `[2ᵐ, 2ᵐ⁺¹)` the average of `√(Tˡ x)` is at most
`ρˡ √(2ᵐ⁺¹) + 20` with `ρ = (√(1/2) + √(3/2))/2 < 1` (`shell_sqrt`). Consequences:

* `bad_summable`: the numbers `x` for which the block of length `⌊log₂ x⌋` rises above `x^(26/25)`, or
  ends above `x^(19/20)`, have finite total weight `H`;
* `late_rare`: few `x` in a shell are above the bottom of the shell at some time in `[K, m]`.
-/

namespace CollatzConjecture.TaoDensity

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

lemma T_even (n : ℕ) : T (2 * n) = n := by simp [T]
lemma T_odd {n : ℕ} (hn : Odd n) : 2 * T n = 3 * n + 1 := by
  rw [T, if_neg (Nat.not_even_iff_odd.mpr hn)]
  obtain ⟨k, rfl⟩ := hn; omega

noncomputable def sg : ℝ := √(1 / 2)
noncomputable def ta : ℝ := √(3 / 2)
noncomputable def rh : ℝ := (sg + ta) / 2

lemma sg_pos : 0 < sg := Real.sqrt_pos.mpr (by norm_num)
lemma ta_pos : 0 < ta := Real.sqrt_pos.mpr (by norm_num)
lemma rh_pos : 0 < rh := by unfold rh; linarith [sg_pos, ta_pos]
lemma sg_le : sg ≤ 0.7072 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
lemma ta_le : ta ≤ 1.2248 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
lemma rh_le : rh ≤ 0.966 := by unfold rh; linarith [sg_le, ta_le]

lemma sum_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), f r = ∑ s ∈ Finset.range n, (f (2 * s) + f (2 * s + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Average of `√(Tˡ)` along an arithmetic progression of odd difference. -/
lemma ap_sqrt (l : ℕ) : ∀ (b d w : ℕ) (M : ℝ), Odd d → 0 ≤ M →
    (∀ r < 2 ^ l * w, ((b + d * r : ℕ) : ℝ) ≤ M) →
    ∑ r ∈ Finset.range (2 ^ l * w), √((T^[l] (b + d * r) : ℕ) : ℝ) ≤
      (2 ^ l * w : ℕ) * (rh ^ l * √M + 20 * (1 - rh ^ l)) := by
  induction l with
  | zero =>
    intro b d w M _ _ h
    refine (Finset.sum_le_sum fun r hr => Real.sqrt_le_sqrt (h r (Finset.mem_range.mp hr))).trans ?_
    simp
  | succ l ih =>
    intro b d w M hd hM h
    have hsplit : 2 ^ (l + 1) * w = 2 * (2 ^ l * w) := by rw [pow_succ]; ring
    rw [hsplit] at h ⊢
    set N := 2 ^ l * w with hN
    -- one class
    have ev : ∀ b0 : ℕ, Even b0 → (∀ s < N, ((b0 + 2 * d * s : ℕ) : ℝ) ≤ M) →
        ∑ s ∈ Finset.range N, √((T^[l + 1] (b0 + 2 * d * s) : ℕ) : ℝ) ≤
          (N : ℕ) * (rh ^ l * (sg * √M) + 20 * (1 - rh ^ l)) := by
      intro b0 ⟨c, hc⟩ hb
      have := ih c d w (M / 2) hd (by positivity) (fun s hs => by
        have := hb s hs; rw [hc] at this; push_cast at this ⊢; linarith)
      rw [show M / 2 = 1 / 2 * M by ring, Real.sqrt_mul (by norm_num)] at this
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)) this
      rw [Function.iterate_succ_apply, show b0 + 2 * d * s = 2 * (c + d * s) by rw [hc]; ring, T_even]
    have od : ∀ b0 : ℕ, Odd b0 → (∀ s < N, ((b0 + 2 * d * s : ℕ) : ℝ) ≤ M) →
        ∑ s ∈ Finset.range N, √((T^[l + 1] (b0 + 2 * d * s) : ℕ) : ℝ) ≤
          (N : ℕ) * (rh ^ l * (ta * √M + sg) + 20 * (1 - rh ^ l)) := by
      intro b0 ho hb
      have e : ∀ s, T (b0 + 2 * d * s) = T b0 + 3 * d * s := fun s => by
        have h1 := T_odd ho
        have h2 := T_odd (show Odd (b0 + 2 * d * s) from ho.add_even (by rw [mul_assoc]; exact even_two_mul _))
        nlinarith
      have := ih (T b0) (3 * d) w ((3 * M + 1) / 2) ((by decide : Odd 3).mul hd) (by positivity)
        (fun s hs => by
          have h1 := hb s hs
          have h2 := T_odd (show Odd (b0 + 2 * d * s) from
            ho.add_even (by rw [mul_assoc]; exact even_two_mul _))
          rw [e s] at h2
          have h3 : (2 : ℝ) * ((T b0 + 3 * d * s : ℕ) : ℝ) = 3 * ((b0 + 2 * d * s : ℕ) : ℝ) + 1 := by
            exact_mod_cast h2
          linarith)
      have sq : √((3 * M + 1) / 2) ≤ ta * √M + sg := by
        rw [show (3 * M + 1) / 2 = 3 / 2 * M + 1 / 2 by ring]
        refine (sqrt_add_le' (by positivity) (by norm_num)).trans ?_
        rw [Real.sqrt_mul (by norm_num)]; exact le_rfl
      refine (le_of_eq (Finset.sum_congr rfl fun s _ => ?_)).trans (this.trans ?_)
      · rw [Function.iterate_succ_apply, e]
      · have := rh_pos; gcongr
    have fin : (N : ℝ) * (rh ^ l * (sg * √M) + 20 * (1 - rh ^ l)) +
        N * (rh ^ l * (ta * √M + sg) + 20 * (1 - rh ^ l)) ≤
        ((2 * N : ℕ) : ℝ) * (rh ^ (l + 1) * √M + 20 * (1 - rh ^ (l + 1))) := by
      have p := pow_pos rh_pos l
      have q : 0 ≤ rh ^ l * (40 * (1 - rh) - sg) :=
        mul_nonneg p.le (by linarith [rh_le, sg_le])
      have q' := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) q
      push_cast
      rw [pow_succ]
      have e : sg + ta = 2 * rh := by unfold rh; ring
      have : ta = 2 * rh - sg := by linarith
      rw [this]
      linarith
    rw [sum_two_mul, Finset.sum_add_distrib]
    have r1 : ∀ s, b + d * (2 * s) = b + 2 * d * s := fun s => by ring
    have r2 : ∀ s, b + d * (2 * s + 1) = b + d + 2 * d * s := fun s => by ring
    have h1 : ∀ s < N, ((b + 2 * d * s : ℕ) : ℝ) ≤ M := fun s hs => by
      rw [← r1]; exact h _ (by omega)
    have h2 : ∀ s < N, ((b + d + 2 * d * s : ℕ) : ℝ) ≤ M := fun s hs => by
      rw [← r2]; exact h _ (by omega)
    simp_rw [r1, r2]
    rcases Nat.even_or_odd b with c | c
    · exact (add_le_add (ev b c h1) (od (b + d) (c.add_odd hd) h2)).trans fin
    · refine (add_le_add (od b c h1) (ev (b + d) (c.add_odd hd) h2)).trans ?_
      rw [add_comm]; exact fin

/-- The dyadic shell. -/
def sh (m : ℕ) : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))

lemma shell_sqrt {l m : ℕ} (hl : l ≤ m) :
    ∑ x ∈ sh m, √((T^[l] x : ℕ) : ℝ) ≤ 2 ^ m * (rh ^ l * √(2 ^ (m + 1)) + 20) := by
  have e : 2 ^ l * 2 ^ (m - l) = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hl]
  have := ap_sqrt l (2 ^ m) 1 (2 ^ (m - l)) (2 ^ (m + 1)) odd_one (by positivity) (fun r hr => by
    rw [e] at hr
    have : 2 ^ m + 1 * r ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    exact_mod_cast this)
  rw [e] at this
  have s : ∑ x ∈ sh m, √((T^[l] x : ℕ) : ℝ) =
      ∑ r ∈ Finset.range (2 ^ m), √((T^[l] (2 ^ m + 1 * r) : ℕ) : ℝ) := by
    unfold sh
    rw [Finset.sum_Ico_eq_sum_range, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega]
    simp
  rw [s]
  refine this.trans ?_
  push_cast
  have := pow_pos rh_pos l
  gcongr
  linarith

/-- Markov's inequality in a shell. -/
lemma shell_markov {l m : ℕ} (hl : l ≤ m) (A : Finset ℕ) (hA : A ⊆ sh m) (θ : ℝ)
    (h : ∀ x ∈ A, θ ≤ √((T^[l] x : ℕ) : ℝ)) :
    (A.card : ℝ) * θ ≤ 2 ^ m * (rh ^ l * √(2 ^ (m + 1)) + 20) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum h).trans ((Finset.sum_le_sum_of_subset_of_nonneg hA
    fun _ _ _ => Real.sqrt_nonneg _).trans (shell_sqrt hl))

open Classical in
/-- Few starts are above the bottom of their shell at some time in `[K, m]`. -/
theorem late_rare (ε : ℝ) (hε : 0 < ε) : ∃ K m0 : ℕ, ∀ m, m0 ≤ m →
    (((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ T^[l] x).card : ℝ) ≤ ε * 2 ^ m := by
  have r1 : rh < 1 := by linarith [rh_le]
  have s := summable_geometric_of_lt_one rh_pos.le r1
  have t1 : Filter.Tendsto (fun K : ℕ => rh ^ K * (√2 / (1 - rh))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one rh_pos.le r1).mul_const (√2 / (1 - rh))
  obtain ⟨K, hK⟩ := (t1.eventually (gt_mem_nhds (half_pos hε))).exists
  have q0 : 0 < (√2)⁻¹ := by positivity
  have q1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have t2 : Filter.Tendsto (fun m : ℕ => 20 * (((m : ℝ) + 1) * (√2)⁻¹ ^ m)) Filter.atTop (nhds 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one q0.le q1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1
    have := (a.add b).const_mul 20
    simp only [add_zero, mul_zero] at this
    refine this.congr fun m => by ring
  obtain ⟨m0, hm0⟩ := Filter.eventually_atTop.mp (t2.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨K, m0, fun m hm => ?_⟩
  have sub : ((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ T^[l] x) ⊆
      (Finset.Ico K (m + 1)).biUnion fun l => (sh m).filter fun x => 2 ^ m ≤ T^[l] x := by
    intro x hx
    obtain ⟨hx, l, a, b, c⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨a, by omega⟩, Finset.mem_filter.mpr ⟨hx, c⟩⟩
  have pm : (0 : ℝ) < √2 ^ m := by positivity
  have e2 : √((2 : ℝ) ^ m) = √2 ^ m := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  have one : ∀ l ∈ Finset.Ico K (m + 1), (((sh m).filter fun x => 2 ^ m ≤ T^[l] x).card : ℝ) ≤
      2 ^ m * (rh ^ l * √2 + 20 * (√2)⁻¹ ^ m) := by
    intro l hl
    have := shell_markov (by have := Finset.mem_Ico.mp hl; omega : l ≤ m) _
      (Finset.filter_subset (fun x => 2 ^ m ≤ T^[l] x) (sh m)) (√2 ^ m) (fun x hx => by
        rw [← e2]; exact Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_filter.mp hx).2))
    rw [← le_div_iff₀ pm] at this
    refine this.trans (le_of_eq ?_)
    rw [pow_succ, Real.sqrt_mul (by positivity), e2, inv_pow]
    field_simp
  have c1 : (((sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ T^[l] x).card : ℝ) ≤
      ∑ l ∈ Finset.Ico K (m + 1), 2 ^ m * (rh ^ l * √2 + 20 * (√2)⁻¹ ^ m) :=
    le_trans (by exact_mod_cast (Finset.card_le_card sub).trans Finset.card_biUnion_le)
      (Finset.sum_le_sum one)
  refine c1.trans ?_
  rw [← Finset.mul_sum, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have g : ∑ l ∈ Finset.Ico K (m + 1), rh ^ l ≤ rh ^ K / (1 - rh) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one rh_pos.le r1]
    exact mul_le_mul_of_nonneg_left (s.sum_le_tsum _ fun _ _ => by have := rh_pos; positivity)
      (by have := rh_pos; positivity)
  have g1 := mul_le_mul_of_nonneg_right g (Real.sqrt_nonneg 2)
  have g2 : ((m + 1 - K : ℕ) : ℝ) * (20 * (√2)⁻¹ ^ m) ≤ 20 * (((m : ℝ) + 1) * (√2)⁻¹ ^ m) := by
    have : ((m + 1 - K : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.sub_le _ _
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 20 * (√2)⁻¹ ^ m by positivity)
    linarith
  have g3 : rh ^ K / (1 - rh) * √2 = rh ^ K * (√2 / (1 - rh)) := by ring
  rw [g3] at g1
  linarith [hm0 m hm]

/-- A number whose first block rises too high or does not come down. -/
def Bad (x : ℕ) : Prop :=
  (∃ l ≤ Nat.log 2 x, (x : ℝ) ^ (26 / 25 : ℝ) < (T^[l] x : ℕ)) ∨
    (x : ℝ) ^ (19 / 20 : ℝ) < (T^[Nat.log 2 x] x : ℕ)

open Classical in
lemma bad_card (m : ℕ) : (((sh m).filter Bad).card : ℝ) ≤
    22 * (m + 2) * 2 ^ m * (2 : ℝ) ^ (-(m : ℝ) / 50) := by
  have lg : ∀ x ∈ sh m, Nat.log 2 x = m := fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hx; exact Nat.log_eq_of_pow_le_of_lt_pow a b
  have lo : ∀ x ∈ sh m, (2 : ℝ) ^ m ≤ x := fun x hx => by exact_mod_cast (Finset.mem_Ico.mp hx).1
  have p2 : ∀ a : ℝ, (0 : ℝ) < 2 ^ a := fun a => Real.rpow_pos_of_pos two_pos a
  -- square roots of powers of a shell element
  have rt : ∀ x ∈ sh m, ∀ e : ℝ, 0 ≤ e → ∀ v : ℕ, (x : ℝ) ^ e < v → (2 : ℝ) ^ (m * e / 2) ≤ √(v : ℝ) := by
    intro x hx e he v hv
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    refine le_trans (le_of_eq ?_) ((Real.rpow_le_rpow (by positivity) (lo x hx) he).trans hv.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1; push_cast; ring
  have s2 : √((2 : ℝ) ^ (m + 1)) = √2 * 2 ^ ((m : ℝ) / 2) := by
    rw [pow_succ, mul_comm, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (2 ^ m),
      ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  have r2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hr1 : rh ≤ 1 := by linarith [rh_le]
  have A : ∀ l ∈ Finset.range (m + 1),
      (((sh m).filter fun x : ℕ => (x : ℝ) ^ (26 / 25 : ℝ) < (T^[l] x : ℕ)).card : ℝ) ≤
        22 * 2 ^ m * (2 : ℝ) ^ (-(m : ℝ) / 50) := by
    intro l hl
    have := shell_markov (by have := Finset.mem_range.mp hl; omega : l ≤ m) _
      (Finset.filter_subset (fun x : ℕ => (x : ℝ) ^ (26 / 25 : ℝ) < (T^[l] x : ℕ)) (sh m)) _
      (fun x hx => rt x (Finset.mem_filter.mp hx).1 (26 / 25) (by norm_num) _ (Finset.mem_filter.mp hx).2)
    rw [← le_div_iff₀ (p2 _)] at this
    refine this.trans ?_
    rw [div_le_iff₀ (p2 _), mul_assoc, ← Real.rpow_add two_pos,
      show -(m : ℝ) / 50 + m * (26 / 25) / 2 = m / 2 by ring, s2, mul_comm (22 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ ((m : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : rh ^ l * (√2 * 2 ^ ((m : ℝ) / 2)) ≤ 1 * (2 * 2 ^ ((m : ℝ) / 2)) := by
      have := pow_le_one₀ (n := l) rh_pos.le hr1; gcongr
    linarith
  have B : (((sh m).filter fun x : ℕ => (x : ℝ) ^ (19 / 20 : ℝ) < (T^[m] x : ℕ)).card : ℝ) ≤
        22 * 2 ^ m * (2 : ℝ) ^ (-(m : ℝ) / 50) := by
    have := shell_markov (le_refl m) _
      (Finset.filter_subset (fun x : ℕ => (x : ℝ) ^ (19 / 20 : ℝ) < (T^[m] x : ℕ)) (sh m)) _
      (fun x hx => rt x (Finset.mem_filter.mp hx).1 (19 / 20) (by norm_num) _ (Finset.mem_filter.mp hx).2)
    rw [← le_div_iff₀ (p2 _)] at this
    refine this.trans ?_
    rw [div_le_iff₀ (p2 _), mul_assoc, ← Real.rpow_add two_pos,
      show -(m : ℝ) / 50 + m * (19 / 20) / 2 = 91 / 200 * m by ring, s2, mul_comm (22 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ 2 ^ (91 / 200 * (m : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    have h3 : rh * √2 ≤ (2 : ℝ) ^ (91 / 200 : ℝ) := by
      have a : rh * √2 ≤ 1.3666 := by
        have : rh * √2 = (1 + √3) / 2 := by
          unfold rh sg ta
          have h1 : √(1 / 2) * √2 = 1 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
          have h2 : √(3 / 2) * √2 = √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
          linear_combination (h1 + h2) / 2
        have : √3 ≤ 1.7321 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        linarith
      refine a.trans ?_
      rw [show (91 / 200 : ℝ) = (91 : ℕ) * (1 / (200 : ℕ)) by norm_num, Real.rpow_mul two_pos.le,
        Real.rpow_natCast, one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity)
          (by norm_num), Real.rpow_natCast]
      norm_num
    have h2 : rh ^ m * (√2 * 2 ^ ((m : ℝ) / 2)) ≤ 2 * 2 ^ (91 / 200 * (m : ℝ)) := by
      have e : (2 : ℝ) ^ ((m : ℝ) / 2) = √2 ^ m := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [e, show rh ^ m * (√2 * √2 ^ m) = √2 * (rh * √2) ^ m by rw [mul_pow]; ring,
        Real.rpow_mul two_pos.le, Real.rpow_natCast]
      have := rh_pos
      gcongr
    linarith
  have sub : (sh m).filter Bad ⊆ ((Finset.range (m + 1)).biUnion fun l =>
      (sh m).filter fun x : ℕ => (x : ℝ) ^ (26 / 25 : ℝ) < (T^[l] x : ℕ)) ∪
      (sh m).filter fun x : ℕ => (x : ℝ) ^ (19 / 20 : ℝ) < (T^[m] x : ℕ) := by
    intro x hx
    obtain ⟨hx, hb⟩ := Finset.mem_filter.mp hx
    unfold Bad at hb
    rw [lg x hx] at hb
    rcases hb with ⟨l, a, b⟩ | b
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨l, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, b⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, b⟩)
  have c := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_biUnion_le _))
  have c' : (((sh m).filter Bad).card : ℝ) ≤ ∑ l ∈ Finset.range (m + 1),
      (((sh m).filter fun x : ℕ => (x : ℝ) ^ (26 / 25 : ℝ) < (T^[l] x : ℕ)).card : ℝ) +
      (((sh m).filter fun x : ℕ => (x : ℝ) ^ (19 / 20 : ℝ) < (T^[m] x : ℕ)).card : ℝ) := by
    exact_mod_cast c
  refine c'.trans ((add_le_add (Finset.sum_le_sum A) B).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end CollatzConjecture.TaoDensity

/-!
# The bad numbers have finite weight, and a flow inequality

* `bad_summable`: `Σ H` over the bad numbers converges.
* `flow`: a finite set `S` of starts whose stopped paths meet `S` at most `K` times has weight at most
  `K` times the weight of the terminal set plus `K` times the total one-step error (inequality (7) of
  the note n-11bdcbd5b3).
-/

namespace CollatzConjecture.TaoDensity

open Classical in
theorem bad_summable : Summable fun n => if Bad n then H n else 0 := by
  obtain ⟨C, hC, osc⟩ := h_osc
  set r : ℝ := (3 / 4 : ℝ) ^ (1 / 100 : ℝ) with hr
  have r0 : 0 < r := by positivity
  have r1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have s6 : Summable fun L : ℕ => 1 / (L : ℝ) ^ 6 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have s1 : Summable fun m : ℕ => (m : ℝ) * r ^ m := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg r0.le])
  have s0 := summable_geometric_of_lt_one r0.le r1
  refine shell_summable (b := 2) (by norm_num) _ (fun n => by split_ifs <;> [exact H_nonneg n; rfl])
    (fun m => 66 * (m * r ^ m + 2 * r ^ m) + 12 * C * 100 ^ 6 * (1 / (m : ℝ) ^ 6))
    (((s1.add (s0.mul_left 2)).mul_left 66).add (s6.mul_left _)) fun m hm => ?_
  change ∑ n ∈ sh m, _ ≤ _
  rw [← Finset.sum_filter]
  set a := m / 100 with ha
  set K := Nat.log 3 (2 ^ m) + 1 with hK
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  have aK : a + 1 ≤ K := by
    have : 3 ^ a ≤ 2 ^ m := by
      calc 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
        _ = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  have K1 : 2 ^ m < 3 ^ K := Nat.lt_pow_succ_log_self (by norm_num) _
  have K2 : (3 : ℝ) ^ K ≤ 3 * 2 ^ m := by
    have : 3 ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
    rw [hK, pow_succ, mul_comm]
    have : (3 : ℝ) ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := by exact_mod_cast this
    linarith
  set B := (sh m).filter Bad with hB
  have pt : ∀ b ∈ B, H b ≤ 1 / 2 ^ m * (3 ^ (a + 1) + |h (K + 1) b - h (a + 1) b| +
      if b < 3 ^ K then |h K b - h (a + 1) b| else 0) := by
    intro b hb
    obtain ⟨b1, b2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    have b1' : (2 : ℝ) ^ m ≤ b := by exact_mod_cast b1
    have k1 : K ≤ kk b := by
      have := Nat.log_mono_right (b := 3) b1; unfold kk; omega
    have k2 : b < 3 ^ (K + 1) := by rw [pow_succ] at b2 ⊢; omega
    have k3 : kk b ≤ K + 1 := by
      have := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos m; omega) k2; unfold kk; omega
    have hb0 : b < 3 ^ kk b := Nat.lt_pow_succ_log_self (by norm_num) _
    have key : h (kk b) b ≤ 3 ^ (a + 1) + |h (K + 1) b - h (a + 1) b| +
        if b < 3 ^ K then |h K b - h (a + 1) b| else 0 := by
      have l := h_le (a + 1) b
      rcases (show kk b = K ∨ kk b = K + 1 by omega) with k | k
      · rw [k] at hb0 ⊢; rw [if_pos hb0]
        linarith [le_abs_self (h K b - h (a + 1) b), abs_nonneg (h (K + 1) b - h (a + 1) b)]
      · rw [k]
        have : 0 ≤ if b < 3 ^ K then |h K b - h (a + 1) b| else 0 := by split_ifs <;> positivity
        linarith [le_abs_self (h (K + 1) b - h (a + 1) b)]
    unfold H
    rw [div_eq_inv_mul, ← one_div]
    exact mul_le_mul (one_div_le_one_div_of_le p2 b1') key (h_nonneg _ _) (by positivity)
  refine (Finset.sum_le_sum pt).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have o1 : ∑ b ∈ B, |h (K + 1) b - h (a + 1) b| ≤ 3 ^ (K + 1) * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => abs_nonneg _).trans
      (osc (a + 1) (K + 1) (by omega) (by omega))
    have b2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
    rw [Finset.mem_range]; rw [pow_succ] at b2 ⊢; omega
  have o2 : ∑ b ∈ B, (if b < 3 ^ K then |h K b - h (a + 1) b| else 0) ≤
      3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => abs_nonneg _).trans
      (osc (a + 1) K (by omega) aK)
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q : C / ((a + 1 : ℕ) : ℝ) ^ 6 ≤ C * 100 ^ 6 * (1 / (m : ℝ) ^ 6) := by
    have : (m : ℝ) / 100 ≤ ((a + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : m ≤ (a + 1) * 100)
    calc C / ((a + 1 : ℕ) : ℝ) ^ 6 ≤ C / ((m : ℝ) / 100) ^ 6 := by gcongr
      _ = _ := by field_simp
  have c := bad_card m
  rw [← hB] at c
  have e3 : (3 : ℝ) ^ (a + 1) * 2 ^ (-(m : ℝ) / 50) ≤ 3 * r ^ m := by
    have e1 : (3 : ℝ) ^ a ≤ 3 ^ ((m : ℝ) / 100) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : a * 100 ≤ m)
    have e2 : (3 : ℝ) ^ ((m : ℝ) / 100) * 2 ^ (-(m : ℝ) / 50) = r ^ m := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show -(m : ℝ) / 50 = 2 * (-((m : ℝ) / 100)) by ring, Real.rpow_mul (by norm_num),
        Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by positivity)]
      norm_num
      congr 1; ring
    rw [pow_succ, ← e2]
    have : (0 : ℝ) < 2 ^ (-(m : ℝ) / 50) := by positivity
    nlinarith
  have t1 : (B.card : ℝ) * 3 ^ (a + 1) ≤ 2 ^ m * (66 * (m * r ^ m + 2 * r ^ m)) := by
    calc (B.card : ℝ) * 3 ^ (a + 1) ≤ 22 * (m + 2) * 2 ^ m * 2 ^ (-(m : ℝ) / 50) * 3 ^ (a + 1) := by gcongr
      _ = 22 * (m + 2) * 2 ^ m * (3 ^ (a + 1) * 2 ^ (-(m : ℝ) / 50)) := by ring
      _ ≤ 22 * (m + 2) * 2 ^ m * (3 * r ^ m) := by gcongr
      _ = _ := by ring
  have t2 : (3 : ℝ) ^ (K + 1) * (C / ((a + 1 : ℕ) : ℝ) ^ 6) + 3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) ≤
      2 ^ m * (12 * C * 100 ^ 6 * (1 / (m : ℝ) ^ 6)) := by
    calc _ = 4 * 3 ^ K * (C / ((a + 1 : ℕ) : ℝ) ^ 6) := by rw [pow_succ]; ring
      _ ≤ 4 * (3 * 2 ^ m) * (C * 100 ^ 6 * (1 / (m : ℝ) ^ 6)) := by gcongr
      _ = _ := by ring
  rw [one_div, inv_mul_le_iff₀ p2]
  linarith

/-- Predecessors of `z` carry at most the weight of `z` plus the error. -/
lemma pred_sum (F : Finset ℕ) (z : ℕ) (hz : 0 < z) (hF : ∀ x ∈ F, T x = z) :
    ∑ x ∈ F, H x ≤ H z + E z := by
  have cl : ∀ x ∈ F, x = 2 * z ∨ 2 * z = 3 * x + 1 := by
    intro x hx
    have := hF x hx
    rcases Nat.even_or_odd x with c | c
    · obtain ⟨k, hk⟩ := even_iff_two_dvd.mp c
      left; rw [hk, T_even] at this; omega
    · right; rw [← this]; exact T_odd c
  by_cases c : ∃ x ∈ F, 2 * z = 3 * x + 1
  · obtain ⟨x, _, e⟩ := c
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {2 * z, x}) (fun y hy => ?_)
      fun _ _ _ => H_nonneg _) ?_
    · rcases cl y hy with c | c
      · simp [c]
      · have : y = x := by omega
        simp [this]
    · rw [Finset.sum_pair (by omega)]; exact H_step x z e
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {2 * z}) (fun y hy => ?_)
      fun _ _ _ => H_nonneg _) ?_
    · rcases cl y hy with c' | c'
      · simp [c']
      · exact (c ⟨y, hy, c'⟩).elim
    · rw [Finset.sum_singleton]; exact H_two z hz

/-- Flow inequality. `g` counts earlier visits to `S`. -/
lemma flow (S V : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] (g : ℕ → ℕ) (K : ℕ)
    (hV0 : ∀ z ∈ V, 0 < z) (hT : ∀ x ∈ V, ¬ A x → T x ∈ V) (hS : S ⊆ V) (hg : ∀ z, g z ≤ K)
    (hst : ∀ x ∈ V, ¬ A x → g x + (if x ∈ S then 1 else 0) ≤ g (T x)) :
    ∑ x ∈ S, H x ≤ (K + 1) * (∑ x ∈ V.filter A, H x + ∑ x ∈ V, E x) := by
  set V' := V.filter fun x => ¬ A x
  have h1 : ∑ x ∈ V', (H x * g x + if x ∈ S then H x else 0) ≤ ∑ x ∈ V', H x * g (T x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    have : (g x : ℝ) + (if x ∈ S then 1 else 0) ≤ g (T x) := by exact_mod_cast hst x a b
    have := mul_le_mul_of_nonneg_left this (H_nonneg x)
    refine le_trans (le_of_eq ?_) this
    split_ifs <;> ring
  have h2 : ∑ x ∈ V', H x * g (T x) ≤ ∑ z ∈ V, (g z : ℝ) * (H z + E z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := V') (t := V) (g := T)
      (fun x hx => hT x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_le_sum fun z hz => ?_
    calc ∑ x ∈ V'.filter (fun x => T x = z), H x * g (T x)
        = g z * ∑ x ∈ V'.filter (fun x => T x = z), H x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (pred_sum _ z (hV0 z hz) fun x hx => (Finset.mem_filter.mp hx).2) (Nat.cast_nonneg _)
  have h3 : ∑ z ∈ V, (g z : ℝ) * (H z + E z) =
      ∑ x ∈ V.filter A, (g x : ℝ) * H x + ∑ x ∈ V', H x * g x + ∑ x ∈ V, (g x : ℝ) * E x := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not V A]
    congr 2
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have gK : ∀ z, (g z : ℝ) ≤ K := fun z => by exact_mod_cast hg z
  have h4 : ∑ x ∈ V.filter A, (g x : ℝ) * H x ≤ K * ∑ x ∈ V.filter A, H x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (gK x) (H_nonneg x)
  have h5 : ∑ x ∈ V, (g x : ℝ) * E x ≤ K * ∑ x ∈ V, E x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (gK x) (E_nonneg x)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at h1
  have h6 : ∑ x ∈ S, H x ≤ ∑ x ∈ V.filter A, H x + ∑ x ∈ V'.filter (fun x => x ∈ S), H x := by
    rw [← Finset.sum_filter_add_sum_filter_not S A]
    refine add_le_add ?_ ?_ <;>
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => H_nonneg _
    · exact Finset.filter_subset_filter _ hS hx
    · obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS a, b⟩, a⟩
  have h7 : 0 ≤ ∑ x ∈ V, E x := Finset.sum_nonneg fun _ _ => E_nonneg _
  linarith

end CollatzConjecture.TaoDensity

namespace CollatzConjecture.TaoDensity
open Filter Topology

/-- The `T`-orbit stays above `Y`. -/
def Nev (Y x : ℕ) : Prop := ∀ j, Y < T^[j] x

lemma Nev.iter {Y x : ℕ} (hx : Nev Y x) (i : ℕ) : Nev Y (T^[i] x) := fun j => by
  rw [← Function.iterate_add_apply]; exact hx _

lemma path_bound {Y : ℕ} (hY : 1 ≤ Y) : ∀ y, Nev Y y →
    ∃ N, Bad (T^[N] y) ∧ ∀ l ≤ N, ((T^[l] y : ℕ) : ℝ) ≤ (y : ℝ) ^ (26 / 25 : ℝ) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    have y1 : 1 < y := lt_of_le_of_lt hY (hy 0)
    have y1' : (1 : ℝ) < y := by exact_mod_cast y1
    by_cases b : Bad y
    · refine ⟨0, b, fun l hl => ?_⟩
      obtain rfl : l = 0 := by omega
      exact Real.self_le_rpow_of_one_le y1'.le (by norm_num)
    · have b' := b
      unfold Bad at b'; push Not at b'
      obtain ⟨b1, b2⟩ := b'
      set m := Nat.log 2 y
      have lt : T^[m] y < y := by
        have : (y : ℝ) ^ (19 / 20 : ℝ) < y := Real.rpow_lt_self_of_one_lt y1' (by norm_num)
        exact_mod_cast b2.trans_lt this
      obtain ⟨N, hN, hl⟩ := ih _ lt (hy.iter m)
      refine ⟨N + m, by rw [Function.iterate_add_apply]; exact hN, fun l hl' => ?_⟩
      rcases le_or_gt l m with c | c
      · exact b1 l c
      · have := hl (l - m) (by omega)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel c.le] at this
        refine this.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) b2 (by norm_num)).trans ?_)
        rw [← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le y1'.le (by norm_num)

open Classical in
/-- One dyadic shell, starts prime to `3`. -/
theorem shell_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ m,
    (((sh m).filter fun x => ¬ 3 ∣ x ∧ Nev Y x).card : ℝ) ≤ ε * 2 ^ m := by
  obtain ⟨t, ht, k0, low⟩ := low_rare (ε / 48) (by positivity)
  obtain ⟨K, m1, late⟩ := late_rare (ε / 4) (by positivity)
  set δ := t * ε / (8 * (K + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have sm : Summable fun n => (if Bad n then H n else 0) + E n := bad_summable.add E_summable
  obtain ⟨s0, hs0⟩ := summable_iff_vanishing_norm.mp sm δ δ0
  set m2 := max (max m1 (2 * k0)) 100
  refine ⟨max (s0.sup id) (2 ^ (m2 + 1)), fun Y hY m => ?_⟩
  have Y1 : 1 ≤ Y := (Nat.one_le_two_pow.trans (le_max_right _ _)).trans hY
  rcases le_or_gt (2 ^ (m + 1)) Y with c | c
  · rw [Finset.filter_eq_empty_iff.mpr]
    · simp; positivity
    · rintro x hx ⟨_, h⟩
      have := h 0; have := (Finset.mem_Ico.mp hx).2
      simp only [Function.iterate_zero, id] at *; omega
  have hm : m2 < m + 1 + 0 := by
    have : 2 ^ (m2 + 1) < 2 ^ (m + 1) := ((le_max_right _ _).trans hY).trans_lt c
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this; omega
  have hm1 : m1 ≤ m := by have := le_max_left (max m1 (2 * k0)) 100; have := le_max_left m1 (2 * k0); omega
  have hmk : 2 * k0 ≤ m := by
    have := le_max_left (max m1 (2 * k0)) 100; have := le_max_right m1 (2 * k0); omega
  have hm100 : 100 ≤ m := by have := le_max_right (max m1 (2 * k0)) 100; omega
  set L := (sh m).filter fun x => ∃ l, K ≤ l ∧ l ≤ m ∧ 2 ^ m ≤ T^[l] x
  set S := ((sh m).filter fun x => ¬ 3 ∣ x ∧ Nev Y x) \ L with hSdef
  have Sm : ∀ x ∈ S, x ∈ sh m ∧ ¬ 3 ∣ x ∧ Nev Y x ∧ ∀ l, K ≤ l → l ≤ m → T^[l] x < 2 ^ m := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨a, a1, a2⟩ := Finset.mem_filter.mp a
    refine ⟨a, a1, a2, fun l h1 h2 => ?_⟩
    by_contra h3
    exact b (Finset.mem_filter.mpr ⟨a, l, h1, h2, not_lt.mp h3⟩)
  have ex : ∀ x, Nev Y x → ∃ N, Bad (T^[N] x) := fun x hx =>
    let ⟨N, h, _⟩ := path_bound Y1 x hx; ⟨N, h⟩
  -- the stopping time
  set N : ℕ → ℕ := fun x => if h : ∃ N, Bad (T^[N] x) then Nat.find h else 0 with hN
  have N1 : ∀ x ∈ S, Bad (T^[N x] x) := fun x hx => by
    have e := ex x (Sm x hx).2.2.1
    simp only [hN, dif_pos e]; exact Nat.find_spec e
  have N2 : ∀ x ∈ S, ∀ j, Bad (T^[j] x) → N x ≤ j := fun x hx j hj => by
    have e : ∃ N, Bad (T^[N] x) := ⟨j, hj⟩
    simp only [hN, dif_pos e]; exact Nat.find_min' e hj
  -- after time `K` the path stays below the shell
  have below : ∀ x ∈ S, ∀ i, K ≤ i → i ≤ N x → T^[i] x < 2 ^ m := by
    intro x hx i h1 h2
    obtain ⟨xs, _, xn, xl⟩ := Sm x hx
    rcases le_or_gt i m with c | c
    · exact xl i h1 c
    · obtain ⟨x1, x2⟩ := Finset.mem_Ico.mp xs
      have nb : ¬ Bad x := fun b => by have := N2 x hx 0 b; omega
      unfold Bad at nb; push Not at nb
      have nb2 := nb.2
      rw [Nat.log_eq_of_pow_le_of_lt_pow x1 x2] at nb2
      obtain ⟨M, hM, hl⟩ := path_bound Y1 _ (xn.iter m)
      rw [← Function.iterate_add_apply] at hM
      have := N2 x hx _ hM
      have h3 := hl (i - m) (by omega)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel c.le] at h3
      have x0 : (0 : ℝ) < x := by exact_mod_cast (Nat.two_pow_pos m).trans_le x1
      have h4 : ((T^[i] x : ℕ) : ℝ) < 2 ^ m := by
        refine h3.trans_lt ((Real.rpow_le_rpow (Nat.cast_nonneg _) nb2 (by norm_num)).trans_lt ?_)
        rw [← Real.rpow_mul x0.le]
        have x2' : (x : ℝ) < 2 ^ (m + 1) := by exact_mod_cast x2
        refine (Real.rpow_lt_rpow x0.le x2' (by norm_num)).trans_le ?_
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (100 : ℝ) ≤ m := by exact_mod_cast hm100
        push_cast; linarith
      exact_mod_cast h4
  -- vertices of the stopped paths, and the visit count
  set I := S.sigma fun x => Finset.range (N x + 1) with hI
  set V := I.image fun p => T^[p.2] p.1 with hV
  set cnt : (Σ _ : ℕ, ℕ) → ℕ := fun p => ((Finset.range p.2).filter fun i => T^[i] p.1 ∈ S).card
  set g : ℕ → ℕ := fun z => (I.filter fun p => T^[p.2] p.1 = z).sup cnt with hg
  have mI : ∀ x j, (⟨x, j⟩ : Σ _ : ℕ, ℕ) ∈ I ↔ x ∈ S ∧ j ≤ N x := fun x j => by
    rw [hI, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]
  have VY : ∀ z ∈ V, Y < z := by
    intro z hz
    obtain ⟨⟨x, j⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    exact (Sm x ((mI x j).mp hp).1).2.2.1 j
  have cK : ∀ p ∈ I, cnt p ≤ K := by
    rintro ⟨x, j⟩ hp
    obtain ⟨hx, hj⟩ := (mI x j).mp hp
    calc cnt ⟨x, j⟩ ≤ (Finset.range K).card := Finset.card_le_card fun i hi => by
          obtain ⟨a, b⟩ := Finset.mem_filter.mp hi
          have a' : i < j := Finset.mem_range.mp a
          by_contra c
          have := below x hx i (by simpa using c) (by omega)
          have := (Finset.mem_Ico.mp (Sm _ b).1).1
          simp only at this; omega
      _ = K := Finset.card_range K
  have fl := flow S V Bad g K (fun z hz => by have := VY z hz; omega)
    (fun x hx hb => by
      obtain ⟨⟨s, j⟩, hp, e⟩ := Finset.mem_image.mp hx
      obtain ⟨hs, hj⟩ := (mI s j).mp hp
      simp only at e
      have : j ≠ N s := by rintro rfl; exact hb (e ▸ N1 s hs)
      refine Finset.mem_image.mpr ⟨⟨s, j + 1⟩, (mI _ _).mpr ⟨hs, by omega⟩, ?_⟩
      simp only [Function.iterate_succ_apply', e])
    (fun x hx => Finset.mem_image.mpr ⟨⟨x, 0⟩, (mI _ _).mpr ⟨hx, Nat.zero_le _⟩, rfl⟩)
    (fun z => Finset.sup_le fun p hp => cK p (Finset.mem_filter.mp hp).1)
    (fun x hx hb => by
      have ne : (I.filter fun p => T^[p.2] p.1 = x).Nonempty := by
        obtain ⟨p, hp, e⟩ := Finset.mem_image.mp hx
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, e⟩⟩
      obtain ⟨⟨s, j⟩, hp, e⟩ := Finset.exists_mem_eq_sup _ ne cnt
      obtain ⟨hp, e'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hs, hj⟩ := (mI s j).mp hp
      simp only at e'
      have hj' : j ≠ N s := by rintro rfl; exact hb (e' ▸ N1 s hs)
      have m' : (⟨s, j + 1⟩ : Σ _ : ℕ, ℕ) ∈ I.filter fun p => T^[p.2] p.1 = T x :=
        Finset.mem_filter.mpr ⟨(mI _ _).mpr ⟨hs, by omega⟩, by
          simp only [Function.iterate_succ_apply', e']⟩
      refine le_trans (le_of_eq ?_) (Finset.le_sup (f := cnt) m')
      change (I.filter fun p => T^[p.2] p.1 = x).sup cnt + _ = _
      rw [e]
      change _ = ((Finset.range (j + 1)).filter fun i => T^[i] s ∈ S).card
      rw [Finset.range_add_one, Finset.filter_insert]
      simp only [e']
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl)
  have tail : ∑ x ∈ V.filter Bad, H x + ∑ x ∈ V, E x ≤ δ := by
    have := hs0 V (Finset.disjoint_left.mpr fun z hz h => by
      have h1 := VY z hz
      have h2 : z ≤ s0.sup id := Finset.le_sup (f := id) h
      have := (le_max_left (s0.sup id) (2 ^ (m2 + 1))).trans hY
      omega)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter] at this
    exact (le_abs_self _).trans this.le
  have HS : ∑ x ∈ S, H x ≤ t * ε / 8 := by
    refine (fl.trans (mul_le_mul_of_nonneg_left tail (by positivity))).trans (le_of_eq ?_)
    rw [hδ]; field_simp
  -- counting `S`
  set k := Nat.log 3 (2 ^ m) + 1 with hk
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  have kk0 : k0 ≤ k := by
    have : 3 ^ k0 ≤ 2 ^ m := by
      calc 3 ^ k0 ≤ 4 ^ k0 := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * k0) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmk
    have := Nat.le_log_of_pow_le (by norm_num) this
    omega
  have K1 : 2 ^ m < 3 ^ k := Nat.lt_pow_succ_log_self (by norm_num) _
  have K2 : (3 : ℝ) ^ k ≤ 3 * 2 ^ m := by
    have : 3 ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
    rw [hk, pow_succ, mul_comm]
    have : (3 : ℝ) ^ Nat.log 3 (2 ^ m) ≤ 2 ^ m := by exact_mod_cast this
    linarith
  have big : ((S.filter fun x => t ≤ h (kk x) x).card : ℝ) ≤ ε / 4 * 2 ^ m := by
    have h1 : ((S.filter fun x => t ≤ h (kk x) x).card : ℝ) * (t / 2 ^ (m + 1)) ≤ ∑ x ∈ S, H x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ => H_nonneg _)
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
      obtain ⟨a1, a2⟩ := Finset.mem_Ico.mp (Sm x a).1
      have a2' : (x : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast a2.le
      have x0 : (0 : ℝ) < x := by exact_mod_cast (Nat.two_pow_pos m).trans_le a1
      unfold H
      exact div_le_div₀ (h_nonneg _ _) b x0 a2'
    have h2 := h1.trans HS
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
    refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) ht
    rw [pow_succ]; ring
  have small : ((S.filter fun x => ¬ t ≤ h (kk x) x).card : ℝ) ≤ ε / 4 * 2 ^ m := by
    have sub : (S.filter fun x => ¬ t ≤ h (kk x) x) ⊆
        ((Finset.range (3 ^ k)).filter fun a => ¬ 3 ∣ a ∧ h k a < t) ∪
        ((Finset.range (3 ^ (k + 1))).filter fun a => ¬ 3 ∣ a ∧ h (k + 1) a < t) := by
      intro x hx
      obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
      obtain ⟨a0, a3, _⟩ := Sm x a
      obtain ⟨a1, a2⟩ := Finset.mem_Ico.mp a0
      have k1 : k ≤ kk x := by have := Nat.log_mono_right (b := 3) a1; unfold kk; omega
      have k2 : x < 3 ^ (k + 1) := by rw [pow_succ] at a2 ⊢; omega
      have k3 : kk x ≤ k + 1 := by
        have := Nat.log_lt_of_lt_pow (by have := Nat.two_pow_pos m; omega) k2; unfold kk; omega
      have hb0 : x < 3 ^ kk x := Nat.lt_pow_succ_log_self (by norm_num) _
      rcases (show kk x = k ∨ kk x = k + 1 by omega) with e | e <;> rw [e] at b hb0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb0, a3, not_le.mp b⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb0, a3, not_le.mp b⟩)
    have c1 := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have l1 := low k kk0
    have l2 := low (k + 1) (by omega)
    have c2 : ((S.filter fun x => ¬ t ≤ h (kk x) x).card : ℝ) ≤ ε / 48 * 3 ^ k + ε / 48 * 3 ^ (k + 1) :=
      le_trans (by exact_mod_cast c1) (add_le_add l1 l2)
    refine c2.trans ?_
    rw [pow_succ (3 : ℝ) k]
    have := mul_le_mul_of_nonneg_left K2 (show 0 ≤ ε / 48 * 4 by positivity)
    linarith
  have tot : (((sh m).filter fun x => ¬ 3 ∣ x ∧ Nev Y x).card : ℝ) ≤ L.card + S.card := by
    have : ((sh m).filter fun x => ¬ 3 ∣ x ∧ Nev Y x).card ≤ L.card + S.card := by
      refine (Finset.card_le_card (t := L ∪ S) fun x hx => ?_).trans (Finset.card_union_le _ _)
      by_cases c : x ∈ L
      · exact Finset.mem_union_left _ c
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, c⟩)
    exact_mod_cast this
  have sp : (S.card : ℝ) = (S.filter fun x => t ≤ h (kk x) x).card +
      (S.filter fun x => ¬ t ≤ h (kk x) x).card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm
  have lt := late m hm1
  have : 0 < ε * 2 ^ m := by positivity
  linarith

open Classical in
/-- All starts prime to `3`, uniformly in the sample size. -/
theorem unit_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ Nev Y x).card : ℝ) ≤ ε * n := by
  obtain ⟨Y0, h⟩ := shell_rare (ε / 2) (by positivity)
  refine ⟨Y0, fun Y hY n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have sub : ((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ Nev Y x) ⊆
      (Finset.range (Nat.log 2 n + 1)).biUnion fun m => (sh m).filter fun x => ¬ 3 ∣ x ∧ Nev Y x := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 x, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right a2)), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩, b⟩⟩
  have c := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have c' : (((Finset.Icc 1 n).filter fun x => ¬ 3 ∣ x ∧ Nev Y x).card : ℝ) ≤
      ∑ m ∈ Finset.range (Nat.log 2 n + 1), ε / 2 * 2 ^ m :=
    le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun m _ => h Y hY m)
  refine c'.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ]
  nlinarith

lemma T_pow (v u : ℕ) : T^[v] (2 ^ v * u) = u := by
  induction v with
  | zero => simp
  | succ v ih => rw [Function.iterate_succ_apply, show 2 ^ (v + 1) * u = 2 * (2 ^ v * u) by ring, T_even, ih]

open Classical in
/-- All positive starts, for the shortcut map. -/
theorem all_rare (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun x => Nev Y x).card : ℝ) ≤ ε * n := by
  obtain ⟨Y0, h⟩ := unit_rare (ε / 4) (by positivity)
  refine ⟨Y0, fun Y hY n => ?_⟩
  set U : ℕ → Finset ℕ := fun v => (Finset.Icc 1 (2 * n / 2 ^ v)).filter fun x => ¬ 3 ∣ x ∧ Nev Y x
  have sub : ((Finset.Icc 1 n).filter fun x => Nev Y x) ⊆
      (Finset.range (n + 1)).biUnion fun v => (U v).image fun w => 2 ^ v * ((2 * w - 1) / 3) := by
    intro x hx
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp a
    obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
    have t := T_odd hu
    have p := Nat.two_pow_pos v
    have u1 : 1 ≤ u := hu.pos
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨T u,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega, ?_⟩, ?_⟩⟩
    · have : v < 2 ^ v := Nat.lt_two_pow_self
      nlinarith
    · rw [Nat.le_div_iff_mul_le p]; nlinarith
    · have := b.iter (v + 1)
      rwa [Function.iterate_succ_apply', T_pow] at this
    · rw [show (2 * T u - 1) / 3 = u by omega]
  have c := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun v _ => Finset.card_image_le))
  have c' : (((Finset.Icc 1 n).filter fun x => Nev Y x).card : ℝ) ≤
      ∑ v ∈ Finset.range (n + 1), ε / 2 * n * (1 / 2) ^ v := by
    refine le_trans (by exact_mod_cast c) (Finset.sum_le_sum fun v _ => (h Y hY _).trans ?_)
    have : ((2 * n / 2 ^ v : ℕ) : ℝ) ≤ 2 * n / 2 ^ v := by
      refine Nat.cast_div_le.trans (le_of_eq (by push_cast; ring))
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq ?_)
    rw [one_div_pow]; ring
  refine c'.trans ?_
  rw [← Finset.mul_sum]
  have g : ∑ v ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ v ≤ 2 :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
      fun _ _ => by positivity).trans (le_of_eq tsum_geometric_two)
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans (le_of_eq (by ring))

lemma T_collatz (x : ℕ) : ∃ i, collatzStep^[i] x = T x := by
  rcases Nat.even_or_odd x with c | c
  · exact ⟨1, by simp [T, collatzStep, c]⟩
  · refine ⟨2, ?_⟩
    have c' := Nat.not_even_iff_odd.mpr c
    have e : Even (3 * x + 1) := (((by decide : Odd 3).mul c)).add_one
    simp [T, collatzStep, c', e]

lemma T_iter_collatz (x j : ℕ) : ∃ i, collatzStep^[i] x = T^[j] x := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨i', hi'⟩ := T_collatz (T^[j] x)
    exact ⟨i' + i, by rw [Function.iterate_add_apply, hi, hi', Function.iterate_succ_apply']⟩

open Classical in
/-- **Almost all Collatz orbits come below a fixed bound, in natural density, uniformly in `n`.** -/
theorem natural_density_min (ε : ℝ) (hε : 0 < ε) : ∃ Y0 : ℕ, ∀ Y, Y0 ≤ Y → ∀ n : ℕ,
    (((Finset.Icc 1 n).filter fun N => ∀ k, Y < collatzStep^[k] N).card : ℝ) ≤ ε * n := by
  obtain ⟨Y0, h⟩ := all_rare ε hε
  refine ⟨Y0, fun Y hY n => le_trans ?_ (h Y hY n)⟩
  exact_mod_cast Finset.card_le_card fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a, fun j => by
      obtain ⟨i, hi⟩ := T_iter_collatz x j; rw [← hi]; exact b i⟩

open Classical in
/-- **Tao's Theorem 1.3 in natural density.** If `f(N) → ∞`, the proportion of `N ≤ n` whose Collatz
orbit never goes below `f(N)` tends to `0`. -/
theorem tao_natural_density (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter
      fun N => ¬ ∃ k, ((collatzStep^[k] N : ℕ) : ℝ) < f N).card : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := natural_density_min (ε / 2) (half_pos hε)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop (Y : ℝ)))
  obtain ⟨n0, hn0⟩ := exists_nat_gt (2 * A / ε)
  refine ⟨max n0 1, fun n hn => ?_⟩
  have n1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right n0 1).trans hn
  have n2 : 2 * A / ε < n := hn0.trans_le (by exact_mod_cast (le_max_left n0 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ n1]
  have sub : ((Finset.Icc 1 n).filter fun N => ¬ ∃ k, ((collatzStep^[k] N : ℕ) : ℝ) < f N) ⊆
      Finset.range A ∪ (Finset.Icc 1 n).filter fun N => ∀ k, Y < collatzStep^[k] N := by
    intro N hN
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hN
    push Not at b
    rcases lt_or_ge N A with g | g
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr g)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a, fun k => by
        exact_mod_cast (hA N g).trans_le (b k)⟩)
  have c := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at c
  have c' : (((Finset.Icc 1 n).filter fun N => ¬ ∃ k, ((collatzStep^[k] N : ℕ) : ℝ) < f N).card : ℝ) ≤
      A + ε / 2 * n := le_trans (by exact_mod_cast c) (add_le_add le_rfl (hY Y le_rfl n))
  rw [div_lt_iff₀ hε] at n2
  linarith

end CollatzConjecture.TaoDensity
