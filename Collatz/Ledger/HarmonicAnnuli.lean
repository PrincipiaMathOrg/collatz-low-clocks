import Collatz.Ledger.HarmonicShortcut
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Harmonic annular sums from ordinary Cesàro means
-/

namespace CollatzConjecture

noncomputable section

open Filter Finset
open scoped Topology

private def harmonicAnnulus (F : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ n ∈ Ioc a b, F n / (n : ℝ)

private theorem harmonicSum_sub_eq_annulus (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    harmonicSum F b - harmonicSum F a = harmonicAnnulus F a b := by
  have hunion : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext i
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 1 a) (Ioc a b) := by
    refine Finset.disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  simp only [harmonicSum, harmonicAnnulus]
  rw [hunion, Finset.sum_union hd]
  ring

private def centered (F : ℕ → ℝ) (μ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else F n - μ

private theorem sum_range_centered (F : ℕ → ℝ) (μ : ℝ) (k : ℕ) :
    (∑ i ∈ range (k + 1), centered F μ i) = (∑ i ∈ Icc 1 k, F i) - (k : ℝ) * μ := by
  have hr : range (k + 1) = insert 0 (Icc 1 k) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hr, Finset.sum_insert (by simp), show centered F μ 0 = 0 by simp [centered], zero_add]
  calc
    (∑ i ∈ Icc 1 k, centered F μ i) = ∑ i ∈ Icc 1 k, (F i - μ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [centered, (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega)]
    _ = _ := by simp [Finset.sum_sub_distrib, Nat.card_Icc]

private theorem harmonicSum_one (n : ℕ) :
    harmonicSum (fun _ => 1) n = (harmonic n : ℝ) := by
  simp [harmonicSum, harmonic_eq_sum_Icc, one_div]

private theorem centered_annulus_eq (F : ℕ → ℝ) (μ : ℝ) {a b : ℕ} (hab : a ≤ b) :
    harmonicAnnulus (centered F μ) a b = harmonicSum F b - harmonicSum F a -
      μ * (harmonicSum (fun _ => 1) b - harmonicSum (fun _ => 1) a) := by
  rw [harmonicSum_sub_eq_annulus F hab, harmonicSum_sub_eq_annulus (fun _ => 1) hab]
  simp only [harmonicAnnulus]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≠ 0 := by have := (mem_Ioc.mp hi).1; omega
  simp [centered, hi', div_eq_mul_inv, sub_mul]

private theorem weighted_prefix_le {ε s : ℝ} (hε : 0 ≤ ε) {k d : ℕ} (hk : 0 < k)
    (hkd : k ≤ d) (hs : |s| ≤ ε * (k : ℝ)) : |(d : ℝ)⁻¹ * s| ≤ ε := by
  have hd : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (hk.trans_le hkd)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  calc
    (d : ℝ)⁻¹ * |s| ≤ (d : ℝ)⁻¹ * (ε * (d : ℝ)) := by
      gcongr
      exact hs.trans (by gcongr)
    _ = ε := by field_simp

private def harmonicPrefix (G : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), G i

private def reciprocalDiff (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹ - (i : ℝ)⁻¹

private theorem harmonicAnnulus_parts (G : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    harmonicAnnulus G a b = (b : ℝ)⁻¹ * harmonicPrefix G b -
      ((a : ℝ) + 1)⁻¹ * harmonicPrefix G a -
        ∑ i ∈ Ioc a (b - 1), reciprocalDiff i * harmonicPrefix G i := by
  simpa only [harmonicAnnulus, harmonicPrefix, reciprocalDiff, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, div_eq_inv_mul] using (Finset.sum_Ioc_by_parts (fun i => (i : ℝ)⁻¹) G hab)

private theorem reciprocalDiff_abs_mul (i : ℕ) (hi : 0 < i) :
    |reciprocalDiff i| * (i : ℝ) = ((i : ℝ) + 1)⁻¹ := by
  have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hwinv : ((i : ℝ) + 1)⁻¹ ≤ (i : ℝ)⁻¹ := inv_anti₀ hiR (by linarith)
  unfold reciprocalDiff
  rw [abs_of_nonpos (sub_nonpos.mpr hwinv)]
  field_simp
  ring

/-- An eventual Cesàro lower bound gives the same harmonic lower bound up to a constant. -/
theorem eventual_harmonicSum_lower_of_cesaro_lower {F : ℕ → ℝ} {c : ℝ}
    (hmean : ∀ᶠ n in atTop, c ≤ (∑ i ∈ Icc 1 n, F i) / (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      c * harmonicSum (fun _ => 1) n ≤ harmonicSum F n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmean
  let a := max N 1
  have hprefix (k : ℕ) (hk : a ≤ k) : 0 ≤ harmonicPrefix (centered F c) k := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [harmonicPrefix, sum_range_centered, sub_nonneg, mul_comm (k : ℝ) c]
    exact (le_div_iff₀ hkpos).1 (hN k ((le_max_left _ _).trans hk))
  refine ⟨((a : ℝ) + 1)⁻¹ * harmonicPrefix (centered F c) a +
    c * harmonicSum (fun _ => 1) a - harmonicSum F a, ?_⟩
  filter_upwards [eventually_ge_atTop (a + 1)] with b hab'
  have hab : a < b := hab'
  have htop := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg b)) (hprefix b hab.le)
  have hsum : (∑ i ∈ Ioc a (b - 1), reciprocalDiff i * harmonicPrefix (centered F c) i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hai := (mem_Ioc.mp hi).1
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hinv : ((i : ℝ) + 1)⁻¹ ≤ (i : ℝ)⁻¹ := inv_anti₀ hipos (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hinv) (hprefix i hai.le)
  have hparts := harmonicAnnulus_parts (centered F c) hab
  rw [centered_annulus_eq F c hab.le] at hparts
  linarith only [hparts, htop, hsum]

theorem tendsto_harmonicSum_one_atTop : Tendsto (harmonicSum fun _ => 1) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) hlog
  rw [harmonicSum_one]
  by_cases h : n = 0
  · subst n
    simp
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hn' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  exact (Real.log_le_log hn hn').trans (log_add_one_le_harmonic n)

private theorem harmonicAbelRemainder_le (G : ℕ → ℝ) {a b : ℕ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ k, a ≤ k → |harmonicPrefix G k| ≤ ε * (k : ℝ)) :
    |∑ i ∈ Ioc a (b - 1), reciprocalDiff i * harmonicPrefix G i| ≤
      ε * ((b : ℝ) / (a : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  calc
    |∑ i ∈ Ioc a (b - 1), reciprocalDiff i * harmonicPrefix G i| ≤
        ∑ i ∈ Ioc a (b - 1), |reciprocalDiff i * harmonicPrefix G i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ioc a (b - 1), ε / (a : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hai := (mem_Ioc.mp hi).1
      have haiR : (a : ℝ) < (i : ℝ) := by exact_mod_cast hai
      rw [abs_mul]
      calc
        |reciprocalDiff i| * |harmonicPrefix G i| ≤ |reciprocalDiff i| * (ε * (i : ℝ)) :=
          mul_le_mul_of_nonneg_left (hp i hai.le) (abs_nonneg _)
        _ = ε / ((i : ℝ) + 1) := by
          rw [mul_left_comm, reciprocalDiff_abs_mul i (ha.trans hai), div_eq_mul_inv]
        _ ≤ ε / (a : ℝ) := div_le_div_of_nonneg_left hε haR (by linarith)
    _ ≤ (b : ℝ) * (ε / (a : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hε haR.le)
      exact_mod_cast (show b - 1 - a ≤ b by omega)
    _ = ε * ((b : ℝ) / (a : ℝ)) := by ring

/-- A finite Abel summation estimate from a uniform relative prefix error. -/
private theorem harmonicAnnulus_le_of_prefix (G : ℕ → ℝ) {a b : ℕ} (ha : 0 < a)
    (hab : a ≤ b) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ k, a ≤ k → |harmonicPrefix G k| ≤ ε * (k : ℝ)) :
    |harmonicAnnulus G a b| ≤ ε * (2 + (b : ℝ) / (a : ℝ)) := by
  by_cases hEq : a = b
  · subst b
    simp [harmonicAnnulus]
    positivity
  have htop : |(b : ℝ)⁻¹ * harmonicPrefix G b| ≤ ε :=
    weighted_prefix_le hε (ha.trans_le hab) (le_refl b) (hp b hab)
  have hbot : |((a : ℝ) + 1)⁻¹ * harmonicPrefix G a| ≤ ε := by
    simpa only [Nat.cast_succ] using
      (weighted_prefix_le hε ha (Nat.le_succ a) (hp a (le_refl a)))
  have hsum := harmonicAbelRemainder_le G (b := b) ha hε hp
  rw [harmonicAnnulus_parts G (lt_of_le_of_ne hab hEq)]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  apply (add_le_add (add_le_add htop hbot) hsum).trans
  exact le_of_eq (by ring)

/-- Ordinary Cesàro convergence determines harmonic averages between endpoints of fixed ratio. -/
theorem tendsto_harmonicSum_sub_of_cesaro {F : ℕ → ℝ} {μ r : ℝ} {a b : ℕ → ℕ}
    (hmean : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℝ)) atTop (𝓝 μ))
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ N in atTop, a N ≤ b N)
    (hratio : Tendsto (fun N => (b N : ℝ) / (a N : ℝ)) atTop (𝓝 r)) (hr : 0 < r) :
    Tendsto (fun N => harmonicSum F (b N) - harmonicSum F (a N)) atTop (𝓝 (μ * Real.log r)) := by
  have hcent : Tendsto (fun N => harmonicAnnulus (centered F μ) (a N) (b N)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := ε / (r + 4)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hmean δ hδ)
    filter_upwards [ha.eventually (eventually_ge_atTop (max 1 L)), hab,
      hratio.eventually (eventually_lt_nhds (show r < r + 1 by linarith))] with N haN hN hratN
    have haPos : 0 < a N := by omega
    have hprefix (k : ℕ) (hk : a N ≤ k) :
        |∑ i ∈ range (k + 1), centered F μ i| ≤ δ * (k : ℝ) := by
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (haPos.trans_le hk)
      have hkL := hL k (show L ≤ k by omega)
      rw [Real.dist_eq] at hkL
      rw [sum_range_centered]
      have heq : (∑ i ∈ Icc 1 k, F i) - (k : ℝ) * μ =
          ((∑ i ∈ Icc 1 k, F i) / (k : ℝ) - μ) * (k : ℝ) := by
        field_simp
      rw [heq, abs_mul, abs_of_nonneg hkR.le]
      exact mul_le_mul_of_nonneg_right hkL.le hkR.le
    rw [Real.dist_eq, sub_zero]
    calc
      |harmonicAnnulus (centered F μ) (a N) (b N)| ≤
          δ * (2 + (b N : ℝ) / (a N : ℝ)) :=
        harmonicAnnulus_le_of_prefix _ haPos hN hδ.le hprefix
      _ < δ * (r + 4) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := by dsimp [δ]; field_simp
  have hb : Tendsto b atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hab, ha.eventually (eventually_ge_atTop n)] with N hN haN
    exact haN.trans hN
  have hconst : Tendsto (fun N => harmonicSum (fun _ => 1) (b N) -
      harmonicSum (fun _ => 1) (a N)) atTop (𝓝 (Real.log r)) := by
    have hlogs := (Real.continuousAt_log hr.ne').tendsto.comp hratio
    have hH := (Real.tendsto_harmonic_sub_log.comp hb).sub (Real.tendsto_harmonic_sub_log.comp ha)
    have hadd := hH.add hlogs
    rw [sub_self, zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [ha.eventually (eventually_ge_atTop 1), hb.eventually (eventually_ge_atTop 1)]
      with N haN hbN
    have haR : (a N : ℝ) ≠ 0 := by exact_mod_cast (show a N ≠ 0 by omega)
    have hbR : (b N : ℝ) ≠ 0 := by exact_mod_cast (show b N ≠ 0 by omega)
    simp only [Function.comp_apply, harmonicSum_one, Real.log_div hbR haR]
    ring
  have hcombine := hcent.add (hconst.const_mul μ)
  rw [zero_add] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [hab] with N hN
  rw [centered_annulus_eq F μ hN]
  ring

private theorem tendsto_half_ratio :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hmod : Tendsto (fun n : ℕ => ((n % 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by decide)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hmod).div_const (2 : ℝ)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : (n % 2 : ℕ) + 2 * (n / 2) = n := Nat.mod_add_div n 2
  have hcastR : ((n % 2 : ℕ) : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hcast
  field_simp
  linarith

private theorem tendsto_shortcut_upper_ratio :
    Tendsto (fun n : ℕ => (((3 * n + 1) / 2 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (3 / 2 : ℝ)) := by
  have hmod : Tendsto (fun n : ℕ => ((n % 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_mod_div_atTop_nhds_zero_nat (by decide)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_half_ratio).add hmod
  rw [add_zero, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdecomp : (3 * n + 1) / 2 = n + n / 2 + n % 2 := by omega
  rw [hdecomp]
  push_cast
  field_simp

/-- The lower annulus in the harmonic shortcut identity has limiting ratio two. -/
theorem tendsto_harmonicSum_sub_half_of_cesaro {F : ℕ → ℝ} {μ : ℝ}
    (hmean : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun N => harmonicSum F N - harmonicSum F (N / 2)) atTop (𝓝 (μ * Real.log 2)) := by
  have ha : Tendsto (fun N : ℕ => N / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2 * n)] with N hN
    omega
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
    simpa [inv_div] using tendsto_half_ratio.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  exact tendsto_harmonicSum_sub_of_cesaro hmean ha
    (.of_forall (fun N => by omega)) hratio (by norm_num)

/-- The upper annulus in the harmonic shortcut identity has limiting ratio three halves. -/
theorem tendsto_harmonicSum_shortcut_annulus_of_cesaro {F : ℕ → ℝ} {μ : ℝ}
    (hmean : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, F n) / (N : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun N => harmonicSum F ((3 * N + 1) / 2) - harmonicSum F N)
      atTop (𝓝 (μ * Real.log (3 / 2))) :=
  tendsto_harmonicSum_sub_of_cesaro hmean tendsto_id
    (.of_forall (fun N => by omega)) tendsto_shortcut_upper_ratio (by norm_num)

/-- Apply the upper-annulus limit to starts in the image residue of the odd branch. -/
theorem tendsto_harmonicResidueTwoSum_shortcut_annulus_of_cesaro {F : ℕ → ℝ} {μ : ℝ}
    (hmean : Tendsto (fun N : ℕ =>
      (∑ n ∈ (Icc 1 N).filter (fun n => n % 3 = 2), F n) / (N : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun N => harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N)
      atTop (𝓝 (μ * Real.log (3 / 2))) := by
  let V : ℕ → ℝ := fun n => if n % 3 = 2 then F n else 0
  have hVmean : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, V n) / (N : ℝ)) atTop (𝓝 μ) := by
    simpa only [Finset.sum_filter, V] using hmean
  have hVharmonic (N : ℕ) : harmonicSum V N = harmonicResidueTwoSum F N := by
    rw [harmonicSum, harmonicResidueTwoSum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n % 3 = 2 <;> simp [V, hn]
  simpa only [hVharmonic] using tendsto_harmonicSum_shortcut_annulus_of_cesaro hVmean

end

end CollatzConjecture
