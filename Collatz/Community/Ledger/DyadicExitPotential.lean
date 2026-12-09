import Collatz.Community.Ledger.LowChargePersistence

noncomputable section
open Finset Filter
open scoped Topology
namespace CollatzConjecture.DyadicExitPotential

/-- Discrete antiderivative from the odd origin along each doubling ray. -/
def ray (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  if _h : 0 < n ∧ Even n then ray W (n/2) - W (n/2) else 0
termination_by n
decreasing_by omega

theorem ray_odd (W : ℕ → ℝ) {n : ℕ} (hn : Odd n) : ray W n = 0 := by
  rw [ray]
  simp [Nat.not_even_iff_odd.mpr hn]

theorem ray_double (W : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ray W (2*n) = ray W n - W n := by
  rw [ray]
  simp [hn]

theorem dual_exact (W : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ray W n - shortcutDualAdjoint (ray W) n = W n := by
  rw [shortcutDualAdjoint, ray_double W hn]
  by_cases h : n%3=2
  · have ho : Odd ((2*n-1)/3) := Nat.odd_iff.mpr (by omega)
    simp [h, ray_odd W ho]
  · simp [h]

theorem outward_zero (W p : ℕ → ℝ) (R : ℕ) :
    shortcutDualOutwardFlux p (ray W) R = 0 := by
  unfold shortcutDualOutwardFlux
  apply sum_eq_zero
  intro n hn
  obtain ⟨hR,he⟩ := mem_filter.mp hn
  have htop := (mem_Icc.mp hR).2
  have ho : ¬Even n := by
    intro h
    rw [shortcutStep, ite_eq_left h] at he
    omega
  simp [ray_odd W (Nat.not_even_iff_odd.mp ho)]

theorem inward_exact (W p : ℕ → ℝ)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (R : ℕ) :
    shortcutDualInwardFlux p (ray W) R = -∑ n ∈ Icc 1 R, p n*W n := by
  have h := shortcutDualAdjoint_boundary (φ:=ray W) hp R
  have heq := sum_congr (s₁:=Icc 1 R) rfl (fun n hn =>
    congrArg (p n * ·) (dual_exact W (mem_Icc.mp hn).1))
  rw [heq, outward_zero] at h
  linarith

theorem ray_bound (W : ℕ → ℝ) (hW : ∀ n, 0 < n → |W n| ≤ 1/(n:ℝ))
    (n : ℕ) (hn : 0 < n) : |ray W n| ≤ 2-2/(n:ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    by_cases he : Even n
    · obtain ⟨a,ha⟩ := he
      have han : 0<a := by omega
      have hr := ih a (by omega) han
      have h2 : n=2*a := by omega
      rw [h2,ray_double W han]
      have hpos : (0:ℝ)<a := by exact_mod_cast han
      have hfrac : 2/((2*a:ℕ):ℝ) = 1/(a:ℝ) := by push_cast; ring
      rw [hfrac]
      have tri : |ray W a - W a| ≤ |ray W a| + |W a| := by simpa using abs_sub_le (ray W a) 0 (W a)
      rw [show (2:ℝ)/a = 2*(1/(a:ℝ)) by ring] at hr
      linarith only [tri,hr,hW a han]
    · rw [ray_odd W (Nat.not_even_iff_odd.mp he),abs_zero]
      have hdiv : 2/(n:ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith

theorem bounded_reward_ray (n : ℕ) (hn : 0 < n) :
    |ray (shortcutDualReward (3/2)) n| ≤ 2-2/(n:ℝ) := by
  apply ray_bound _ _ n hn
  intro m hm
  apply (OddNegativeStationaryAdapter.dualReward_abs_le m).trans
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)

theorem inward_limit {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hs : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) :
    Tendsto (shortcutDualInwardFlux p (ray (shortcutDualReward (3/2)))) atTop
      (𝓝 (-stationaryDirichletContrast p (3/2))) := by
  exact ((tendsto_shortcutDualReward_sum hp (by norm_num : (1:ℝ)<3/2)).neg).congr (fun R => (inward_exact _ p hs R).symm)

/-- Changing the reward by an absolutely summable tail controls the absolute
change of the incoming potential on the entire shell. -/
theorem ray_abs_sub_le (W V : ℕ → ℝ) (n : ℕ) :
    |ray W n-ray V n| ≤ -ray (fun k => |W k-V k|) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      simp [ray]
    by_cases he : Even n
    · obtain ⟨a,ha⟩ := he
      have hpos : 0<a := by omega
      have hlt := ih a (by omega)
      rw [show n=2*a by omega, ray_double _ hpos, ray_double _ hpos, ray_double _ hpos]
      rw [show ray W a-W a-(ray V a-V a)=(ray W a-ray V a)-(W a-V a) by ring]
      have tri := abs_sub_le (ray W a-ray V a) 0 (W a-V a)
      simp only [sub_zero, zero_sub, abs_neg] at tri
      linarith only [hlt,tri]
    · simp [ray_odd _ (Nat.not_even_iff_odd.mp he)]

theorem incoming_variation (W V p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hs : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (R : ℕ) :
    (∑ y ∈ Ioc (R/2) R, p (2*y)*|ray W (2*y)-ray V (2*y)|) ≤
      ∑ n ∈ Icc 1 R, p n*|W n-V n| := by
  let U := fun n => |W n-V n|
  have hb := inward_exact U p hs R
  rw [shortcutDualInwardFlux_eq_even_shell] at hb
  calc
    _ ≤ ∑ y ∈ Ioc (R/2) R, -(p (2*y)*ray U (2*y)) := by
      apply sum_le_sum
      intro y _
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (ray_abs_sub_le W V (2*y)) (hp _)
    _ = _ := by rw [sum_neg_distrib, hb, neg_neg]

theorem truncated_ray_zero (W : ℕ → ℝ) (Q n : ℕ)
    (hn : ∀ a, 0<a → a≤Q → ∀ j : ℕ, n ≠ 2^j*a) :
    ray (fun k => if k≤Q then W k else 0) n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n=0
    · subst n; rw [ray]; simp
    by_cases he : Even n
    · obtain ⟨a,ha⟩ := he
      have hap : 0<a := by omega
      have h2 : n=2*a := by omega
      have ht : ∀ b, 0<b → b≤Q → ∀ j : ℕ, a ≠ 2^j*b := by
        intro b hb hQ j h
        apply hn b hb hQ (j+1)
        rw [h2,h,pow_succ]
        ring
      have hlarge : ¬ a≤Q := fun h => ht a hap h 0 (by simp)
      have hi := ih a (by omega) ht
      rw [h2,ray_double _ hap,hi,ite_eq_right hlarge,sub_zero]
    · exact ray_odd _ (Nat.not_even_iff_odd.mp he)

theorem incoming_truncation_bound (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1)
    (hs : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (Q R : ℕ) (hQ : 1 ≤ Q) :
    let W := shortcutDualReward (3/2)
    (∑ y ∈ Ioc (R/2) R, p (2*y)*|ray W (2*y)-ray (fun n => if n≤Q then W n else 0) (2*y)|)
      ≤ 3*(Q:ℝ)^(-1/2:ℝ) := by
  let W := shortcutDualReward (3/2)
  apply (incoming_variation W _ p (fun n => (hp n).1) hs R).trans
  classical
  calc
    _ = ∑ n ∈ (Icc 1 R).filter (fun n => Q<n), p n*|W n| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : n≤Q
      · simp [h, Nat.not_lt.mpr h, W]
      · simp [h, Nat.lt_of_not_ge h]
    _ ≤ ∑ n ∈ (Icc 1 R).filter (fun n => Q<n), (n:ℝ)^(-3/2:ℝ) := by
      apply sum_le_sum
      intro n _
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp n).2).trans
        (OddNegativeStationaryAdapter.dualReward_abs_le n)
    _ ≤ _ := ShallowWordTail.finite_tail_real_le _ (by exact_mod_cast hQ)
      (fun n hn => by exact_mod_cast (mem_filter.mp hn).2.le)

end CollatzConjecture.DyadicExitPotential
