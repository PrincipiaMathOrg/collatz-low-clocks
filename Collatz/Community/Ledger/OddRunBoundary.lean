import Collatz.Community.Ledger.LowChargePersistence

noncomputable section
open Finset Filter
open scoped Topology

namespace CollatzConjecture.OddRunCut

/-- Replace every factor of two in the shifted height by a factor of three. -/
def crest (x : ℕ) : ℕ :=
  if _h : 0<x ∧ Even x then 3*crest (x/2) else x
termination_by x
decreasing_by omega

theorem crest_double {x : ℕ} (hx : 0<x) : crest (2*x)=3*crest x := by
  rw [crest]; simp [hx]

theorem crest_ge (x : ℕ) : x≤crest x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [crest]
    split
    · rename_i h
      have H := ih (x/2) (by omega)
      have he := Nat.even_iff.mp h.2
      omega
    · rfl

theorem crest_triple (x : ℕ) : crest (3*x)=3*crest x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hz : x=0
    · subst x; norm_num [crest]
    by_cases he : Even x
    · obtain ⟨a,ha⟩ := he
      have hap : 0<a := by omega
      have ht := ih a (by omega)
      rw [show x=2*a by omega,show 3*(2*a)=2*(3*a) by ring,crest_double (by positivity),
        crest_double hap,ht]
    · have ho : Odd x := Nat.not_even_iff_odd.mp he
      have h3 := Nat.not_even_iff_odd.mpr (Odd.mul (by decide : Odd 3) ho)
      rw [crest.eq_def (3*x),crest.eq_def x]
      simp [he,h3]

theorem crest_odd_step {x : ℕ} (ho : Odd x) :
    crest (shortcutStep x+1)=crest (x+1) := by
  obtain ⟨a,ha⟩ := ho
  have hv : x+1=2*(a+1) := by omega
  have hs : shortcutStep x+1=3*(a+1) := by
    rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr (show Odd x from ⟨a,ha⟩))]
    omega
  rw [hs,hv,crest_triple,crest_double (by omega)]

def cut (R n : ℕ) : ℝ := if crest (n+1) ≤ R then 1 else 0

theorem cut_zero {n R : ℕ} (hn : R≤n) : cut R n=0 := by
  have := crest_ge (n+1)
  simp [cut,show ¬crest (n+1)≤R by omega]

private theorem cut_commutator (R n : ℕ) (φ : ℕ → ℝ) :
    cut R n*(φ n-shortcutDualAdjoint φ n) =
      (cut R n*φ n-shortcutDualAdjoint (fun z => cut R z*φ z) n) +
      (cut R (2*n)-cut R n)*φ (2*n) := by
  by_cases hm : n%3=2
  · let u := (2*n-1)/3
    have ho : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
    have hstep : shortcutStep u=n := shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨hm,rfl⟩)
    have he := crest_odd_step ho
    rw [hstep] at he
    have hcut : cut R n=cut R u := by simp only [cut,he]
    simp only [shortcutDualAdjoint,ite_eq_left hm]
    change cut R n*(φ n-(φ (2*n)+shortcutSurvival 1 u*φ u))=_
    change _ = (cut R n*φ n-(cut R (2*n)*φ (2*n)+shortcutSurvival 1 u*(cut R u*φ u)))+_
    rw [hcut];ring
  · simp only [shortcutDualAdjoint,ite_eq_right hm,add_zero];ring

private theorem zero_net (R : ℕ) (φ p : ℕ → ℝ)
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n)) :
    (∑ n ∈ Icc 1 (2*R),p n*((cut R n*φ n)-shortcutDualAdjoint (fun z => cut R z*φ z) n))=0 := by
  rw [shortcutDualAdjoint_boundary hp]
  have hout : shortcutDualOutwardFlux p (fun z => cut R z*φ z) (2*R)=0 := by
    apply sum_eq_zero
    intro n hn
    have hh := (mem_filter.mp hn).2
    have hsmall : shortcutStep n≤2*n := by
      unfold shortcutStep
      split <;> omega
    simp [cut_zero (show R≤n by omega)]
  have hin : shortcutDualInwardFlux p (fun z => cut R z*φ z) (2*R)=0 := by
    rw [shortcutDualInwardFlux_eq_even_shell]
    apply sum_eq_zero
    intro y hy
    have hh := (mem_Ioc.mp hy).1
    simp [cut_zero (show R≤2*y by omega)]
  rw [hout,hin,sub_zero]

theorem finite_even_boundary (R : ℕ) (φ p : ℕ → ℝ)
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n)) :
    (∑ n ∈ Icc 1 (2*R),cut R n*(p n*(φ n-shortcutDualAdjoint φ n))) =
    ∑ n ∈ Icc 1 (2*R),(cut R (2*n)-cut R n)*(p (2*n)*φ (2*n)) := by
  have hb := zero_net R φ p hp
  calc
    _ = ∑ n ∈ Icc 1 (2*R), (p n*((cut R n*φ n)-shortcutDualAdjoint (fun z => cut R z*φ z) n)
      +(cut R (2*n)-cut R n)*(p (2*n)*φ (2*n))) := by
      apply sum_congr rfl
      intro n _
      rw [show cut R n*(p n*(φ n-shortcutDualAdjoint φ n))=p n*(cut R n*(φ n-shortcutDualAdjoint φ n)) by ring,
        cut_commutator,OddNegativeStationaryAdapter.stationary_even_parent hp n]
      ring
    _ = _ := by rw [sum_add_distrib,hb,zero_add]

private theorem observed_limit (f : ℕ → ℝ) (hf : Summable (fun n => ‖f n‖)) (h0 : f 0=0)
    (g : ℕ → ℕ → ℝ) (c : ℝ) (hg : ∀ R n, |g R n|≤1)
    (he : ∀ n, ∀ᶠ R : ℕ in atTop,g R n=c) :
    Tendsto (fun R : ℕ => ∑ n ∈ Icc 1 (2*R),g R n*f n) atTop (𝓝 (∑' n,c*f n)) := by
  classical
  let G := fun R n => if n∈Icc 1 (2*R) then g R n*f n else 0
  have ht : Tendsto (fun R => ∑' n,G R n) atTop (𝓝 (∑' n,c*f n)) := by
    apply tendsto_tsum_of_dominated_convergence hf
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [he n,eventually_ge_atTop n] with R hh hn
      by_cases hz : n=0
      · subst n; simp [G,h0]
      · have hm : n ∈ Icc 1 (2*R) := mem_Icc.mpr ⟨by omega,by omega⟩
        simp only [G,ite_eq_left hm,hh]
    · exact Eventually.of_forall (fun R n => by
        by_cases h : n∈Icc 1 (2*R)
        · simp only [G,ite_eq_left h,norm_mul,Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hg R n)
        · simp only [G,ite_eq_right h,norm_zero]; exact norm_nonneg _)
  apply ht.congr
  intro R
  rw [tsum_eq_sum (s:=Icc 1 (2*R)) (fun n hn => by simp only [G,ite_eq_right hn])]
  exact sum_congr rfl (fun n hn => by simp only [G,ite_eq_left hn])

/-- No hypothesis on odd potential sizes, signs or outward flux is needed.
Absolute summability on the even inputs alone forces nonpositive total reward. -/
theorem total_nonpos_of_even_summable (W φ p : ℕ → ℝ)
    (hp : ∀ n,p n=shortcutSurvival 1 n*p (shortcutStep n))
    (hs : Summable (fun n => ‖p n*W n‖)) (hz : p 0*W 0=0)
    (he : Summable (fun n => ‖p (2*n)*φ (2*n)‖))
    (hd : ∀ n,0<n → p n*W n≤p n*(φ n-shortcutDualAdjoint φ n)) :
    (∑' n,p n*W n)≤0 := by
  let f := fun n => p n*W n
  let E := fun n => if n=0 then 0 else p (2*n)*φ (2*n)
  have hE : Summable (fun n => ‖E n‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ he
    intro n
    by_cases hn : n=0 <;> simp [E,hn] <;> positivity
  have hc (n : ℕ) : ∀ᶠ R : ℕ in atTop,cut R n=1 := by
    filter_upwards [eventually_ge_atTop (crest (n+1))] with R h
    simp [cut,h]
  have hab (R n : ℕ) : |cut R n|≤1 := by
    unfold cut; split <;> norm_num
  have had (R n : ℕ) : |cut R (2*n)-cut R n|≤1 := by
    unfold cut; split <;> split <;> norm_num
  have hl := observed_limit f hs hz cut 1 hab hc
  have hr := observed_limit E hE (by simp [E]) (fun R n => cut R (2*n)-cut R n) 0 had
    (fun n => by filter_upwards [hc (2*n),hc n] with R h1 h2;rw [h1,h2,sub_self])
  simp only [one_mul] at hl
  simp only [zero_mul,tsum_zero] at hr
  apply le_of_tendsto_of_tendsto' hl hr
  intro R
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*R),cut R n*(p n*(φ n-shortcutDualAdjoint φ n)) := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left (hd n (mem_Icc.mp hn).1)
      unfold cut; split <;> norm_num
    _ = _ := by
      rw [finite_even_boundary R φ p hp]
      apply sum_congr rfl
      intro n hn
      have hpos := (mem_Icc.mp hn).1
      simp [E,show n≠0 by omega]

open LowChargePersistence Routes.CanonicalPruningFlux CanonicalPruning
/-- Positivity adapter from the least-active-label argument of LowChargePersistence. -/
private theorem positive_contrast {p : ℕ → ℝ} (hp : Profile p) {a : ℕ} (ha : 0<a) (hpa : 0<p a) :
    0 < stationaryDirichletContrast p (3/2) := by
  classical
  have hex : ∃m : ℕ,0 < m ∧ 0 < p m := ⟨a,ha,hpa⟩
  let b := Nat.find hex
  have hb : 0 < b := (Nat.find_spec hex).1
  have hpb : 0 < p b := (Nat.find_spec hex).2
  have hmin (m : ℕ) (hm : 0 < m) (hpm : 0 < p m) : b ≤ m := Nat.find_min' hex ⟨hm,hpm⟩
  have hmod := (shortcutStationary_minimum_residues hp.2 hb hpb hmin).2.1
  have hodd : Odd b := Nat.odd_iff.mpr (by omega)
  have hsmall (m : ℕ) (hm : 0 < m) (hm7 : m < 7) : p m=0 := by
    obtain ⟨i,hi⟩ := reachesOne_of_pos_le_one_hundred hm (by omega)
    apply shortcutStationaryProfile_eq_zero_of_bounded hp.1 hp.2 hm
    by_contra hbad
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).2 hbad
    have hOne : HasUnboundedOrbit 1 := hi ▸ hasUnboundedOrbit_iterate hu i
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit 1).1 hOne)
      ⟨4,fun j => by rcases iterate_one_mem j with h | h | h <;> omega⟩
  exact stationaryDirichletContrast_threeHalves_pos hp.1 hp.2 hsmall hodd hpb

theorem nonzero_profile_even_nonsummable {p φ : ℕ → ℝ} (hp : Profile p)
    (hd : Dual p φ) {a : ℕ} (ha : 0<a) (hpa : 0<p a) :
    ¬Summable (fun n => ‖p (2*n)*φ (2*n)‖) := by
  intro he
  have h := total_nonpos_of_even_summable (shortcutDualReward (3/2)) φ p hp.2
    (weighted_reward_summable hp) (by norm_num [shortcutDualReward,Real.zero_rpow]) he (by
      intro n hn
      by_cases hz : p n=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hd n hn (lt_of_le_of_ne (hp.1 n).1 (Ne.symm hz)))
          (hp.1 n).1)
  rw [reward_tsum_eq_contrast hp] at h
  exact (not_lt_of_ge h) (positive_contrast hp ha hpa)

theorem crest_le_sq (x : ℕ) : crest x≤x^2 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [crest.eq_def]
    split
    · rename_i hh
      obtain ⟨a,ha⟩ := hh.2
      have hlt : a<x := by omega
      have he : x/2=a := by omega
      have h := ih a hlt
      rw [he,ha]
      nlinarith [Nat.zero_le (a*a)]
    · simpa [pow_two] using Nat.le_mul_self x

/-- A nonzero stationary profile forces a uniform absolute even bill at
every sufficiently large scale, without an outward-flux hypothesis. -/
theorem even_annulus_bill {p : ℕ → ℝ} (hp : Profile p) {a : ℕ} (ha : 0<a) (hpa : 0<p a) :
    ∃ δ : ℝ, 0<δ ∧ ∃ M0 : ℕ, ∀ M≥M0, ∀ φ : ℕ → ℝ, Dual p φ →
      δ < ∑ n ∈ Ioc (M/2) (2*(M+1)^2), |p (2*n)*φ (2*n)| := by
  let W := shortcutDualReward (3/2)
  have hpos := positive_contrast hp ha hpa
  have hc (n : ℕ) : ∀ᶠ R : ℕ in atTop, cut R n=1 := by
    filter_upwards [eventually_ge_atTop (crest (n+1))] with R h
    simp [cut,h]
  have hl := observed_limit (fun n => p n*W n) (weighted_reward_summable hp)
    (by norm_num [W,shortcutDualReward,Real.zero_rpow]) cut 1
    (fun R n => by unfold cut;split <;> norm_num) hc
  simp only [one_mul,W,reward_tsum_eq_contrast hp] at hl
  let δ := stationaryDirichletContrast p (3/2)/2
  have hd : 0<δ := half_pos hpos
  obtain ⟨M0,hM0⟩ := eventually_atTop.mp (hl.eventually (Ioi_mem_nhds (show δ < _ by dsimp [δ];linarith)))
  refine ⟨δ,hd,M0,?_⟩
  intro M hM φ hφ
  let R := (M+1)^2
  have hMR : M≤R := by dsimp [R];nlinarith
  apply (hM0 R (hM.trans hMR)).trans_le
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*R),cut R n*(p n*(φ n-shortcutDualAdjoint φ n)) := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (by unfold cut;split <;> norm_num)
      by_cases hz : p n=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hφ n (mem_Icc.mp hn).1
          (lt_of_le_of_ne (hp.1 n).1 (Ne.symm hz))) (hp.1 n).1
    _ = _ := finite_even_boundary R φ p hp.2
    _ ≤ ∑ n ∈ Icc 1 (2*R), if M/2<n then |p (2*n)*φ (2*n)| else 0 := by
      apply sum_le_sum
      intro n _
      by_cases hh : M/2<n
      · rw [ite_eq_left hh]
        apply (le_abs_self _).trans
        rw [abs_mul]
        apply mul_le_of_le_one_left (abs_nonneg _)
        unfold cut;split <;> split <;> norm_num
      · have he (m : ℕ) (hm : m≤M) : cut R m=1 := by
          apply ite_eq_left
          exact (crest_le_sq _).trans (Nat.pow_le_pow_left (by omega) 2)
        rw [ite_eq_right hh,he (2*n) (by omega),he n (by omega),sub_self,zero_mul]
    _ = _ := by
      rw [←sum_filter]
      congr 1
      ext n; simp; omega

private theorem crest_of_odd_arg (k : ℕ) : crest (2*k+1)=2*k+1 := by
  rw [crest.eq_def]
  have h : ¬Even (2*k+1) := by rw [Nat.even_iff]; omega
  simp [h]

theorem crest_crossing_iff (n : ℕ) : 2*n+1 < crest (n+1) ↔ n%4=3 := by
  let k := n/4
  have h : n=4*k+n%4 := by dsimp [k]; omega
  have ht : n%4<4 := Nat.mod_lt _ (by decide)
  interval_cases e : n%4
  · rw [show n+1=2*(2*k)+1 by omega,crest_of_odd_arg]; omega
  · rw [show n+1=2*(2*k+1) by omega,crest_double (by omega),crest_of_odd_arg]; omega
  · rw [show n+1=2*(2*k+1)+1 by omega,crest_of_odd_arg]; omega
  · rw [show n+1=2*(2*(k+1)) by omega,crest_double (by omega),crest_double (by omega)]
    have hg := crest_ge (k+1)
    omega

theorem positive_pulse_bill {p : ℕ → ℝ} (hp : Profile p) {a : ℕ} (ha : 0<a) (hpa : 0<p a) :
    ∃ δ : ℝ, 0<δ ∧ ∃ M0 : ℕ, ∀ R≥M0, ∀ φ : ℕ → ℝ, Dual p φ → (∀ n, 0 ≤ φ (2*n)) →
      δ < ∑ n ∈ (Icc 1 (2*R)).filter (fun n => n%4=3 ∧ 2*n+1≤R ∧ R<crest (n+1)), p (2*n)*φ (2*n) := by
  let W := shortcutDualReward (3/2)
  have hpos := positive_contrast hp ha hpa
  have hc (n : ℕ) : ∀ᶠ R : ℕ in atTop, cut R n=1 := by
    filter_upwards [eventually_ge_atTop (crest (n+1))] with R h
    simp [cut,h]
  have hl := observed_limit (fun n => p n*W n) (weighted_reward_summable hp)
    (by norm_num [W,shortcutDualReward,Real.zero_rpow]) cut 1
    (fun R n => by unfold cut;split <;> norm_num) hc
  simp only [one_mul,W,reward_tsum_eq_contrast hp] at hl
  let δ := stationaryDirichletContrast p (3/2)/2
  have hd : 0<δ := half_pos hpos
  obtain ⟨M0,hM0⟩ := eventually_atTop.mp (hl.eventually (Ioi_mem_nhds (show δ < _ by dsimp [δ];linarith)))
  refine ⟨δ,hd,M0,?_⟩
  intro R hR φ hφ hposφ
  apply (hM0 R hR).trans_le
  calc
    _ ≤ ∑ n ∈ Icc 1 (2*R),cut R n*(p n*(φ n-shortcutDualAdjoint φ n)) := by
      apply sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (by unfold cut;split <;> norm_num)
      by_cases hz : p n=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hφ n (mem_Icc.mp hn).1
          (lt_of_le_of_ne (hp.1 n).1 (Ne.symm hz))) (hp.1 n).1
    _ = _ := finite_even_boundary R φ p hp.2
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro n _
      have hn : 0 ≤ p (2*n)*φ (2*n) := mul_nonneg (hp.1 _).1 (hposφ n)
      unfold cut
      rw [crest_of_odd_arg]
      by_cases h₁ : 2*n+1≤R <;> by_cases h₂ : crest (n+1)≤R
      · simp [h₁,h₂,not_lt.mpr h₂]
      · have h₃ := (crest_crossing_iff n).mp (by omega)
        simp [h₁,h₂,h₃,lt_of_not_ge h₂]
      · simpa [h₁,h₂] using hn
      · simp [h₁,h₂]

end CollatzConjecture.OddRunCut
