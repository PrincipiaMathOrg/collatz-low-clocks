import Collatz.Community.Ledger.CanonicalPruningProof
import Collatz.Community.Ledger.OddNegativePotentialControl
import Collatz.Ledger.ShortcutAncestorWeight
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Filter Finset Function
open scoped Topology
namespace CollatzConjecture.CanonicalBellman.System
variable (S : System)

def frontier (S : System) : ℕ → ℕ → Finset ℕ
  | 0,y => {y}
  | m+1,y => (S.parents y).biUnion (frontier S m)

theorem mem_frontier (m y n : ℕ) : n ∈ S.frontier m y ↔ S.step^[m] n=y := by
  induction m generalizing y with
  | zero => simp only [frontier,mem_singleton,iterate_zero_apply]
  | succ m ih =>
    simp only [frontier,mem_biUnion,ih]
    constructor
    · rintro ⟨a,ha,he⟩
      rw [iterate_succ_apply',he]
      exact (S.mem_parents y a).mp ha
    · intro he
      exact ⟨S.step^[m] n,(S.mem_parents y _).mpr (by simpa only [iterate_succ_apply'] using he),rfl⟩

theorem frontier_disjoint (m y : ℕ) :
    (↑(S.parents y) : Set ℕ).PairwiseDisjoint (S.frontier m) := by
  intro a ha b hb hab
  apply disjoint_left.mpr
  intro n hna hnb
  exact hab (((S.mem_frontier m a n).mp hna).symm.trans ((S.mem_frontier m b n).mp hnb))

theorem sum_frontier_succ (m y : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ S.frontier (m+1) y,f n = ∑ a ∈ S.parents y,∑ n ∈ S.frontier m a,f n := by
  rw [frontier,sum_biUnion (S.frontier_disjoint m y)]

def ancestorSum (S : System) (W : ℕ → ℝ) (y : ℕ) : ℝ := by
  classical
  exact ∑' n : ℕ, if ∃ t : ℕ,S.step^[t] n=y then W n else 0

theorem finite_unrolling {W Ψ : ℕ → ℝ}
    (hsub : ∀ y,S.Acyclic y → W y+∑ a ∈ S.parents y,Ψ a≤Ψ y)
    {y : ℕ} (hy : S.Acyclic y) (m : ℕ) :
    (∑ n ∈ S.nodes m y,W n)+(∑ n ∈ S.frontier m y,Ψ n)≤Ψ y := by
  induction m generalizing y with
  | zero => simp only [nodes,frontier,sum_empty,sum_singleton,zero_add,le_refl]
  | succ m ih =>
    rw [S.sum_nodes_succ hy,S.sum_frontier_succ]
    calc
      _ = W y+∑ a ∈ S.parents y,((∑ n ∈ S.nodes m a,W n)+(∑ n ∈ S.frontier m a,Ψ n)) := by
        rw [sum_add_distrib]; ring
      _ ≤ W y+∑ a ∈ S.parents y,Ψ a :=
        add_le_add_right (sum_le_sum (fun a ha => ih (S.parent_acyclic hy ha))) _
      _ ≤ Ψ y := hsub y hy

theorem nodes_sum_tendsto {W : ℕ → ℝ} (hW : Summable (fun n => ‖W n‖)) (y : ℕ) :
    Tendsto (fun m : ℕ => ∑ n ∈ S.nodes m y,W n) atTop (𝓝 (S.ancestorSum W y)) := by
  classical
  have heq (m : ℕ) : (∑ n ∈ S.nodes m y,W n) =
      ∑' n : ℕ,if n ∈ S.nodes m y then W n else 0 := by
    rw [tsum_eq_sum (s := S.nodes m y) (fun n hn => ite_eq_right hn)]
    apply sum_congr rfl
    intro n hn
    rw [ite_eq_left hn]
  simp_rw [heq]
  unfold ancestorSum
  apply tendsto_tsum_of_dominated_convergence hW
  · intro n
    by_cases hr : ∃ t : ℕ,S.step^[t] n=y
    · rw [ite_eq_left hr]
      obtain ⟨t,ht⟩ := hr
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (t+1)] with m hm
      rw [ite_eq_left ((S.mem_nodes m y n).mpr ⟨t,by omega,ht⟩)]
    · rw [ite_eq_right hr]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall (fun m => (ite_eq_right (fun hn => by
        obtain ⟨t,_,ht⟩ := (S.mem_nodes m y n).mp hn
        exact hr ⟨t,ht⟩)).symm)
  · exact Eventually.of_forall (fun m n => by split_ifs <;> simp)

theorem frontier_sum_tendsto_zero {g : ℕ → ℝ}
    (hg : Summable (fun n => ‖g n‖)) {y : ℕ} (hy : S.Acyclic y) :
    Tendsto (fun m : ℕ => ∑ n ∈ S.frontier m y,g n) atTop (𝓝 0) := by
  classical
  have heq (m : ℕ) : (∑ n ∈ S.frontier m y,g n) =
      ∑' n : ℕ,if S.step^[m] n=y then g n else 0 := by
    rw [tsum_eq_sum (s := S.frontier m y) (fun n hn =>
      ite_eq_right (fun he => hn ((S.mem_frontier m y n).mpr he)))]
    apply sum_congr rfl
    intro n hn
    rw [ite_eq_left ((S.mem_frontier m y n).mp hn)]
  simp_rw [heq]
  have hh : Tendsto (fun m : ℕ => ∑' n : ℕ,if S.step^[m] n=y then g n else 0)
      atTop (𝓝 (∑' _n : ℕ,(0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hg
    · intro n
      by_cases hr : ∃ t : ℕ,S.step^[t] n=y
      · obtain ⟨t,ht⟩ := hr
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (t+1)] with m hm
        rw [ite_eq_right (fun he => by have := S.hit_unique hy he ht; omega)]
      · apply tendsto_const_nhds.congr'
        exact Eventually.of_forall (fun m => (ite_eq_right (fun he => hr ⟨m,he⟩)).symm)
    · exact Eventually.of_forall (fun m n => by split_ifs <;> simp)
  simpa only [tsum_zero] using hh

/-- Summability is required only for the negative part of the signed potential.
There is no boundedness or summability assumption on its positive part. -/
theorem ancestorSum_le_of_summable_negative {W Ψ : ℕ → ℝ}
    (hW : Summable (fun n => ‖W n‖)) (hneg : Summable (fun n => max (-Ψ n) 0))
    (hsub : ∀ y,S.Acyclic y → W y+∑ a ∈ S.parents y,Ψ a≤Ψ y)
    {y : ℕ} (hy : S.Acyclic y) : S.ancestorSum W y≤Ψ y := by
  have hn : Summable (fun n => ‖max (-Ψ n) 0‖) := hneg.norm
  have ht := (S.nodes_sum_tendsto hW y).sub (S.frontier_sum_tendsto_zero hn hy)
  simp only [sub_zero] at ht
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro m
  have hfront : -(∑ n ∈ S.frontier m y,max (-Ψ n) 0)≤∑ n ∈ S.frontier m y,Ψ n := by
    rw [←sum_neg_distrib]
    exact sum_le_sum (fun n _ => by have := le_max_left (-Ψ n) 0; linarith)
  have hu := S.finite_unrolling hsub hy m
  linarith

end CollatzConjecture.CanonicalBellman.System

noncomputable section
open Filter Finset Function
open scoped Topology
namespace CollatzConjecture.LowChargePersistence
open Routes.CanonicalPruningFlux CanonicalPruning OddNegativeBase

def Dual (p φ : ℕ → ℝ) : Prop := ∀ n,0 < n → 0 < p n →
  shortcutDualReward (3/2) n ≤ φ n-shortcutDualAdjoint φ n

def componentProfile (p : ℕ → ℝ) (a n : ℕ) : ℝ := by
  classical
  exact if shortcutSharesFuture n a then p n else 0

theorem sharesFuture_step (n a : ℕ) :
    shortcutSharesFuture (shortcutStep n) a ↔ shortcutSharesFuture n a := by
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,by simpa only [iterate_succ_apply] using h⟩
  · rintro ⟨i,j,h⟩
    cases i with
    | zero => 
      have hn : n=shortcutStep^[j] a := h
      exact ⟨0,j+1,by change shortcutStep n=shortcutStep^[j+1] a; rw [iterate_succ_apply',←hn]⟩
    | succ i => exact ⟨i,j,by simpa only [iterate_succ_apply] using h⟩

theorem component_profile {p : ℕ → ℝ} (hp : Profile p) (a : ℕ) :
    Profile (componentProfile p a) := by
  classical
  constructor
  · intro n
    unfold componentProfile
    split_ifs
    · exact hp.1 n
    · exact ⟨le_rfl,by norm_num⟩
  · intro n
    have he := sharesFuture_step n a
    by_cases hn : shortcutSharesFuture n a
    · simpa only [componentProfile,ite_eq_left hn,ite_eq_left (he.mpr hn)] using hp.2 n
    · simp only [componentProfile,ite_eq_right hn,ite_eq_right (fun ht => hn (he.mp ht)),mul_zero]

theorem component_at_orbit (p : ℕ → ℝ) (a j : ℕ) :
    componentProfile p a (shortcutStep^[j] a)=p (shortcutStep^[j] a) := by
  classical
  exact ite_eq_left ⟨0,j,rfl⟩

theorem component_dual {p φ : ℕ → ℝ} (hdual : Dual p φ) (a : ℕ) :
    Dual (componentProfile p a) φ := by
  classical
  intro n hn hpn
  by_cases h : shortcutSharesFuture n a
  · exact hdual n hn (by simpa only [componentProfile,ite_eq_left h] using hpn)
  · simp only [componentProfile,ite_eq_right h] at hpn
    exact False.elim ((lt_irrefl 0) hpn)

theorem weighted_reward_summable {p : ℕ → ℝ} (hp : Profile p) :
    Summable (fun n => ‖p n*shortcutDualReward (3/2) n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ sourceWeight_summable
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp.1 n).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1 n).2).trans (CanonicalPruning.dualReward_abs_le n)

theorem reward_tsum_eq_contrast {p : ℕ → ℝ} (hp : Profile p) :
    (∑' n : ℕ,p n*shortcutDualReward (3/2) n)=stationaryDirichletContrast p (3/2) := by
  let W := fun n => p n*shortcutDualReward (3/2) n
  have hw : Summable W := (weighted_reward_summable hp).of_norm
  have hz : W 0=0 := by norm_num [W,shortcutDualReward,Real.zero_rpow]
  have heq (R : ℕ) : (∑ n ∈ Icc 1 R,W n)=∑ n ∈ range (R+1),W n := by
    have hs : Icc 1 R=(range (R+1)).erase 0 := by ext n; simp; omega
    rw [hs]
    have hh := sum_erase_add (range (R+1)) W (mem_range.mpr (by omega : 0 < R+1))
    simpa only [hz,add_zero] using hh
  have ht := tendsto_shortcutDualReward_sum hp.1 (by norm_num : (1:ℝ) < 3/2)
  change Tendsto (fun R : ℕ => ∑ n ∈ Icc 1 R,W n) atTop _ at ht
  simp_rw [heq] at ht
  exact tendsto_nhds_unique (hw.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) ht

private theorem profile_contrast_positive {p : ℕ → ℝ} (hp : Profile p)
    {a : ℕ} (ha : 0 < a) (hpa : 0 < p a) : 0 < stationaryDirichletContrast p (3/2) := by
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

theorem component_charge_positive {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    0 < shortcutComponentWeight (fun n => componentProfile p a n*shortcutDualReward (3/2) n) a := by
  classical
  have heq : shortcutComponentWeight
      (fun n => componentProfile p a n*shortcutDualReward (3/2) n) a =
      stationaryDirichletContrast (componentProfile p a) (3/2) := by
    rw [←reward_tsum_eq_contrast (component_profile hp a)]
    unfold shortcutComponentWeight
    apply tsum_congr
    intro n
    by_cases h : shortcutSharesFuture n a
    · rw [ite_eq_left h]
    · simp only [ite_eq_right h,componentProfile,zero_mul]
  rw [heq]
  apply profile_contrast_positive (component_profile hp a) ha
  have he : componentProfile p a a=p a := component_at_orbit p a 0
  rwa [he]

theorem component_negative_summable {p φ : ℕ → ℝ}
    (hneg : Summable (negativePart (fun n => p n*φ n))) (a : ℕ) :
    Summable (negativePart (fun n => componentProfile p a n*φ n)) := by
  classical
  apply Summable.of_nonneg_of_le (fun n => le_max_right _ _) _ hneg
  intro n
  by_cases h : shortcutSharesFuture n a
  · simp only [negativePart,componentProfile,ite_eq_left h,le_refl]
  · simp only [negativePart,componentProfile,ite_eq_right h,zero_mul,neg_zero,max_self]
    exact le_max_right _ _

theorem parent_sum (Ψ : ℕ → ℝ) (y : ℕ) :
    (∑ n ∈ parents y,Ψ n)=Ψ (2*y)+(if y%3=2 then Ψ ((2*y-1)/3) else 0) := by
  by_cases h : y%3=2
  · have hn : 2*y≠(2*y-1)/3 := by omega
    simp [parents_formula,h,hn]
  · simp [parents_formula,h]

theorem weighted_dual_inequality {p φ : ℕ → ℝ} (hp : Profile p) (hd : Dual p φ)
    {y : ℕ} (hy : 0 < y) :
    p y*shortcutDualReward (3/2) y+
      ∑ n ∈ parents y,p n*φ n ≤ p y*φ y := by
  rw [parent_sum]
  by_cases hz : p y=0
  · obtain ⟨he,ho⟩ := OddNegativeStationaryAdapter.stationary_zero_parents hp.2 hz
    by_cases hm : y%3=2
    · simp [hz,he,hm,ho hm]
    · simp [hz,he,hm]
  · have hpos : 0 < p y := lt_of_le_of_ne (hp.1 y).1 (Ne.symm hz)
    have hh := mul_le_mul_of_nonneg_left (hd y hy hpos) (hp.1 y).1
    rw [mul_sub,OddNegativeStationaryAdapter.stationary_weighted_adjoint hp.2 φ y] at hh
    linarith only [hh]

theorem nonperiodic_pos {y : ℕ} (hy : Nonperiodic y) : 0 < y := by
  by_contra hn
  have hz : y=0 := by omega
  subst y
  exact hy 1 (by decide) (by norm_num [shortcutStep])

theorem ancestor_lower_bound {p φ : ℕ → ℝ} (hp : Profile p) (hd : Dual p φ)
    (hneg : Summable (negativePart (fun n => p n*φ n))) {y : ℕ} (hy : Nonperiodic y) :
    shortcutAncestorWeight (fun n => p n*shortcutDualReward (3/2) n) y ≤ p y*φ y := by
  apply CanonicalBellman.System.ancestorSum_le_of_summable_negative
    (S := system) (weighted_reward_summable hp) hneg ?_ hy
  intro z hz
  exact weighted_dual_inequality hp hd (nonperiodic_pos hz)

/-- The positive charge and clock cutoff depend only on the profile and start,
and work simultaneously for every signed dual with summable negative part. -/
theorem uniform_late_persistence {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∃ J : ℕ,∀ φ : ℕ → ℝ,Dual p φ →
      Summable (negativePart (fun n => p n*φ n)) →
      ∀ j : ℕ,J ≤ j → δ < p (shortcutStep^[j] a)*φ (shortcutStep^[j] a) := by
  let q := componentProfile p a
  let W := fun n => q n*shortcutDualReward (3/2) n
  have hq : Profile q := component_profile hp a
  have hw := weighted_reward_summable hq
  have hcharge : 0 < shortcutComponentWeight W a := component_charge_positive hp ha hpa
  let δ := shortcutComponentWeight W a/2
  have hδ : 0 < δ := half_pos hcharge
  have hdc : δ < shortcutComponentWeight W a := by dsimp [δ]; linarith
  have ht := tendsto_shortcutAncestorWeight_along_orbit hw a
  have he : ∀ᶠ j : ℕ in atTop,δ < shortcutAncestorWeight W (shortcutStep^[j] a) :=
    ht.eventually (Ioi_mem_nhds hdc)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  refine ⟨δ,hδ,J,?_⟩
  intro φ hd hn j hj
  have hu := positive_profile_unbounded hp ha hpa
  have hi := injective_shortcutIterates_of_hasUnboundedOrbit hu
  have hy : Nonperiodic (shortcutStep^[j] a) := by
    intro k hk heq
    have hr : shortcutStep^[k+j] a=shortcutStep^[j] a := by rw [iterate_add_apply,heq]
    have := hi hr
    omega
  have hl := ancestor_lower_bound hq (component_dual hd a) (component_negative_summable hn a) hy
  have hqp : q (shortcutStep^[j] a)=p (shortcutStep^[j] a) := component_at_orbit p a j
  rw [hqp] at hl
  exact (hJ j hj).trans_le hl

theorem uniform_true_exit_persistence {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∃ R0 : ℕ,∀ R : ℕ,R0 ≤ R → ∃ y : ℕ,y ≤ R ∧
      (∀ t : ℕ,R < shortcutStep^[t+1] y) ∧
      ∀ φ : ℕ → ℝ,Dual p φ → Summable (negativePart (fun n => p n*φ n)) → δ < p y*φ y := by
  obtain ⟨δ,hδ,J,hJ⟩ := uniform_late_persistence hp ha hpa
  have hu := positive_profile_unbounded hp ha hpa
  have he : ∀ B : ℕ,∃j : ℕ,B < shortcutStep^[j] a := by
    intro B
    by_contra! hb
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit a).mp hu)
      ((hasBoundedOrbit_iff_shortcutBound a).mpr ⟨B,hb⟩)
  refine ⟨δ,hδ,max a (shortcutStep^[J] a),?_⟩
  intro R hR
  obtain ⟨j,hj,hlast⟩ := exists_last_visit_of_unbounded ((le_max_left _ _).trans hR) he
  have hlate : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((le_max_right _ _).trans hR)) (hlast J h)
  refine ⟨shortcutStep^[j] a,hj,?_,fun φ hd hn => hJ φ hd hn j hlate⟩
  intro t
  rw [←iterate_add_apply]
  exact hlast _ (by omega)

theorem even_nonnegative_negative_summable {p φ : ℕ → ℝ} (hp : Profile p)
    (heven : ∀ n : ℕ,0 ≤ φ (2*n)) (hd : Dual p φ) :
    Summable (negativePart (fun n => p n*φ n)) :=
  OddNegativeSummability.negativePart_summable
    (OddNegativeStationaryAdapter.stationary_supersolution hp.1 hp.2 heven hd)

theorem odd_signed_uniform_persistence {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∃ J : ℕ,∀ φ : ℕ → ℝ,(∀ n : ℕ,0 ≤ φ (2*n)) → Dual p φ →
      ∀ j : ℕ,J ≤ j → δ < p (shortcutStep^[j] a)*φ (shortcutStep^[j] a) := by
  obtain ⟨δ,hδ,J,hJ⟩ := uniform_late_persistence hp ha hpa
  exact ⟨δ,hδ,J,fun φ he hd j hj => hJ φ hd (even_nonnegative_negative_summable hp he hd) j hj⟩

theorem vanishing_on_orbit_requires_nonsummable_negative {p φ : ℕ → ℝ} (hp : Profile p)
    (hd : Dual p φ) {a : ℕ} (ha : 0 < a) (hpa : 0 < p a)
    (hv : Tendsto (fun j : ℕ => p (shortcutStep^[j] a)*φ (shortcutStep^[j] a)) atTop (𝓝 0)) :
    ¬Summable (negativePart (fun n => p n*φ n)) := by
  intro hn
  obtain ⟨δ,hδ,J,hJ⟩ := uniform_late_persistence hp ha hpa
  have he := hv.eventually (Iio_mem_nhds hδ)
  obtain ⟨j,hj,hsmall⟩ := (he.and (eventually_ge_atTop J)).exists
  exact (not_lt_of_ge (hJ φ hd hn j hsmall).le) hj

/-- A single-target source truncation bound is sharper than the total-flux
bound: the whole original-source p-series tail is charged only once. -/
theorem potential_source_error {y : ℕ} (hy : Nonperiodic y) {Q : ℕ} (hQ : 1 ≤ Q) :
    |potential none y-potential (some Q) y| ≤ 3*(Q : ℝ)^(-1/2 : ℝ) := by
  have hf (m : ℕ) : |horizon none m y-horizon (some Q) m y| ≤ 3*(Q : ℝ)^(-1/2 : ℝ) := by
    apply (finite_horizon_difference Q m y hy).trans
    exact ShallowWordTail.finite_tail_real_le _ (by exact_mod_cast hQ)
      (fun n hn => by exact_mod_cast (mem_filter.mp hn).2.le)
  exact le_of_tendsto (((horizon_convergence none hy).sub (horizon_convergence (some Q) hy)).abs)
    (Eventually.of_forall hf)

/-- Even after all rewards above R² have been deleted, one actual true last
exit retains a positive charge at EVERY sufficiently large dyadic cutoff. -/
theorem canonical_low_source_true_exit {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∃ b0 : ℕ,∀ b : ℕ,b0 ≤ b → ∃ y : ℕ,y ≤ 2^b ∧
      (∀ t : ℕ,2^b < shortcutStep^[t+1] y) ∧
      δ < p y*potential (some (4^b)) y := by
  obtain ⟨δ,hδ,R0,hR⟩ := uniform_true_exit_persistence hp ha hpa
  have hfull_neg : Summable (negativePart (fun n => p n*potential none n)) := by
    apply even_nonnegative_negative_summable hp (fun n => potential_nonnegative none (2*n))
    exact fun n hn hpn => potential_dual hp hn hpn
  have hgeo : Tendsto (fun b : ℕ => 3*(1/2 : ℝ)^b) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
  have hcut : ∀ᶠ b : ℕ in atTop,R0 ≤ 2^b :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).eventually (eventually_ge_atTop R0)
  have herr := hgeo.eventually (Iio_mem_nhds (half_pos hδ))
  obtain ⟨b0,hb0⟩ := eventually_atTop.mp (hcut.and herr)
  refine ⟨δ/2,half_pos hδ,b0,?_⟩
  intro b hb
  obtain ⟨y,hy,hlast,hpot⟩ := hR (2^b) (hb0 b hb).1
  have hh : δ < p y*potential none y :=
    hpot (potential none) (fun n hn hpn => potential_dual hp hn hpn) hfull_neg
  have hnper : Nonperiodic y := by
    intro k hk heq
    have hx := hlast (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),heq] at hx
    omega
  have hdiff := potential_source_error hnper (show 1 ≤ (4:ℕ)^b from Nat.one_le_pow b 4 (by decide))
  rw [cutoff_rpow] at hdiff
  have hweight : |p y*potential none y-p y*potential (some (4^b)) y| ≤ 3*(1/2 : ℝ)^b := by
    rw [←mul_sub,abs_mul,abs_of_nonneg (hp.1 y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1 y).2).trans hdiff
  refine ⟨y,hy,hlast,?_⟩
  have := le_abs_self (p y*potential none y-p y*potential (some (4^b)) y)
  have he := (hb0 b hb).2
  linarith

theorem canonical_low_source_eventually_positive {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᶠ b : ℕ in atTop,δ < lowSourceFlux p b := by
  obtain ⟨δ,hδ,b0,hb0⟩ := canonical_low_source_true_exit hp ha hpa
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop b0] with b hb
  obtain ⟨y,hy,hlast,hh⟩ := hb0 b hb
  have hypos : 0 < y := by
    by_contra hn
    have hz : y=0 := by omega
    subst y
    have hx := hlast 0
    norm_num [shortcutStep] at hx
  have hmem : y ∈ (Icc 1 (2^b)).filter (fun n => 2^b < shortcutStep n) := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hypos,hy⟩,by simpa using hlast 0⟩
  have hle := single_le_sum (f := fun n => p n*potential (some (4^b)) n)
    (fun n _ => mul_nonneg (hp.1 n).1 (potential_nonnegative _ n)) hmem
  exact hh.trans_le hle

/-- The main conclusion has an actual unbounded-orbit input only: the
stationary profile, nonzero charge, constants and true exits are all derived. -/
theorem escaping_orbit_forces_low_source_charge {a : ℕ} (ha : 0 < a) (hu : HasUnboundedOrbit a) :
    ∃ p : ℕ → ℝ,Profile p ∧ 0 < p a ∧ ∃ δ : ℝ,0 < δ ∧ ∃ b0 : ℕ,
      ∀ b : ℕ,b0 ≤ b → ∃ y : ℕ,y ≤ 2^b ∧ (∀ t : ℕ,2^b < shortcutStep^[t+1] y) ∧
        δ < p y*potential (some (4^b)) y := by
  obtain ⟨p,hb,hs,hpa⟩ := exists_shortcutStationaryProfile_of_unbounded ha hu
  exact ⟨p,⟨hb,hs⟩,hpa,canonical_low_source_true_exit ⟨hb,hs⟩ ha hpa⟩

def negativeInwardFlux (p φ : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ y ∈ Ioc (R/2) R,negativePart (fun n => p n*φ n) (2*y)

theorem negative_inward_dominates (p φ : ℕ → ℝ) (R : ℕ) :
    -shortcutDualInwardFlux p φ R ≤ negativeInwardFlux p φ R := by
  rw [shortcutDualInwardFlux_eq_even_shell,←sum_neg_distrib]
  exact sum_le_sum (fun y _ => le_max_left _ _)

/-- The amount of negative EVEN incoming charge is bounded below uniformly
over every proposed signed repair, whenever its outward flux is small. -/
theorem uniform_negative_even_bill {p : ℕ → ℝ} (hp : Profile p) {a : ℕ}
    (ha : 0 < a) (hpa : 0 < p a) :
    ∃ δ : ℝ,0 < δ ∧ ∃ R0 : ℕ,∀ φ : ℕ → ℝ,Dual p φ →
      ∀ R : ℕ,R0 ≤ R → shortcutDualOutwardFlux p φ R ≤ δ →
        2*δ < negativeInwardFlux p φ R := by
  have hD := profile_contrast_positive hp ha hpa
  let δ := stationaryDirichletContrast p (3/2)/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : 3*δ < stationaryDirichletContrast p (3/2) := by dsimp [δ]; linarith
  have he := (tendsto_shortcutDualReward_sum hp.1 (by norm_num : (1:ℝ) < 3/2)).eventually
    (Ioi_mem_nhds hc)
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp he
  refine ⟨δ,hδ,R0,?_⟩
  intro φ hd R hR hout
  have hfinite := shortcutDualReward_sum_le_netFlux (fun n => (hp.1 n).1) hp.2 hd R
  have hn := negative_inward_dominates p φ R
  have hb := hR0 R hR
  linarith

theorem negativeInwardFlux_eq_even_shell (p φ : ℕ → ℝ) (R : ℕ) :
    negativeInwardFlux p φ R =
      ∑ n ∈ (Ioc R (2*R)).filter Even,negativePart (fun n => p n*φ n) n := by
  unfold negativeInwardFlux
  apply sum_bij (fun y _ => 2*y)
  · intro y hy
    simp only [mem_Ioc,mem_filter,Nat.even_iff] at hy ⊢
    omega
  · intro y _ z _ h
    omega
  · intro n hn
    have hh := mem_filter.mp hn
    have he := Nat.even_iff.mp hh.2
    have hr := mem_Ioc.mp hh.1
    refine ⟨n/2,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro y _
    rfl

theorem negativeInwardFlux_tendsto_of_even_summable {p φ : ℕ → ℝ}
    (hs : Summable (fun n => if Even n then negativePart (fun k => p k*φ k) n else 0)) :
    Tendsto (negativeInwardFlux p φ) atTop (𝓝 0) := by
  classical
  let g := fun n => if Even n then negativePart (fun k => p k*φ k) n else 0
  let A := fun R => (Ioc R (2*R)).filter Even
  have hg : ∀ n,0 ≤ g n := by
    intro n
    dsimp [g]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  have heq (R : ℕ) : negativeInwardFlux p φ R =
      ∑' n : ℕ,if n ∈ A R then g n else 0 := by
    rw [negativeInwardFlux_eq_even_shell,tsum_eq_sum (s := A R) (fun n hn => ite_eq_right hn)]
    apply sum_congr rfl
    intro n hn
    have hnA : n ∈ A R := hn
    rw [ite_eq_left hnA]
    exact (ite_eq_left (mem_filter.mp hn).2).symm
  change Tendsto (fun R : ℕ => negativeInwardFlux p φ R) atTop (𝓝 0)
  simp_rw [heq]
  have ht : Tendsto (fun R : ℕ => ∑' n : ℕ,if n ∈ A R then g n else 0)
      atTop (𝓝 (∑' _n : ℕ,(0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with R hR
      have hnot : n ∉ A R := by
        intro hn
        have := (mem_Ioc.mp (mem_filter.mp hn).1).1
        omega
      rw [ite_eq_right hnot]
    · exact Eventually.of_forall (fun R n => by
        by_cases hn : n ∈ A R
        · rw [ite_eq_left hn]
          exact le_of_eq (Real.norm_of_nonneg (hg n))
        · rw [ite_eq_right hn,norm_zero]
          exact hg n)
  simpa only [tsum_zero] using ht

theorem cofinal_outward_control_requires_nonsummable_even_negative {p φ : ℕ → ℝ}
    (hp : Profile p) (hd : Dual p φ) {a : ℕ} (ha : 0 < a) (hpa : 0 < p a)
    (hout : ∀ ε : ℝ,0 < ε → ∃ᶠ R : ℕ in atTop,shortcutDualOutwardFlux p φ R ≤ ε) :
    ¬Summable (fun n => if Even n then negativePart (fun k => p k*φ k) n else 0) := by
  intro hs
  obtain ⟨δ,hδ,R0,hR0⟩ := uniform_negative_even_bill hp ha hpa
  have he := (negativeInwardFlux_tendsto_of_even_summable hs).eventually (Iio_mem_nhds hδ)
  have hf := ((hout δ hδ).and_eventually he).and_eventually (eventually_ge_atTop R0)
  obtain ⟨R,⟨hsmall,hneg⟩,hlarge⟩ := hf.exists
  have hb := hR0 φ hd R hlarge hsmall
  linarith

end CollatzConjecture.LowChargePersistence
