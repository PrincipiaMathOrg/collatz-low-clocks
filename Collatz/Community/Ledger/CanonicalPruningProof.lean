import Collatz.Community.Routes.CanonicalPruningFlux
import Collatz.Ledger.ShortcutOrbitCompression
import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Community.Ledger.ShallowHistoryFlux
import Mathlib

noncomputable section
open Filter
open scoped Topology
namespace CollatzConjecture.CanonicalBellman

structure System where
  step : ℕ → ℕ
  parents : ℕ → Finset ℕ
  mem_parents : ∀ y n, n ∈ parents y ↔ step n = y
  weight : ℕ → ℝ
  weight_nonneg : ∀ n, 0 ≤ weight n
  weight_le_one : ∀ n, weight n ≤ 1

namespace System
variable (S : System)

def Acyclic (y : ℕ) : Prop := ∀ k : ℕ, 0 < k → S.step^[k] y ≠ y

def nodes (S : System) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | m + 1, y => insert y ((S.parents y).biUnion (nodes S m))

theorem mem_nodes (m y n : ℕ) :
    n ∈ S.nodes m y ↔ ∃ t < m, S.step^[t] n = y := by
  induction m generalizing y with
  | zero => simp [nodes]
  | succ m ih =>
    simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, ih]
    constructor
    · rintro (rfl | ⟨a, ha, t, ht, he⟩)
      · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      · exact ⟨t + 1, by omega, by
          rw [Function.iterate_succ_apply', he]; exact (S.mem_parents y a).mp ha⟩
    · rintro ⟨t, ht, he⟩
      cases t with
      | zero => exact Or.inl he
      | succ t =>
        exact Or.inr ⟨S.step^[t] n,
          (S.mem_parents y _).mpr (by simpa only [Function.iterate_succ_apply'] using he),
          t, by omega, rfl⟩

theorem hit_unique {y n i j : ℕ} (hy : S.Acyclic y)
    (hi : S.step^[i] n = y) (hj : S.step^[j] n = y) : i = j := by
  have hnot : ∀ a b : ℕ, a < b → S.step^[a] n = y → S.step^[b] n = y → False := by
    intro a b hab ha hb
    apply hy (b - a) (by omega)
    rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hb.trans ha.symm
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hnot i j h hi hj)
  · exact h
  · exact False.elim (hnot j i h hj hi)

theorem parent_acyclic {y a : ℕ} (hy : S.Acyclic y) (ha : a ∈ S.parents y) :
    S.Acyclic a := by
  intro k hk he
  have h1 : S.step^[1] a = y := by simpa using (S.mem_parents y a).mp ha
  have h2 : S.step^[1 + k] a = y := by rw [Function.iterate_add_apply, he]; exact h1
  have := S.hit_unique hy h1 h2
  omega

theorem root_not_children {y : ℕ} (hy : S.Acyclic y) (m : ℕ) :
    y ∉ (S.parents y).biUnion (S.nodes m) := by
  intro he
  obtain ⟨a, ha, hn⟩ := Finset.mem_biUnion.mp he
  obtain ⟨t, ht, h⟩ := (S.mem_nodes m a y).mp hn
  apply hy (t + 1) (by omega)
  rw [Function.iterate_succ_apply', h]
  exact (S.mem_parents y a).mp ha

theorem children_disjoint {y : ℕ} (hy : S.Acyclic y) (m : ℕ) :
    (↑(S.parents y) : Set ℕ).PairwiseDisjoint (S.nodes m) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro n hna hnb
  obtain ⟨i, hi, hei⟩ := (S.mem_nodes m a n).mp hna
  obtain ⟨j, hj, hej⟩ := (S.mem_nodes m b n).mp hnb
  have hai : S.step^[i + 1] n = y := by
    rw [Function.iterate_succ_apply', hei]; exact (S.mem_parents y a).mp ha
  have hbj : S.step^[j + 1] n = y := by
    rw [Function.iterate_succ_apply', hej]; exact (S.mem_parents y b).mp hb
  have hij : i = j := by have := S.hit_unique hy hai hbj; omega
  exact hab (by rw [hij] at hei; exact hei.symm.trans hej)

theorem sum_nodes_succ {y : ℕ} (hy : S.Acyclic y) (m : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ S.nodes (m + 1) y, g n =
      g y + ∑ a ∈ S.parents y, ∑ n ∈ S.nodes m a, g n := by
  rw [nodes, Finset.sum_insert (S.root_not_children hy m),
    Finset.sum_biUnion (S.children_disjoint hy m)]

def Iteration (c : ℕ → ℝ) (v : ℕ → ℕ → ℝ) : Prop :=
  (∀ y, v 0 y = 0) ∧ ∀ m y, v (m+1) y =
    max 0 (c y + ∑ a ∈ S.parents y, S.weight a * v m a)

variable {S}
theorem iteration_nonneg {c v} (hv : S.Iteration c v) (m y) : 0 ≤ v m y := by
  cases m with
  | zero => rw [hv.1]
  | succ m => rw [hv.2]; exact le_max_left _ _

theorem iteration_mono {c v} (hv : S.Iteration c v) (y) :
    Monotone (fun m => v m y) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m generalizing y with
  | zero => rw [hv.1]; exact iteration_nonneg hv _ _
  | succ m ih =>
    rw [hv.2 m y, hv.2 (m+1) y]
    exact max_le_max_left 0 (add_le_add_right
      (Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (ih a) (S.weight_nonneg a))) _)

theorem iteration_bound {c : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n)
    {y} (hy : S.Acyclic y) (m) :
    v m y ≤ ∑ n ∈ S.nodes m y, g n := by
  induction m generalizing y with
  | zero => simp only [hv.1, nodes, Finset.sum_empty, le_refl]
  | succ m ih =>
    rw [hv.2, S.sum_nodes_succ hy]
    apply max_le
    · exact add_nonneg (hg y) (Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun n hn => hg n)))
    · apply add_le_add (hc y)
      apply Finset.sum_le_sum
      intro a ha
      calc S.weight a * v m a ≤ v m a :=
        mul_le_of_le_one_left (iteration_nonneg hv m a) (S.weight_le_one a)
        _ ≤ _ := ih (S.parent_acyclic hy ha)

theorem iteration_bounded {c v g} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    {y} (hy : S.Acyclic y) (m) : v m y ≤ ∑' n, g n := by
  exact (iteration_bound hv hg hc hy m).trans
    (Summable.sum_le_tsum _ (fun n _ => hg n) hs)

def limit (S : System) (v : ℕ → ℕ → ℝ) (y : ℕ) : ℝ := by
  classical
  exact if S.Acyclic y then sSup (Set.range (fun m => v m y)) else 0

theorem limit_nonneg {c v g} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y) :
    0 ≤ S.limit v y := by
  unfold limit
  split_ifs with hy
  · have hb : BddAbove (Set.range (fun m => v m y)) :=
      ⟨∑' n, g n, by rintro _ ⟨m, rfl⟩; exact iteration_bounded hv hg hc hs hy m⟩
    have he := le_csSup hb (Set.mem_range_self 0)
    rwa [hv.1] at he
  · exact le_rfl

theorem iteration_tendsto {c v g} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    {y} (hy : S.Acyclic y) :
    Tendsto (fun m => v m y) atTop (𝓝 (S.limit v y)) := by
  have hb : BddAbove (Set.range (fun m => v m y)) :=
    ⟨∑' n, g n, by rintro _ ⟨m, rfl⟩; exact iteration_bounded hv hg hc hs hy m⟩
  simpa only [limit, ite_eq_left hy, sSup_range] using tendsto_atTop_ciSup (iteration_mono hv y) hb

theorem limit_fixed {c v g} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    {y} (hy : S.Acyclic y) :
    S.limit v y = max 0 (c y + ∑ a ∈ S.parents y, S.weight a * S.limit v a) := by
  have ht := iteration_tendsto hv hg hc hs hy
  have hu : Tendsto (fun m => max 0 (c y + ∑ a ∈ S.parents y, S.weight a * v m a))
      atTop (𝓝 (max 0 (c y + ∑ a ∈ S.parents y, S.weight a * S.limit v a))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.add
      (tendsto_finsetSum _ (fun a ha => tendsto_const_nhds.mul
        (iteration_tendsto hv hg hc hs (S.parent_acyclic hy ha)))))
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht' (by simpa only [Function.comp_def, hv.2] using hu)

theorem iteration_le {c : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {ψ : ℕ → ℝ} (hv : S.Iteration c v) (hψ : ∀ y, 0 ≤ ψ y)
    (hsub : ∀ y, S.Acyclic y → c y + ∑ a ∈ S.parents y, S.weight a * ψ a ≤ ψ y)
    {y} (hy : S.Acyclic y) (m) : v m y ≤ ψ y := by
  induction m generalizing y with
  | zero => rw [hv.1]; exact hψ y
  | succ m ih =>
    rw [hv.2]
    apply max_le (hψ y)
    apply le_trans _ (hsub y hy)
    apply add_le_add_right
    exact Finset.sum_le_sum (fun a ha =>
      mul_le_mul_of_nonneg_left (ih (S.parent_acyclic hy ha)) (S.weight_nonneg a))

theorem limit_le {c : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {ψ : ℕ → ℝ} (hv : S.Iteration c v) (hψ : ∀ y, 0 ≤ ψ y)
    (hsub : ∀ y, S.Acyclic y → c y + ∑ a ∈ S.parents y, S.weight a * ψ a ≤ ψ y)
    (y) : S.limit v y ≤ ψ y := by
  unfold limit
  split_ifs with hy
  · apply csSup_le (Set.range_nonempty _)
    rintro b ⟨m, rfl⟩
    exact iteration_le hv hψ hsub hy m
  · exact hψ y

theorem iteration_difference {c d : ℕ → ℝ} {v w : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (hv : S.Iteration c v) (hw : S.Iteration d w)
    (_hg : ∀ n, 0 ≤ g n) (hcd : ∀ n, |c n - d n| ≤ g n)
    {y} (hy : S.Acyclic y) (m) :
    |v m y - w m y| ≤ ∑ n ∈ S.nodes m y, g n := by
  induction m generalizing y with
  | zero => simp only [hv.1, hw.1, sub_self, abs_zero, nodes, Finset.sum_empty, le_refl]
  | succ m ih =>
    rw [hv.2, hw.2, S.sum_nodes_succ hy]
    calc |max 0 (c y + ∑ a ∈ S.parents y, S.weight a * v m a) -
            max 0 (d y + ∑ a ∈ S.parents y, S.weight a * w m a)|
        ≤ |(c y - d y) + ∑ a ∈ S.parents y, S.weight a * (v m a - w m a)| := by
          have hh := abs_max_sub_max_le_abs
            (c y + ∑ a ∈ S.parents y, S.weight a * v m a)
            (d y + ∑ a ∈ S.parents y, S.weight a * w m a) 0
          rw [max_comm _ 0,max_comm _ 0] at hh
          convert hh using 1
          congr 1
          simp only [mul_sub,Finset.sum_sub_distrib]
          ring
      _ ≤ |c y - d y| + ∑ a ∈ S.parents y, |S.weight a * (v m a - w m a)| :=
        (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
      _ ≤ g y + ∑ a ∈ S.parents y, ∑ n ∈ S.nodes m a, g n := by
        apply add_le_add (hcd y)
        apply Finset.sum_le_sum
        intro a ha
        rw [abs_mul, abs_of_nonneg (S.weight_nonneg a)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (S.weight_le_one a)).trans
          (ih (S.parent_acyclic hy ha))

end System

/-- Exact finite incidence summation; no independence or path cutoff is assumed. -/
theorem sum_incidence (Y : Finset ℕ) (A : ℕ → Finset ℕ) (u : ℕ → ℝ) :
    ∑ y ∈ Y, ∑ n ∈ A y, u n =
      ∑ n ∈ Y.biUnion A, ((Y.filter (fun y => n ∈ A y)).card : ℝ) * u n := by
  classical
  calc
    _ = ∑ y ∈ Y, ∑ n ∈ Y.biUnion A, if n ∈ A y then u n else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      calc
        _ = ∑ n ∈ A y, if n ∈ A y then u n else 0 := by
          apply Finset.sum_congr rfl; intro n hn; rw [ite_eq_left hn]
        _ = _ := Finset.sum_subset (fun n hn => Finset.mem_biUnion.mpr ⟨y,hy,hn⟩)
          (fun n _ hn => ite_eq_right hn)
    _ = ∑ n ∈ Y.biUnion A, ∑ y ∈ Y, if n ∈ A y then u n else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]

theorem sum_incidence_le (Y : Finset ℕ) (A : ℕ → Finset ℕ) (u : ℕ → ℝ)
    (C : ℝ) (hu : ∀ n, 0 ≤ u n)
    (hc : ∀ n ∈ Y.biUnion A, ((Y.filter (fun y => n ∈ A y)).card : ℝ) ≤ C) :
    ∑ y ∈ Y, ∑ n ∈ A y, u n ≤ C * ∑ n ∈ Y.biUnion A, u n := by
  rw [sum_incidence, Finset.mul_sum]
  exact Finset.sum_le_sum (fun n hn => mul_le_mul_of_nonneg_right (hc n hn) (hu n))

/-- A finite set of reachable labels is covered by the actual orbit prefix. -/
theorem reachable_card_le (f : ℕ → ℕ) (n m H : ℕ) (Y : Finset ℕ)
    (hy : ∀ y ∈ Y, y < H ∧ ∃ t < m, f^[t] n = y) :
    Y.card ≤ ((Finset.range m).filter (fun t => f^[t] n < H)).card := by
  have hsub : Y ⊆ ((Finset.range m).filter (fun t => f^[t] n < H)).image
      (fun t => f^[t] n) := by
    intro y hyY
    obtain ⟨hlt,t,ht,he⟩ := hy y hyY
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ht, by rwa [he]⟩,he⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)
end CollatzConjecture.CanonicalBellman


noncomputable section
open Filter Finset Function
open scoped Topology
namespace CollatzConjecture.CanonicalPruning
open Routes.CanonicalPruningFlux CanonicalBellman

theorem survival_le_one (n : ℕ) : shortcutSurvival 1 n ≤ 1 := by
  have h : 0 ≤ shortcutPrefixCorrection 1 n :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  rw [shortcutSurvival, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr h)

theorem parents_formula (y : ℕ) : parents y =
    insert (2*y) (if y%3=2 then {(2*y-1)/3} else ∅) := rfl

def system : CanonicalBellman.System where
  step := shortcutStep
  parents := parents
  mem_parents := by
    intro y n
    rw [shortcutStep_eq_iff_dual_parents]
    by_cases h : y % 3 = 2 <;> simp [parents_formula,h]
  weight := shortcutSurvival 1
  weight_nonneg := fun _ => (Real.exp_pos _).le
  weight_le_one := survival_le_one

theorem adjoint_sum (φ : ℕ → ℝ) (y : ℕ) :
    ∑ n ∈ parents y, shortcutSurvival 1 n * φ n = shortcutDualAdjoint φ y := by
  have he : Even (2*y) := Nat.even_iff.mpr (by omega)
  have hsurv : shortcutSurvival 1 (2*y) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
  by_cases h : y%3=2
  · have hn : 2*y ≠ (2*y-1)/3 := by omega
    simp [parents_formula,h,hn,hsurv,shortcutDualAdjoint]
  · simp [parents_formula,h,hsurv,shortcutDualAdjoint]

theorem horizon_iteration (Q : Option ℕ) : system.Iteration (reward Q) (horizon Q) :=
  ⟨horizon_zero Q, horizon_succ Q⟩

def sourceWeight (n : ℕ) : ℝ := (n : ℝ)^(-3/2 : ℝ)

theorem sourceWeight_nonneg (n : ℕ) : 0 ≤ sourceWeight n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem sourceWeight_summable : Summable sourceWeight :=
  Real.summable_nat_rpow.mpr (by norm_num)

theorem dualReward_abs_le (n : ℕ) : |shortcutDualReward (3/2) n| ≤ sourceWeight n := by
  have hp : 0 ≤ (n : ℝ)^(3/2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc : |((if n%3=2 then 1 else 0 : ℝ)-1/3)| ≤ 1 := by split_ifs <;> norm_num
  unfold shortcutDualReward sourceWeight
  rw [abs_div, abs_of_nonneg hp,show (-3/2 : ℝ)=-(3/2 : ℝ) by ring,
    Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
  exact div_le_div_of_nonneg_right hc hp

theorem reward_abs_le (Q : Option ℕ) (n : ℕ) : |reward Q n| ≤ sourceWeight n := by
  cases Q with
  | none => exact dualReward_abs_le n
  | some Q => rw [reward_some]; split_ifs <;> simp_all only [abs_zero, sourceWeight_nonneg, dualReward_abs_le]

theorem reward_le (Q : Option ℕ) (n : ℕ) : reward Q n ≤ sourceWeight n :=
  (le_abs_self _).trans (reward_abs_le Q n)

theorem potential_nonnegative (Q : Option ℕ) (y : ℕ) : 0 ≤ potential Q y :=
  CanonicalBellman.System.limit_nonneg (horizon_iteration Q) sourceWeight_nonneg
    (reward_le Q) sourceWeight_summable y

theorem finite_horizons (Q : Option ℕ) {y : ℕ} (hy : Nonperiodic y) (m : ℕ) :
    0 ≤ horizon Q m y ∧ horizon Q m y ≤ absoluteBudget :=
  ⟨CanonicalBellman.System.iteration_nonneg (horizon_iteration Q) m y,
    CanonicalBellman.System.iteration_bounded (horizon_iteration Q) sourceWeight_nonneg
      (reward_le Q) sourceWeight_summable hy m⟩

theorem horizon_convergence (Q : Option ℕ) {y : ℕ} (hy : Nonperiodic y) :
    Tendsto (fun m : ℕ => horizon Q m y) atTop (𝓝 (potential Q y)) :=
  CanonicalBellman.System.iteration_tendsto (horizon_iteration Q) sourceWeight_nonneg
    (reward_le Q) sourceWeight_summable hy

theorem potential_fixed (Q : Option ℕ) {y : ℕ} (hy : Nonperiodic y) :
    potential Q y = max 0 (reward Q y + shortcutDualAdjoint (potential Q) y) := by
  have h := CanonicalBellman.System.limit_fixed (horizon_iteration Q) sourceWeight_nonneg
    (reward_le Q) sourceWeight_summable hy
  change potential Q y = max 0 (reward Q y + ∑ n ∈ parents y,
    shortcutSurvival 1 n * potential Q n) at h
  rwa [adjoint_sum] at h

theorem potential_least (Q : Option ℕ) (ψ : ℕ → ℝ) (hψ : ∀ y,0 ≤ ψ y)
    (hsub : ∀ y,Nonperiodic y → reward Q y ≤ ψ y-shortcutDualAdjoint ψ y) (y : ℕ) :
    potential Q y ≤ ψ y := by
  apply CanonicalBellman.System.limit_le (horizon_iteration Q) hψ
  intro z hz
  change reward Q z + ∑ n ∈ parents z, shortcutSurvival 1 n * ψ n ≤ ψ z
  rw [adjoint_sum]
  linarith [hsub z hz]

theorem positive_profile_unbounded {p : ℕ → ℝ} (hp : Profile p) {y : ℕ}
    (hy : 0<y) (hpy : 0<p y) : HasUnboundedOrbit y := by
  apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit y).mpr
  intro hb
  exact hpy.ne' (shortcutStationaryProfile_eq_zero_of_bounded hp.1 hp.2 hy hb)

theorem positive_profile_nonperiodic {p : ℕ → ℝ} (hp : Profile p) {y : ℕ}
    (hy : 0<y) (hpy : 0<p y) : Nonperiodic y := by
  intro k hk he
  have hi := injective_shortcutIterates_of_hasUnboundedOrbit (positive_profile_unbounded hp hy hpy)
  have h0 : shortcutStep^[k] y = shortcutStep^[0] y := he
  have := hi h0
  omega

theorem positive_profile_ancestor {p : ℕ → ℝ} (hp : Profile p) {y : ℕ} (hpy : 0<p y)
    (t : ℕ) {n : ℕ} (ht : shortcutStep^[t] n = y) : 0<p n := by
  induction t generalizing n with
  | zero => change n=y at ht; rwa [ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply] at ht
    rw [hp.2 n]
    exact mul_pos (Real.exp_pos _) (ih ht)

def activeBoundary (p : ℕ → ℝ) (R : ℕ) : Finset ℕ :=
  ((Icc 1 R).filter (fun y => R < shortcutStep y)).filter (fun y => 0<p y)

theorem activeBoundary_mem {p : ℕ → ℝ} {R y : ℕ} (hy : y ∈ activeBoundary p R) :
    0<y ∧ y≤R ∧ R<shortcutStep y ∧ 0<p y := by
  simp only [activeBoundary,mem_filter,mem_Icc] at hy
  exact ⟨hy.1.1.1,hy.1.1.2,hy.1.2,hy.2⟩

theorem flux_eq_active {p : ℕ → ℝ} (hp : Profile p) (φ : ℕ → ℝ) (R : ℕ) :
    shortcutDualOutwardFlux p φ R = ∑ y ∈ activeBoundary p R, p y * φ y := by
  symm
  apply sum_subset (filter_subset _ _)
  intro y hy hnot
  have hn : ¬0<p y := by
    intro hpos; exact hnot (mem_filter.mpr ⟨hy,hpos⟩)
  have hz : p y=0 := le_antisymm (le_of_not_gt hn) (hp.1 y).1
  rw [hz,zero_mul]

theorem active_horizon_tendsto {p : ℕ → ℝ} (hp : Profile p) (Q : Option ℕ) (R : ℕ) :
    Tendsto (fun m : ℕ => ∑ y ∈ activeBoundary p R, p y * horizon Q m y)
      atTop (𝓝 (shortcutDualOutwardFlux p (potential Q) R)) := by
  rw [flux_eq_active hp]
  apply tendsto_finsetSum
  intro y hy
  have h := activeBoundary_mem hy
  exact tendsto_const_nhds.mul (horizon_convergence Q (positive_profile_nonperiodic hp h.1 h.2.2.2))

def highReward (Q n : ℕ) : ℝ := if Q<n then sourceWeight n else 0

theorem highReward_nonneg (Q n : ℕ) : 0 ≤ highReward Q n := by
  unfold highReward; split_ifs <;> first | exact sourceWeight_nonneg n | exact le_rfl

theorem reward_difference (Q n : ℕ) : |reward none n-reward (some Q) n| ≤ highReward Q n := by
  rw [reward_none,reward_some]
  by_cases h : n≤Q
  · simp only [ite_eq_left h,sub_self,abs_zero,highReward,ite_eq_right (not_lt.mpr h),le_refl]
  · simp only [ite_eq_right h,sub_zero,highReward,ite_eq_left (lt_of_not_ge h)]
    exact dualReward_abs_le n

theorem finite_horizon_difference (Q m y : ℕ) (hy : Nonperiodic y) :
    |horizon none m y-horizon (some Q) m y| ≤
      ∑ n ∈ (system.nodes m y).filter (fun n => Q<n), sourceWeight n := by
  have h := CanonicalBellman.System.iteration_difference (horizon_iteration none)
    (horizon_iteration (some Q)) (highReward_nonneg Q) (reward_difference Q) hy m
  simpa only [sum_filter,highReward] using h

theorem reachable_boundary_count {p : ℕ → ℝ} (hp : Profile p) (b m n : ℕ)
    (hn : 0<n) (hactive : ∃ y ∈ activeBoundary p (2^b), n ∈ system.nodes m y) :
    (((activeBoundary p (2^b)).filter (fun y => n ∈ system.nodes m y)).card : ℝ) ≤
      (3*(99/50 : ℝ)^10)*(99/50 : ℝ)^b := by
  obtain ⟨y,hy,hny⟩ := hactive
  have hY := activeBoundary_mem hy
  obtain ⟨t,ht,he⟩ := (system.mem_nodes m y n).mp hny
  have hpn := positive_profile_ancestor hp hY.2.2.2 t he
  have hu := positive_profile_unbounded hp hn hpn
  have hc := reachable_card_le shortcutStep n m (2^(b+1))
    ((activeBoundary p (2^b)).filter (fun y => n ∈ system.nodes m y)) (by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
      have hz3 := activeBoundary_mem hz1
      refine ⟨?_,(system.mem_nodes m z n).mp hz2⟩
      have hpw : 0<(2:ℕ)^b := by positivity
      rw [pow_succ]
      omega)
  exact (show (((activeBoundary p (2^b)).filter (fun y => n ∈ system.nodes m y)).card : ℝ) ≤
      (((range m).filter (fun t => shortcutStep^[t] n < 2^(b+1))).card : ℝ) by exact_mod_cast hc).trans
    (shortcutOrbit_dyadicCount_le_of_oddCountTail
      (injective_shortcutIterates_of_hasUnboundedOrbit hu) shortcutOddCount_high_card_le m b)

theorem cutoff_rpow (b : ℕ) : ((4^b : ℕ) : ℝ)^(-1/2 : ℝ) = (1/2 : ℝ)^b := by
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0 : ℝ)≤4),
    mul_comm (b : ℝ),Real.rpow_mul_natCast (by norm_num : (0 : ℝ)≤4)]
  congr 1
  norm_num [Real.rpow_neg,Real.rpow_div_two_eq_sqrt]

theorem geometric_envelope (b : ℕ) :
    (3*(99/50 : ℝ)^10)*(99/50 : ℝ)^b * (3*(1/2 : ℝ)^b) ≤
      16384*(99/100 : ℝ)^b := by
  have hc : 9*(99/50 : ℝ)^10≤16384 := by norm_num
  calc _ = (9*(99/50 : ℝ)^10)*(99/100 : ℝ)^b := by
         rw [show (99/100 : ℝ)=(99/50)*(1/2) by norm_num,mul_pow]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem finite_source_tail {p : ℕ → ℝ} (hp : Profile p) (b m : ℕ) :
    ∑ y ∈ activeBoundary p (2^b),
      ∑ n ∈ (system.nodes m y).filter (fun n => 4^b<n),sourceWeight n ≤
      16384*(99/100 : ℝ)^b := by
  let Y := activeBoundary p (2^b)
  let A := fun y => (system.nodes m y).filter (fun n => 4^b<n)
  let U := Y.biUnion A
  let C : ℝ := (3*(99/50 : ℝ)^10)*(99/50 : ℝ)^b
  have hc : ∀ n ∈ U, ((Y.filter (fun y => n ∈ A y)).card : ℝ) ≤ C := by
    intro n hn
    obtain ⟨y,hy,hny⟩ := mem_biUnion.mp hn
    obtain ⟨hnode,hlarge⟩ := mem_filter.mp hny
    have hnpos : 0<n := lt_of_le_of_lt (Nat.zero_le _) hlarge
    have hsub : Y.filter (fun y => n ∈ A y) ⊆
        Y.filter (fun y => n ∈ system.nodes m y) := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz1,(mem_filter.mp hz2).1⟩
    have hcard := card_le_card hsub
    exact (show ((Y.filter (fun y => n ∈ A y)).card : ℝ) ≤
        ((Y.filter (fun y => n ∈ system.nodes m y)).card : ℝ) by exact_mod_cast hcard).trans
      (reachable_boundary_count hp b m n hnpos ⟨y,hy,hnode⟩)
  have htail : ∑ n ∈ U,sourceWeight n ≤ 3*(1/2 : ℝ)^b := by
    have h := ShallowWordTail.finite_tail_real_le U
      (A := ((4^b : ℕ) : ℝ)) (by
        exact_mod_cast (show 1≤(4:ℕ)^b by exact Nat.one_le_pow _ _ (by decide))) (by
          intro n hn
          obtain ⟨y,hy,hny⟩ := mem_biUnion.mp hn
          exact_mod_cast (mem_filter.mp hny).2.le)
    rwa [cutoff_rpow] at h
  exact (sum_incidence_le Y A sourceWeight C sourceWeight_nonneg hc).trans
    ((mul_le_mul_of_nonneg_left htail (by dsimp [C]; positivity)).trans (geometric_envelope b))

theorem finite_flux_difference {p : ℕ → ℝ} (hp : Profile p) (b m : ℕ) :
    |(∑ y ∈ activeBoundary p (2^b),p y*horizon none m y) -
       (∑ y ∈ activeBoundary p (2^b),p y*horizon (some (4^b)) m y)| ≤
      16384*(99/100 : ℝ)^b := by
  rw [← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (finite_source_tail hp b m)
  apply sum_le_sum
  intro y hy
  have hY := activeBoundary_mem hy
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp.1 y).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hp.1 y).2).trans
    (finite_horizon_difference (4^b) m y (positive_profile_nonperiodic hp hY.1 hY.2.2.2))

theorem source_truncation {p : ℕ → ℝ} (hp : Profile p) (b : ℕ) :
    |shortcutDualOutwardFlux p (potential none) (2^b)-lowSourceFlux p b| ≤
      16384*(99/100 : ℝ)^b := by
  have ht := ((active_horizon_tendsto hp none (2^b)).sub
    (active_horizon_tendsto hp (some (4^b)) (2^b))).abs
  exact le_of_tendsto ht (Filter.Eventually.of_forall (finite_flux_difference hp b))

theorem potential_dual {p : ℕ → ℝ} (hp : Profile p) {y : ℕ} (hy : 0<y) (hpy : 0<p y) :
    shortcutDualReward (3/2) y ≤ potential none y-shortcutDualAdjoint (potential none) y := by
  have hf := potential_fixed none (positive_profile_nonperiodic hp hy hpy)
  have hh := le_max_right 0 (reward none y+shortcutDualAdjoint (potential none) y)
  rw [←hf,reward_none] at hh
  linarith

theorem central_criterion : NoDivergentOrbit ↔ CofinalLowSourceFlux := by
  constructor
  · intro h p hp ε hε
    have hz := noDivergentOrbit_iff_stationaryProfiles_vanish.mp h p hp.1 hp.2
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro b
    have hf : lowSourceFlux p b=0 := by
      unfold lowSourceFlux shortcutDualOutwardFlux
      apply sum_eq_zero
      intro y hy
      rw [hz y (mem_Icc.mp (mem_filter.mp hy).1).1,zero_mul]
    rw [hf]
    exact hε.le
  · intro h
    apply noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos.mpr
    intro p hbound hstep
    have hp : Profile p := ⟨hbound,hstep⟩
    have ht := (tendsto_shortcutDualReward_sum hbound (by norm_num : (1:ℝ)<3/2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
    have herr : Tendsto (fun b : ℕ => 16384*(99/100 : ℝ)^b) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤99/100) (by norm_num : (99/100:ℝ)<1))
    by_contra! hpos
    have hε : 0<stationaryDirichletContrast p (3/2)/3 := by positivity
    have he : ∀ᶠ b : ℕ in atTop,16384*(99/100 : ℝ)^b<stationaryDirichletContrast p (3/2)/3 :=
      (tendsto_order.mp herr).2 _ hε
    have hfreq := (h p hp _ hε).and_eventually he
    have hle := le_of_tendsto_of_frequently ht (hfreq.mono (by
      intro b hb
      have hf := shortcutDualReward_sum_le_outwardFlux (fun n => (hp.1 n).1)
        (potential_nonnegative none) hp.2 (fun n hn hpn => potential_dual hp hn hpn) (2^b)
      have hd := le_abs_self (shortcutDualOutwardFlux p (potential none) (2^b)-lowSourceFlux p b)
      have he := source_truncation hp b
      change (∑ n ∈ Icc 1 (2^b),p n*shortcutDualReward (3/2) n) ≤
        2*(stationaryDirichletContrast p (3/2)/3)
      linarith))
    linarith

theorem canonical_flux_package : Routes.CanonicalPruningFlux.Package where
  nonnegative := potential_nonnegative
  finite_horizons := fun Q _y hy m => finite_horizons Q hy m
  convergence := fun Q _y hy => horizon_convergence Q hy
  fixed_point := fun Q _y hy => potential_fixed Q hy
  least := potential_least
  source_truncation := fun _p hp b => source_truncation hp b
  central_criterion := central_criterion

end CollatzConjecture.CanonicalPruning
