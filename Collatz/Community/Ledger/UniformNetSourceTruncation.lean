import Collatz.Community.Ledger.CanonicalPruningProof
import Mathlib

/- Uniform signed-net source truncation. Existing CanonicalBellman foundations
are imported unchanged; the local development excerpt is not included. -/


/- Finite conservative transport and reflected (pruned) potentials. -/
noncomputable section
namespace CollatzConjecture.FinitePruningNetFlux

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def adjoint (next : ι → ι) (v : ι → ℝ) (y : ι) : ℝ :=
  ∑ n, if next n = y then v n else 0

def flux (next : ι → ι) (C : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ y ∈ C, (v y - adjoint next v y)

theorem adjoint_sum (next : ι → ι) (v : ι → ℝ) :
    ∑ y, adjoint next v y = ∑ y, v y := by
  unfold adjoint
  rw [sum_comm]
  simp

theorem adjoint_sub (next : ι → ι) (v w : ι → ℝ) (y : ι) :
    adjoint next (fun n => v n - w n) y = adjoint next v y - adjoint next w y := by
  unfold adjoint
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem adjoint_nonneg (next : ι → ι) {v : ι → ℝ} (hv : ∀ y, 0 ≤ v y) (y : ι) :
    0 ≤ adjoint next v y := by
  apply sum_nonneg
  intro n _
  split_ifs <;> first | exact hv n | exact le_rfl

theorem adjoint_mono (next : ι → ι) {v w : ι → ℝ} (h : ∀ y, v y ≤ w y) (y : ι) :
    adjoint next v y ≤ adjoint next w y := by
  apply sum_le_sum
  intro n _
  split_ifs <;> first | exact h n | exact le_rfl

theorem flux_sub (next : ι → ι) (C : Finset ι) (v w : ι → ℝ) :
    flux next C (fun n => v n - w n) = flux next C v - flux next C w := by
  simp only [flux, adjoint_sub]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

/-- Positive-part subsolutions have total cut flux bounded by their source budget. -/
theorem abs_flux_le_source (next : ι → ι) (C : Finset ι) (v d : ι → ℝ)
    (hd : ∀ y, 0 ≤ d y) (hsub : ∀ y, v y - adjoint next v y ≤ d y) :
    |flux next C v| ≤ ∑ y, d y := by
  have hbound (A : Finset ι) : flux next A v ≤ ∑ y, d y := by
    unfold flux
    apply (sum_le_sum (fun y _ => hsub y)).trans
    exact sum_le_univ_sum_of_nonneg (fun y => hd y)
  have htotal : flux next univ v = 0 := by
    rw [flux, sum_sub_distrib, adjoint_sum, sub_self]
  have hsplit : flux next C v + flux next Cᶜ v = 0 := by
    rw [flux, flux, sum_add_sum_compl]
    exact htotal
  rw [abs_le]
  exact ⟨by linarith [hbound Cᶜ], hbound C⟩

theorem reflected_sub_le {a b M : ℝ} (hM : 0 ≤ M) (hab : a - b ≤ M) :
    max 0 a - max 0 b ≤ M := by
  have hh : max 0 a ≤ max 0 b + M := by
    apply max_le
    · linarith [le_max_left (0 : ℝ) b]
    · linarith [le_max_right (0 : ℝ) b]
  linarith

/-- The local Kato inequality is derived from the actual reflected equations. -/
theorem positive_part_subsolution
    (next : ι → ι) (K : Finset ι) (v w c d : ι → ℝ)
    (hv : ∀ y ∈ K, v y = max 0 (c y + adjoint next v y))
    (hw : ∀ y ∈ K, w y = max 0 (d y + adjoint next w y))
    (hzero : ∀ y ∉ K, v y = 0 ∧ w y = 0) (y : ι) :
    max (w y - v y) 0 - adjoint next (fun n => max (w n - v n) 0) y ≤
      max (d y - c y) 0 := by
  let u : ι → ℝ := fun n => max (w n - v n) 0
  have hu : ∀ n, 0 ≤ u n := fun n => le_max_right _ _
  have hA := adjoint_mono next (fun n => le_max_left (w n - v n) 0) y
  rw [adjoint_sub] at hA
  by_cases hy : y ∈ K
  · have hM : 0 ≤ max (d y - c y) 0 + adjoint next u y :=
      add_nonneg (le_max_right _ _) (adjoint_nonneg next hu y)
    have hm : (d y + adjoint next w y) - (c y + adjoint next v y) ≤
        max (d y - c y) 0 + adjoint next u y := by
      change adjoint next w y - adjoint next v y ≤ adjoint next u y at hA
      linarith [le_max_left (d y - c y) 0]
    have hh := reflected_sub_le hM hm
    rw [← hw y hy, ← hv y hy] at hh
    have hmax : max (w y - v y) 0 ≤ max (d y - c y) 0 + adjoint next u y :=
      max_le hh hM
    linarith
  · obtain ⟨hv0, hw0⟩ := hzero y hy
    simp only [hv0, hw0, sub_self, max_self]
    have ha := adjoint_nonneg next hu y
    change 0 ≤ adjoint next (fun n => max (w n - v n) 0) y at ha
    linarith [le_max_right (d y - c y) 0]

theorem positive_parts_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0)]
    ring
  · rw [max_eq_right (by linarith : x ≤ 0), max_eq_left (by linarith : 0 ≤ -x)]
    ring

theorem positive_parts_add (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0), abs_of_nonneg hx, add_zero]
  · rw [max_eq_right (by linarith : x ≤ 0), max_eq_left (by linarith : 0 ≤ -x),
      abs_of_nonpos (by linarith), zero_add]

/-- Signed net cut flux is 1-Lipschitz in the ORIGINAL source rewards.
The estimate is independent of graph size, path depth and repeated crossings. -/
theorem flux_lipschitz
    (next : ι → ι) (C K : Finset ι) (v w c d : ι → ℝ)
    (hv : ∀ y ∈ K, v y = max 0 (c y + adjoint next v y))
    (hw : ∀ y ∈ K, w y = max 0 (d y + adjoint next w y))
    (hzero : ∀ y ∉ K, v y = 0 ∧ w y = 0) :
    |flux next C w - flux next C v| ≤ ∑ y, |d y - c y| := by
  let u : ι → ℝ := fun y => max (w y - v y) 0
  let z : ι → ℝ := fun y => max (v y - w y) 0
  have hu := abs_flux_le_source next C u (fun y => max (d y - c y) 0)
    (fun _ => le_max_right _ _) (positive_part_subsolution next K v w c d hv hw hzero)
  have hz := abs_flux_le_source next C z (fun y => max (c y - d y) 0)
    (fun _ => le_max_right _ _) (positive_part_subsolution next K w v d c hw hv
      (fun y hy => (hzero y hy).symm))
  have he : (fun y => w y - v y) = (fun y => u y - z y) := by
    funext y
    dsimp only [u, z]
    simpa only [neg_sub] using (positive_parts_sub (w y - v y)).symm
  rw [← flux_sub, he, flux_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add hu hz).trans
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  simpa only [neg_sub] using positive_parts_add (d y - c y)

end CollatzConjecture.FinitePruningNetFlux


noncomputable section
namespace CollatzConjecture.SupportedPruningFlux

open Finset
variable {ι : Type*} [DecidableEq ι]

def transport (S : Finset ι) (next : ι → ι) (v : ι → ℝ) (y : ι) : ℝ :=
  ∑ n ∈ S, if next n = y then v n else 0

def flux (S : Finset ι) (next : ι → ι) (C : Finset ι) (v : ι → ℝ) : ℝ :=
  ∑ y ∈ C, (v y - transport S next v y)

theorem transport_sub (S : Finset ι) (next : ι → ι) (v w : ι → ℝ) (y : ι) :
    transport S next (fun n => v n - w n) y = transport S next v y - transport S next w y := by
  unfold transport
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  split_ifs <;> ring

theorem transport_nonneg (S : Finset ι) (next : ι → ι) {v : ι → ℝ}
    (hv : ∀ y, 0 ≤ v y) (y : ι) : 0 ≤ transport S next v y := by
  apply sum_nonneg
  intro n _
  split_ifs <;> first | exact hv n | exact le_rfl

theorem transport_mono (S : Finset ι) (next : ι → ι) {v w : ι → ℝ}
    (h : ∀ y, v y ≤ w y) (y : ι) : transport S next v y ≤ transport S next w y := by
  apply sum_le_sum
  intro n _
  split_ifs <;> first | exact h n | exact le_rfl

theorem flux_sub (S : Finset ι) (next : ι → ι) (C : Finset ι) (v w : ι → ℝ) :
    flux S next C (fun n => v n - w n) = flux S next C v - flux S next C w := by
  simp only [flux, transport_sub]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

theorem transport_sum (S U : Finset ι) (next : ι → ι) (v : ι → ℝ)
    (hU : ∀ n ∈ S, next n ∈ U) :
    ∑ y ∈ U, transport S next v y = ∑ n ∈ S, v n := by
  unfold transport
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  simp [hU n hn]

theorem transport_zero_off (S U : Finset ι) (next : ι → ι) (v : ι → ℝ)
    (hU : ∀ n ∈ S, next n ∈ U) {y : ι} (hy : y ∉ U) : transport S next v y = 0 := by
  apply sum_eq_zero
  intro n hn
  rw [ite_eq_right (by intro he; exact hy (he ▸ hU n hn))]

/-- A finite-support divergence bound controls BOTH signs of every cut. -/
theorem abs_flux_le_source (S : Finset ι) (next : ι → ι) (C : Finset ι) (v d : ι → ℝ)
    (hz : ∀ y ∉ S, v y = 0) (hd : ∀ y, 0 ≤ d y)
    (hsub : ∀ y, v y - transport S next v y ≤ if y ∈ S then d y else 0) :
    |flux S next C v| ≤ ∑ y ∈ S, d y := by
  let U := S ∪ S.image next
  have hSU : S ⊆ U := subset_union_left
  have hnext : ∀ n ∈ S, next n ∈ U := fun n hn => mem_union_right _ (mem_image.mpr ⟨n, hn, rfl⟩)
  have hvU : ∑ y ∈ U, v y = ∑ y ∈ S, v y := by
    symm
    exact sum_subset hSU (fun y _ hy => hz y hy)
  have htot : flux S next U v = 0 := by
    rw [flux, sum_sub_distrib, transport_sum S U next v hnext, hvU, sub_self]
  have hbound (A : Finset ι) (hAU : A ⊆ U) : flux S next A v ≤ ∑ y ∈ S, d y := by
    unfold flux
    apply (sum_le_sum (fun y _ => hsub y)).trans
    calc
      _ ≤ ∑ y ∈ U, if y ∈ S then d y else 0 :=
        sum_le_sum_of_subset_of_nonneg hAU (fun y _ _ => by split_ifs <;> first | exact hd y | exact le_rfl)
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext y
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun hy => hSU hy)
  have heq : flux S next C v = flux S next (U.filter (fun y => y ∈ C)) v := by
    symm
    unfold flux
    apply sum_subset (fun y hy => (mem_filter.mp hy).2)
    intro y hy hnot
    have hyU : y ∉ U := fun hu => hnot (mem_filter.mpr ⟨hu, hy⟩)
    rw [hz y (fun hs => hyU (hSU hs)), transport_zero_off S U next v hnext hyU, sub_self]
  have hsplit : flux S next (U.filter (fun y => y ∈ C)) v +
      flux S next (U.filter (fun y => y ∉ C)) v = 0 := by
    rw [flux, flux, sum_filter_add_sum_filter_not]
    exact htot
  rw [heq, abs_le]
  exact ⟨by linarith [hbound (U.filter (fun y => y ∉ C)) (filter_subset _ _) ],
    hbound _ (filter_subset _ _)⟩

theorem positive_part_subsolution
    (S : Finset ι) (next : ι → ι) (v w c d : ι → ℝ)
    (hv : ∀ y ∈ S, v y = max 0 (c y + transport S next v y))
    (hw : ∀ y ∈ S, w y = max 0 (d y + transport S next w y))
    (hzero : ∀ y ∉ S, v y = 0 ∧ w y = 0) (y : ι) :
    max (w y - v y) 0 - transport S next (fun n => max (w n - v n) 0) y ≤
      if y ∈ S then max (d y - c y) 0 else 0 := by
  let u : ι → ℝ := fun n => max (w n - v n) 0
  have hu : ∀ n, 0 ≤ u n := fun n => le_max_right _ _
  have hA := transport_mono S next (fun n => le_max_left (w n - v n) 0) y
  rw [transport_sub] at hA
  by_cases hy : y ∈ S
  · rw [ite_eq_left hy]
    have hM : 0 ≤ max (d y - c y) 0 + transport S next u y :=
      add_nonneg (le_max_right _ _) (transport_nonneg S next hu y)
    have hm : (d y + transport S next w y) - (c y + transport S next v y) ≤
        max (d y - c y) 0 + transport S next u y := by
      change transport S next w y - transport S next v y ≤ transport S next u y at hA
      linarith [le_max_left (d y - c y) 0]
    have hh := FinitePruningNetFlux.reflected_sub_le hM hm
    rw [← hw y hy, ← hv y hy] at hh
    have hmax := max_le hh hM
    linarith
  · obtain ⟨hv0, hw0⟩ := hzero y hy
    rw [ite_eq_right hy, hv0, hw0, sub_self, max_self]
    have ha := transport_nonneg S next hu y
    change 0 ≤ transport S next (fun n => max (w n - v n) 0) y at ha
    linarith

/-- Uniform original-source l1 stability on an arbitrary finite spatial set. -/
theorem flux_lipschitz
    (S : Finset ι) (next : ι → ι) (C : Finset ι) (v w c d : ι → ℝ)
    (hv : ∀ y ∈ S, v y = max 0 (c y + transport S next v y))
    (hw : ∀ y ∈ S, w y = max 0 (d y + transport S next w y))
    (hzero : ∀ y ∉ S, v y = 0 ∧ w y = 0) :
    |flux S next C w - flux S next C v| ≤ ∑ y ∈ S, |d y - c y| := by
  let u : ι → ℝ := fun y => max (w y - v y) 0
  let z : ι → ℝ := fun y => max (v y - w y) 0
  have huz : ∀ y ∉ S, u y = 0 := by intro y hy; simp only [u, (hzero y hy).1, (hzero y hy).2, sub_self, max_self]
  have hzz : ∀ y ∉ S, z y = 0 := by intro y hy; simp only [z, (hzero y hy).1, (hzero y hy).2, sub_self, max_self]
  have hu := abs_flux_le_source S next C u (fun y => max (d y - c y) 0) huz
    (fun _ => le_max_right _ _) (positive_part_subsolution S next v w c d hv hw hzero)
  have hz := abs_flux_le_source S next C z (fun y => max (c y - d y) 0) hzz
    (fun _ => le_max_right _ _) (positive_part_subsolution S next w v d c hw hv
      (fun y hy => (hzero y hy).symm))
  have he : (fun y => w y - v y) = (fun y => u y - z y) := by
    funext y
    dsimp only [u, z]
    simpa only [neg_sub] using (FinitePruningNetFlux.positive_parts_sub (w y - v y)).symm
  rw [← flux_sub, he, flux_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add hu hz).trans
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  simpa only [neg_sub] using FinitePruningNetFlux.positive_parts_add (d y - c y)

end CollatzConjecture.SupportedPruningFlux



noncomputable section
namespace CollatzConjecture.CanonicalBellman.System

open Filter Finset
open scoped Topology

variable (S : CanonicalBellman.System)

def clipped (K : ℕ) : CanonicalBellman.System where
  step := S.step
  parents := S.parents
  mem_parents := S.mem_parents
  weight := fun n => if n ≤ K ∧ S.step n ≤ K then S.weight n else 0
  weight_nonneg := by intro n; split_ifs; exact S.weight_nonneg n; exact le_rfl
  weight_le_one := by intro n; split_ifs; exact S.weight_le_one n; norm_num

def clipReward (K : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ := if n ≤ K then c n else 0

def spatialHorizon (K : ℕ) (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, y => max 0 (clipReward K c y +
      ∑ a ∈ S.parents y, (S.clipped K).weight a * spatialHorizon K c m a)

def spatialPotential (K : ℕ) (c : ℕ → ℝ) (y : ℕ) : ℝ :=
  (S.clipped K).limit (S.spatialHorizon K c) y

theorem spatial_iteration (K : ℕ) (c : ℕ → ℝ) :
    (S.clipped K).Iteration (clipReward K c) (S.spatialHorizon K c) := ⟨by intros; rfl, by intros; rfl⟩

theorem clipped_weight_le (K n : ℕ) : (S.clipped K).weight n ≤ S.weight n := by
  change (if n ≤ K ∧ S.step n ≤ K then S.weight n else 0) ≤ S.weight n
  split_ifs
  · exact le_rfl
  · exact S.weight_nonneg n

theorem clipped_weight_mono {K L : ℕ} (hKL : K ≤ L) (n : ℕ) :
    (S.clipped K).weight n ≤ (S.clipped L).weight n := by
  change (if n ≤ K ∧ S.step n ≤ K then S.weight n else 0) ≤ _
  split_ifs with h
  · change S.weight n ≤ if n ≤ L ∧ S.step n ≤ L then S.weight n else 0
    rw [ite_eq_left ⟨h.1.trans hKL, h.2.trans hKL⟩]
  · exact (S.clipped L).weight_nonneg n

theorem clipReward_le {c g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (K n) :
    clipReward K c n ≤ g n := by
  unfold clipReward
  split_ifs
  · exact hc n
  · exact hg n

theorem spatial_horizon_zero_off (K : ℕ) (c : ℕ → ℝ) {y : ℕ} (hy : K < y) (m : ℕ) :
    S.spatialHorizon K c m y = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [spatialHorizon]
    have hs : ∑ a ∈ S.parents y, (S.clipped K).weight a * S.spatialHorizon K c m a = 0 := by
      apply sum_eq_zero
      intro a ha
      have he := (S.mem_parents y a).mp ha
      change (if a ≤ K ∧ S.step a ≤ K then S.weight a else 0) * _ = 0
      rw [ite_eq_right (by rw [he]; omega), zero_mul]
    rw [hs, clipReward, ite_eq_right (by omega), add_zero, max_self]

theorem spatial_potential_zero_off (K : ℕ) (c : ℕ → ℝ) {y : ℕ} (hy : K < y) :
    S.spatialPotential K c y = 0 := by
  unfold spatialPotential limit
  split_ifs
  · have hz : (fun m => S.spatialHorizon K c m y) = fun _ : ℕ => (0 : ℝ) :=
      funext (fun m => S.spatial_horizon_zero_off K c hy m)
    rw [hz]
    simp
  · rfl

theorem spatial_potential_nonneg {c g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hc : ∀ n, c n ≤ g n) (hs : Summable g) (K y : ℕ) :
    0 ≤ S.spatialPotential K c y :=
  limit_nonneg (S.spatial_iteration K c) hg (clipReward_le hg hc K) hs y

theorem spatial_horizon_le {c : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v) (K m y : ℕ) :
    S.spatialHorizon K c m y ≤ v m y := by
  induction m generalizing y with
  | zero => rw [hv.1]; rfl
  | succ m ih =>
    by_cases hy : y ≤ K
    · rw [spatialHorizon, hv.2, clipReward, ite_eq_left hy]
      apply max_le_max le_rfl
      apply add_le_add le_rfl
      apply sum_le_sum
      intro a _
      exact (mul_le_mul_of_nonneg_left (ih a) ((S.clipped K).weight_nonneg a)).trans
        (mul_le_mul_of_nonneg_right (S.clipped_weight_le K a) (iteration_nonneg hv m a))
    · rw [S.spatial_horizon_zero_off K c (by omega) (m + 1)]
      exact iteration_nonneg hv (m + 1) y

theorem spatial_horizon_mono (c : ℕ → ℝ) {K L : ℕ} (hKL : K ≤ L) (m y : ℕ) :
    S.spatialHorizon K c m y ≤ S.spatialHorizon L c m y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    by_cases hy : y ≤ K
    · rw [spatialHorizon, spatialHorizon, clipReward, clipReward,
        ite_eq_left hy, ite_eq_left (hy.trans hKL)]
      apply max_le_max le_rfl
      apply add_le_add le_rfl
      apply sum_le_sum
      intro a _
      exact (mul_le_mul_of_nonneg_left (ih a) ((S.clipped K).weight_nonneg a)).trans
        (mul_le_mul_of_nonneg_right (S.clipped_weight_mono hKL a)
          (iteration_nonneg (S.spatial_iteration L c) m a))
    · rw [S.spatial_horizon_zero_off K c (by omega) (m + 1)]
      exact iteration_nonneg (S.spatial_iteration L c) (m + 1) y

theorem spatial_horizon_tendsto {c g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hc : ∀ n, c n ≤ g n) (hs : Summable g) (K : ℕ) {y : ℕ} (hy : S.Acyclic y) :
    Tendsto (fun m => S.spatialHorizon K c m y) atTop (𝓝 (S.spatialPotential K c y)) :=
  iteration_tendsto (S.spatial_iteration K c) hg (clipReward_le hg hc K) hs hy

theorem spatial_potential_le {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (K y : ℕ) :
    S.spatialPotential K c y ≤ S.limit v y := by
  by_cases hy : S.Acyclic y
  · exact le_of_tendsto_of_tendsto (S.spatial_horizon_tendsto hg hc hs K hy)
      (iteration_tendsto hv hg hc hs hy) (Filter.Eventually.of_forall (S.spatial_horizon_le hv K · y))
  · simp only [spatialPotential, limit, show ¬(S.clipped K).Acyclic y from hy, hy, ite_false, le_refl]

theorem spatial_potential_mono {c g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    Monotone (fun K => S.spatialPotential K c y) := by
  intro K L hKL
  by_cases hy : S.Acyclic y
  · exact le_of_tendsto_of_tendsto (S.spatial_horizon_tendsto hg hc hs K hy)
      (S.spatial_horizon_tendsto hg hc hs L hy)
      (Filter.Eventually.of_forall (fun m => S.spatial_horizon_mono c hKL m y))
  · simp only [spatialPotential, limit, show ¬(S.clipped K).Acyclic y from hy,
      show ¬(S.clipped L).Acyclic y from hy, ite_false, le_refl]

theorem spatial_potential_fixed {c g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hc : ∀ n, c n ≤ g n) (hs : Summable g) {K y : ℕ} (hyK : y ≤ K) (hy : S.Acyclic y) :
    S.spatialPotential K c y = max 0 (c y +
      ∑ a ∈ S.parents y, S.weight a * S.spatialPotential K c a) := by
  have hf := limit_fixed (S.spatial_iteration K c) hg (clipReward_le hg hc K) hs hy
  change S.spatialPotential K c y = max 0 (clipReward K c y +
    ∑ a ∈ S.parents y, (S.clipped K).weight a * S.spatialPotential K c a) at hf
  rw [clipReward, ite_eq_left hyK] at hf
  rw [hf]
  congr 2
  apply sum_congr rfl
  intro a ha
  by_cases haK : a ≤ K
  · change (if a ≤ K ∧ S.step a ≤ K then S.weight a else 0) * _ = _
    rw [ite_eq_left ⟨haK, by rwa [(S.mem_parents y a).mp ha]⟩]
  · rw [S.spatial_potential_zero_off K c (by omega)]
    ring

def spatialSup (c : ℕ → ℝ) (y : ℕ) : ℝ := sSup (Set.range (fun K => S.spatialPotential K c y))

theorem spatial_bdd {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    BddAbove (Set.range (fun K => S.spatialPotential K c y)) :=
  ⟨S.limit v y, by rintro _ ⟨K, rfl⟩; exact S.spatial_potential_le hv hg hc hs K y⟩

theorem spatial_sup_nonneg {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    0 ≤ S.spatialSup c y :=
  (S.spatial_potential_nonneg hg hc hs 0 y).trans
    (le_csSup (S.spatial_bdd hv hg hc hs y) (Set.mem_range_self 0))

theorem spatial_sup_le {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    S.spatialSup c y ≤ S.limit v y := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨K, rfl⟩
  exact S.spatial_potential_le hv hg hc hs K y

theorem spatial_tendsto_sup {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    Tendsto (fun K => S.spatialPotential K c y) atTop (𝓝 (S.spatialSup c y)) := by
  simpa only [spatialSup, sSup_range] using
    tendsto_atTop_ciSup (S.spatial_potential_mono hg hc hs y) (S.spatial_bdd hv hg hc hs y)

theorem spatial_sup_fixed {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    {y : ℕ} (hy : S.Acyclic y) :
    S.spatialSup c y = max 0 (c y + ∑ a ∈ S.parents y, S.weight a * S.spatialSup c a) := by
  have ht := S.spatial_tendsto_sup hv hg hc hs y
  have hr : Tendsto (fun K => max 0 (c y +
      ∑ a ∈ S.parents y, S.weight a * S.spatialPotential K c a)) atTop
      (𝓝 (max 0 (c y + ∑ a ∈ S.parents y, S.weight a * S.spatialSup c a))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.add
      (tendsto_finsetSum _ (fun a _ => tendsto_const_nhds.mul (S.spatial_tendsto_sup hv hg hc hs a))))
  have he : (fun K => max 0 (c y + ∑ a ∈ S.parents y, S.weight a * S.spatialPotential K c a))
      =ᶠ[atTop] (fun K => S.spatialPotential K c y) := by
    filter_upwards [eventually_ge_atTop y] with K hK
    exact (S.spatial_potential_fixed hg hc hs hK hy).symm
  exact tendsto_nhds_unique ht (hr.congr' he)

/-- Finite spatially killed pruning exhausts the full accepted canonical potential. -/
theorem spatial_tendsto {c g : ℕ → ℝ} {v : ℕ → ℕ → ℝ} (hv : S.Iteration c v)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g) (y : ℕ) :
    Tendsto (fun K => S.spatialPotential K c y) atTop (𝓝 (S.limit v y)) := by
  have hlo : S.limit v y ≤ S.spatialSup c y := by
    apply limit_le hv (S.spatial_sup_nonneg hv hg hc hs)
    intro z hz
    have hf := S.spatial_sup_fixed hv hg hc hs hz
    rw [hf]
    exact le_max_right _ _
  have he : S.spatialSup c y = S.limit v y :=
    le_antisymm (S.spatial_sup_le hv hg hc hs y) hlo
  rw [← he]
  exact S.spatial_tendsto_sup hv hg hc hs y

theorem transport_eq_parents (A : Finset ℕ) (v : ℕ → ℝ)
    (hz : ∀ n ∉ A, v n = 0) (y : ℕ) :
    SupportedPruningFlux.transport A S.step v y = ∑ n ∈ S.parents y, v n := by
  symm
  calc
    _ = ∑ n ∈ S.parents y ∩ A, v n := by
      symm
      apply sum_subset inter_subset_left
      intro n hn hnot
      exact hz n (fun hA => hnot (mem_inter.mpr ⟨hn, hA⟩))
    _ = ∑ n ∈ A.filter (fun n => S.step n = y), v n := by
      congr 1
      ext n
      simp only [mem_inter, mem_filter, S.mem_parents, and_comm]
    _ = _ := by rw [sum_filter]; rfl

def pairing (p phi : ℕ → ℝ) (C : Finset ℕ) : ℝ :=
  ∑ y ∈ C, p y * (phi y - ∑ n ∈ S.parents y, S.weight n * phi n)

theorem weighted_transport (p phi : ℕ → ℝ)
    (hp : ∀ n, p n = S.weight n * p (S.step n)) (K : ℕ)
    (hz : ∀ n, K < n → phi n = 0) (y : ℕ) :
    SupportedPruningFlux.transport (range (K+1)) S.step (fun n => p n * phi n) y =
      p y * ∑ n ∈ S.parents y, S.weight n * phi n := by
  rw [S.transport_eq_parents _ _ (by
    intro n hn
    have hh : K + 1 ≤ n := by simpa only [mem_range, not_lt] using hn
    rw [hz n (by omega)]
    ring)]
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [hp n, (S.mem_parents y n).mp hn]
  ring

theorem spatial_weighted_fixed {c g p : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    (hp0 : ∀ n, 0 ≤ p n) (hp : ∀ n, p n = S.weight n * p (S.step n))
    (hactive : ∀ n, 0 < p n → S.Acyclic n) (K : ℕ) {y : ℕ} (hy : y ∈ range (K+1)) :
    p y * S.spatialPotential K c y = max 0 (p y * c y +
      SupportedPruningFlux.transport (range (K+1)) S.step
        (fun n => p n * S.spatialPotential K c n) y) := by
  rw [S.weighted_transport p _ hp K (fun n hn => S.spatial_potential_zero_off K c hn)]
  by_cases hpy : p y = 0
  · simp only [hpy, zero_mul, add_zero, max_self]
  · have hyA := hactive y (lt_of_le_of_ne (hp0 y) (Ne.symm hpy))
    have hyK : y ≤ K := by have hh := mem_range.mp hy; omega
    rw [S.spatial_potential_fixed hg hc hs hyK hyA]
    rw [mul_max_of_nonneg _ _ (hp0 y), mul_zero, mul_add]

theorem pairing_eq_supported_flux (p phi : ℕ → ℝ)
    (hp : ∀ n, p n = S.weight n * p (S.step n)) (K : ℕ)
    (hz : ∀ n, K < n → phi n = 0) (C : Finset ℕ) :
    S.pairing p phi C = SupportedPruningFlux.flux (range (K+1)) S.step C (fun n => p n * phi n) := by
  unfold pairing SupportedPruningFlux.flux
  apply sum_congr rfl
  intro y _
  rw [S.weighted_transport p phi hp K hz]
  ring

theorem spatial_pairing_lipschitz {c d g p h : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hd : ∀ n, d n ≤ g n) (hs : Summable g)
    (hp0 : ∀ n, 0 ≤ p n) (hp : ∀ n, p n = S.weight n * p (S.step n))
    (hactive : ∀ n, 0 < p n → S.Acyclic n)
    (hh0 : ∀ n, 0 ≤ h n) (hhs : Summable h) (hchange : ∀ n, |p n * (c n - d n)| ≤ h n)
    (K : ℕ) (C : Finset ℕ) :
    |S.pairing p (S.spatialPotential K c) C - S.pairing p (S.spatialPotential K d) C| ≤ ∑' n, h n := by
  rw [S.pairing_eq_supported_flux p _ hp K (fun n hn => S.spatial_potential_zero_off K c hn),
    S.pairing_eq_supported_flux p _ hp K (fun n hn => S.spatial_potential_zero_off K d hn)]
  have hz (n : ℕ) (hn : n ∉ range (K+1)) :
      p n * S.spatialPotential K d n = 0 ∧ p n * S.spatialPotential K c n = 0 := by
    have hnK : K < n := by have hnn := not_lt.mp (fun h => hn (mem_range.mpr h)); omega
    rw [S.spatial_potential_zero_off K c hnK, S.spatial_potential_zero_off K d hnK]
    simp
  have hb := SupportedPruningFlux.flux_lipschitz (range (K+1)) S.step C
    (fun n => p n * S.spatialPotential K d n) (fun n => p n * S.spatialPotential K c n)
    (fun n => p n * d n) (fun n => p n * c n)
    (fun y hy => S.spatial_weighted_fixed hg hd hs hp0 hp hactive K hy)
    (fun y hy => S.spatial_weighted_fixed hg hc hs hp0 hp hactive K hy) hz
  apply hb.trans
  calc
    _ ≤ ∑ n ∈ range (K+1), h n := by
      apply sum_le_sum
      intro n _
      simpa only [← mul_sub] using hchange n
    _ ≤ ∑' n, h n := Summable.sum_le_tsum _ (fun n _ => hh0 n) hhs

theorem spatial_pairing_tendsto {c g p : ℕ → ℝ} {v : ℕ → ℕ → ℝ}
    (hv : S.Iteration c v) (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hs : Summable g)
    (C : Finset ℕ) :
    Tendsto (fun K => S.pairing p (S.spatialPotential K c) C) atTop
      (𝓝 (S.pairing p (S.limit v) C)) := by
  apply tendsto_finsetSum
  intro y _
  apply tendsto_const_nhds.mul
  apply (S.spatial_tendsto hv hg hc hs y).sub
  apply tendsto_finsetSum
  intro a _
  exact tendsto_const_nhds.mul (S.spatial_tendsto hv hg hc hs a)

/-- Uniform net-flux stability for the full countable pruning potential.
Every spatial approximation and source budget has been derived; no crossing
or time-horizon count occurs in this bound. -/
theorem full_pairing_lipschitz {c d g p h : ℕ → ℝ} {v w : ℕ → ℕ → ℝ}
    (hv : S.Iteration c v) (hw : S.Iteration d w)
    (hg : ∀ n, 0 ≤ g n) (hc : ∀ n, c n ≤ g n) (hd : ∀ n, d n ≤ g n) (hs : Summable g)
    (hp0 : ∀ n, 0 ≤ p n) (hp : ∀ n, p n = S.weight n * p (S.step n))
    (hactive : ∀ n, 0 < p n → S.Acyclic n)
    (hh0 : ∀ n, 0 ≤ h n) (hhs : Summable h) (hchange : ∀ n, |p n * (c n - d n)| ≤ h n)
    (C : Finset ℕ) :
    |S.pairing p (S.limit v) C - S.pairing p (S.limit w) C| ≤ ∑' n, h n := by
  have ht := ((S.spatial_pairing_tendsto hv hg hc hs C (p := p)).sub
    (S.spatial_pairing_tendsto hw hg hd hs C (p := p))).abs
  exact le_of_tendsto ht (Filter.Eventually.of_forall
    (fun K => S.spatial_pairing_lipschitz hg hc hd hs hp0 hp hactive hh0 hhs hchange K C))

end CollatzConjecture.CanonicalBellman.System


noncomputable section
namespace CollatzConjecture.UniformNetSourceTruncation

open Filter Finset CanonicalPruning
open Routes.CanonicalPruningFlux
open scoped Topology

def netFlux (p phi : ℕ → ℝ) (R : ℕ) : ℝ :=
  shortcutDualOutwardFlux p phi R - shortcutDualInwardFlux p phi R

def positiveProfile (p : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else p n

theorem positive_profile_bounds {p : ℕ → ℝ} (hp : Profile p) (n : ℕ) :
    0 ≤ positiveProfile p n ∧ positiveProfile p n ≤ 1 := by
  unfold positiveProfile
  split_ifs
  · norm_num
  · exact hp.1 n

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  by_cases he : Even n
  · have hh := Nat.even_iff.mp he
    rw [shortcutStep, ite_eq_left he]
    omega
  · rw [shortcutStep, ite_eq_right he]
    omega

theorem positive_profile_stationary {p : ℕ → ℝ} (hp : Profile p) (n : ℕ) :
    positiveProfile p n = shortcutSurvival 1 n * positiveProfile p (shortcutStep n) := by
  by_cases hn : n = 0
  · subst n
    norm_num [positiveProfile, shortcutStep]
  · have ht := (shortcut_pos (Nat.pos_of_ne_zero hn)).ne'
    simpa only [positiveProfile, ite_eq_right hn, ite_eq_right ht] using hp.2 n

theorem positive_profile_acyclic {p : ℕ → ℝ} (hp : Profile p) (n : ℕ)
    (hn : 0 < positiveProfile p n) : system.Acyclic n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp [positiveProfile] at hn
  exact positive_profile_nonperiodic hp (Nat.pos_of_ne_zero hn0)
    (by simpa only [positiveProfile, ite_eq_right hn0] using hn)

theorem netFlux_positive_profile (p phi : ℕ → ℝ) (R : ℕ) :
    netFlux (positiveProfile p) phi R = netFlux p phi R := by
  unfold netFlux shortcutDualOutwardFlux shortcutDualInwardFlux
  congr 1
  · apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have hh := (mem_Icc.mp (mem_filter.mp hn).1).1; omega
    rw [positiveProfile, ite_eq_right hn0]
  · apply sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega
    rw [positiveProfile, ite_eq_right hn0]

theorem pairing_eq_netFlux (p phi : ℕ → ℝ)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (R : ℕ) :
    system.pairing p phi (Icc 1 R) = netFlux p phi R := by
  change (∑ n ∈ Icc 1 R, p n *
    (phi n - ∑ a ∈ parents n, shortcutSurvival 1 a * phi a)) = _
  simp_rw [adjoint_sum]
  exact shortcutDualAdjoint_boundary hp R

theorem highReward_summable (Q : ℕ) : Summable (highReward Q) := by
  apply Summable.of_nonneg_of_le (highReward_nonneg Q) _ sourceWeight_summable
  intro n
  unfold highReward
  split_ifs
  · exact le_rfl
  · exact sourceWeight_nonneg n

theorem highReward_tsum_le {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑' n, highReward Q n) ≤ 3 * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
  apply le_of_tendsto (highReward_summable Q).hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro M
  have htail := ShallowWordTail.finite_tail_real_le ((range M).filter (fun n => Q < n))
    (by exact_mod_cast hQ : (1 : ℝ) ≤ Q)
    (by intro n hn; have hh := (mem_filter.mp hn).2; exact_mod_cast hh.le)
  simpa only [sum_filter, highReward, sourceWeight] using htail

/-- All depths and arbitrary recrossings are included. The estimate is uniform
in the actual height cutoff R and counts each ORIGINAL source once. -/
theorem source_tail {p : ℕ → ℝ} (hp : Profile p) (R Q : ℕ) (hQ : 1 ≤ Q) :
    |netFlux p (potential none) R - netFlux p (potential (some Q)) R| ≤
      3 * (Q : ℝ) ^ (-1 / 2 : ℝ) := by
  have hchange (n : ℕ) :
      |positiveProfile p n * (reward none n - reward (some Q) n)| ≤ highReward Q n := by
    rw [abs_mul, abs_of_nonneg (positive_profile_bounds hp n).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (positive_profile_bounds hp n).2).trans
      (reward_difference Q n)
  have hb := system.full_pairing_lipschitz (horizon_iteration none) (horizon_iteration (some Q))
    sourceWeight_nonneg (reward_le none) (reward_le (some Q)) sourceWeight_summable
    (fun n => (positive_profile_bounds hp n).1) (positive_profile_stationary hp)
    (positive_profile_acyclic hp) (highReward_nonneg Q) (highReward_summable Q) hchange (Icc 1 R)
  change |system.pairing (positiveProfile p) (potential none) (Icc 1 R) -
    system.pairing (positiveProfile p) (potential (some Q)) (Icc 1 R)| ≤ _ at hb
  rw [pairing_eq_netFlux _ _ (positive_profile_stationary hp),
    pairing_eq_netFlux _ _ (positive_profile_stationary hp),
    netFlux_positive_profile, netFlux_positive_profile] at hb
  exact hb.trans (highReward_tsum_le hQ)

def SmallCutoffFlux (Q : ℕ → ℕ) : Prop :=
  ∀ p : ℕ → ℝ, Profile p → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ b : ℕ in atTop, netFlux p (potential (some (Q b))) (2 ^ b) ≤ ε

theorem netFlux_zero {p : ℕ → ℝ} (hz : ∀ n, 0 < n → p n = 0)
    (phi : ℕ → ℝ) (R : ℕ) : netFlux p phi R = 0 := by
  unfold netFlux shortcutDualOutwardFlux shortcutDualInwardFlux
  have ho : ∑ n ∈ (Icc 1 R).filter (fun n => R < shortcutStep n), p n * phi n = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [hz n (mem_Icc.mp (mem_filter.mp hn).1).1, zero_mul]
  have hi : ∑ n ∈ (Ioc R (2*R)).filter (fun n => shortcutStep n ≤ R), p n * phi n = 0 := by
    apply sum_eq_zero
    intro n hn
    have hn0 : 0 < n := by have hh := (mem_Ioc.mp (mem_filter.mp hn).1).1; omega
    rw [hz n hn0, zero_mul]
  rw [ho, hi, sub_self]

theorem source_error_tendsto (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) :
    Tendsto (fun b => 3 * (Q b : ℝ) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  simpa only [mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (ht.comp (tendsto_natCast_atTop_atTop.comp hQ))

/-- ANY diverging source cutoff gives the exact central criterion; it need
not dominate the boundary height or any orbit clock. -/
theorem arbitrary_cutoff (Q : ℕ → ℕ) (hQ : Tendsto Q atTop atTop) :
    NoDivergentOrbit ↔ SmallCutoffFlux Q := by
  constructor
  · intro h p hp ε hε
    have hz := noDivergentOrbit_iff_stationaryProfiles_vanish.mp h p hp.1 hp.2
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro b
    rw [netFlux_zero hz]
    exact hε.le
  · intro h
    apply noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos.mpr
    intro p hbound hstep
    have hp : Profile p := ⟨hbound, hstep⟩
    have ht := (tendsto_shortcutDualReward_sum hbound (by norm_num : (1:ℝ)<3/2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
    by_contra! hpos
    have hε : 0 < stationaryDirichletContrast p (3/2) / 3 := by positivity
    have he : ∀ᶠ b : ℕ in atTop,
        3 * (Q b : ℝ) ^ (-1 / 2 : ℝ) < stationaryDirichletContrast p (3/2) / 3 :=
      (tendsto_order.mp (source_error_tendsto Q hQ)).2 _ hε
    have hq : ∀ᶠ b : ℕ in atTop, 1 ≤ Q b := hQ.eventually (eventually_ge_atTop 1)
    have hfreq := ((h p hp _ hε).and_eventually he).and_eventually hq
    have hle := le_of_tendsto_of_frequently ht (hfreq.mono (by
      intro b hb
      have hf := shortcutDualReward_sum_le_netFlux (fun n => (hp.1 n).1) hp.2
        (fun n hn hpn => potential_dual hp hn hpn) (2 ^ b)
      have hd := le_abs_self (netFlux p (potential none) (2 ^ b) -
        netFlux p (potential (some (Q b))) (2 ^ b))
      have hs := source_tail hp (2 ^ b) (Q b) hb.2
      change (∑ n ∈ Icc 1 (2 ^ b), p n * shortcutDualReward (3/2) n) ≤
        2 * (stationaryDirichletContrast p (3/2) / 3)
      change (∑ n ∈ Icc 1 (2 ^ b), p n * shortcutDualReward (3/2) n) ≤
        netFlux p (potential none) (2 ^ b) at hf
      linarith [hb.1.1, hb.1.2]))
    linarith

theorem logarithmic_cutoff :
    NoDivergentOrbit ↔ SmallCutoffFlux (fun b => b + 1) :=
  arbitrary_cutoff (fun b => b + 1) (tendsto_add_atTop_nat 1)

end CollatzConjecture.UniformNetSourceTruncation
