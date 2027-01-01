import Collatz.Community.Ledger.OddEndpointTest
import Collatz.Community.Ledger.OddFirstHitCover

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Counting the two obstructions in adjacent intervals

This is the ordinary-map part of n-a6b4154d5a. Let f(x) denote the
natural density of positive starts ever visiting x, including time
zero. At threshold t and height K count

* odd x at most K with 3*x+1 > K and f(x) > t
* minus even x in (K,2*K] with f(x) > t
* plus twice the count, through K except 4, with parent mass minus
  own mass strictly above t. Include all parents even above K.

surtout_integral gives targetExcess K f by integration against 2t dt
for each K >= 4. For fixed t > 0, surtout_eventual proves that the
integer stabilizes. SurtoutTails and surtout_representative describe
the disjoint unbounded orbits counted once. The additional incoming
rows contribute twice. The components can be read separately by
surtout_zero. Finally surtout_test permits unrelated cofinal sequences
of heights at arbitrarily small positive thresholds. No assertion
that these upper bounds hold.

Uses the uniform visit input of RelativeCommonOrbit via OddFirstHitCover,
the local parent and entrance identities of CappedParentBalance,
OddThresholdGain and OddEndpointTest, and the positive odd unit floor
of MovingOddLevels.
-/

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- The two sides of the height cut under the ordinary map. -/
def surtoutOut (K : ℕ) :=
  (range (K+1)).filter fun x => K < collatzStep x

def surtoutIn (K : ℕ) :=
  (range (2*K+1)).filter fun x => K < x ∧ collatzStep x ≤ K

theorem surtout_odd : x ∈ surtoutOut K ↔ x ≤ K ∧ Odd x ∧ K < 3*x+1 := by
  simp only [surtoutOut,mem_filter,mem_range,collatzStep,Nat.even_iff,Nat.odd_iff]
  split <;> omega

theorem surtout_even : x ∈ surtoutIn K ↔ K < x ∧ x ≤ 2*K ∧ Even x := by
  simp only [surtoutIn,mem_filter,mem_range,collatzStep,Nat.even_iff]
  split <;> omega

lemma surtout_below (x : ℕ) : x ≤ 2*collatzStep x := by
  simp only [collatzStep,Nat.even_iff]
  split <;> omega

lemma surtout_parents (K : ℕ) (f : ℕ → ℝ) :
    ∑ z ∈ range (K+1), ∑ x ∈ parents (2*z) z, f x =
      ∑ x ∈ range (2*K+1) with collatzStep x ≤ K, f x := by
  let A := (range (2*K+1)).filter fun x => collatzStep x ≤ K
  have s (z : ℕ) (m : z ∈ range (K+1)) :
      parents (2*z) z = A.filter fun x => collatzStep x = z := by
    ext x
    simp only [A,loom_par,mem_filter,mem_range]
    have := surtout_below x
    rw [mem_range] at m
    omega
  have w : ∀ i ∈ A, collatzStep i ∈ range (K+1) := by
    intro i p
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp p).2)
  rw [← sum_fiberwise_of_maps_to w f]
  exact sum_congr rfl fun z m => by rw [s z m]

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Interior edges cancel for arbitrary real data. -/
theorem surtout_flux (K : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ surtoutOut K, f x) - ∑ x ∈ surtoutIn K, f x =
      ∑ z ∈ range (K+1), (f z - ∑ x ∈ parents (2*z) z, f x) := by
  let A := (range (2*K+1)).filter fun x => collatzStep x ≤ K
  have b : (A.filter fun x => K < x) = surtoutIn K := by
    ext x
    simp only [A,surtoutIn,mem_filter]
    tauto
  have i : (A.filter fun x => ¬ K < x) =
      (range (K+1)).filter fun x => ¬ K < collatzStep x := by
    ext x
    simp only [A,mem_filter,mem_range]
    omega
  have p := sum_filter_add_sum_filter_not A (fun x => K < x) f
  rw [b,i] at p
  have q := sum_filter_add_sum_filter_not (range (K+1)) (fun x => K < collatzStep x) f
  rw [sum_sub_distrib,surtout_parents]
  change _ = _ - ∑ x ∈ A, f x
  rw [← p,← q]
  unfold surtoutOut
  ring

/-- This quantity uses the parent values only. -/
noncomputable def surtoutExtra (f : ℕ → ℝ) (z : ℕ) :=
  (∑ x ∈ parents (2*z) z, f x) - f z

lemma surtout_extra (p : DensityList f) (z : ℕ) :
    0 ≤ surtoutExtra f z ∧ surtoutExtra f z ≤ 1 := by
  rw [surtoutExtra,warp_fees p]
  exact ⟨loom_fee_nn p z,felt_one p z⟩

theorem surtout_squares (p : DensityList f) (h : 4 ≤ K) :
    (∑ x ∈ surtoutOut K, f x ^ 2) - (∑ x ∈ surtoutIn K, f x ^ 2) +
      2 * (∑ z ∈ (range (K+1)).erase 4, surtoutExtra f z ^ 2) = targetExcess K f := by
  have m : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  have s (z : ℕ) : targetBalance f z + 2 * surtoutExtra f z ^ 2 = |targetBalance f z| := by
    rw [surtoutExtra,warp_fees p,← felt_balance p]
    ring
  have d : targetBalance f 4 = -(f 8 ^ 2) := by
    rw [felt_cycle p (by exact ⟨3,by decide,by decide⟩),felt_four]
  rw [surtout_flux K (fun x => f x ^ 2)]
  change (∑ z ∈ range (K+1), targetBalance f z) + _ = _
  rw [← sum_erase_add _ _ m,d,add_right_comm,Finset.mul_sum,← sum_add_distrib]
  simp only [s, targetExcess, sub_eq_add_neg]

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


open MeasureTheory

noncomputable def surtoutAt (a t : ℝ) := 2*t * flag (t < a)

lemma surtout_at (a : ℝ) :
    surtoutAt a = (Set.Iio a).indicator (fun t : ℝ => 2*t) := by
  ext t
  by_cases h : t < a
  · rw [surtoutAt,flag_yes h,Set.indicator_of_mem (Set.mem_Iio.mpr h),mul_one]
  rw [surtoutAt,flag_no h,Set.indicator_of_notMem (show t ∉ Set.Iio a from h),mul_zero]

lemma surtout_good (a : ℝ) : IntervalIntegrable (surtoutAt a) MeasureTheory.volume 0 1 := by
  rw [surtout_at,intervalIntegrable_iff]
  have h : Continuous (fun t : ℝ => 2*t) := by fun_prop
  exact (intervalIntegrable_iff.mp (h.intervalIntegrable 0 1)).indicator measurableSet_Iio

lemma surtout_term (a : ℝ) (h : 0 ≤ a) (l : a ≤ 1) :
    (∫ t in (0:ℝ)..1, surtoutAt a t) = a^2 := by
  have v : Set.Ioc (0:ℝ) 1 ∩ Set.Iio a = Set.Ioo 0 a := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Iio,Set.mem_Ioo]
    exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.le.trans l⟩,p.2⟩⟩
  rw [surtout_at,intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator measurableSet_Iio,
    v,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const_mul,integral_id]
  ring

/-- Count a strict superlevel, as a real-valued integer. -/
noncomputable def surtoutCount (S : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  ∑ x ∈ S, flag (t < f x)

theorem surtout_count (S : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) :
    surtoutCount S f t = ((S.filter fun x => t < f x).card:ℝ) := by
  simp [surtoutCount,flag]

lemma surtout_expand (S : Finset ℕ) (f : ℕ → ℝ) :
    (fun t => 2*t*surtoutCount S f t) = ∑ x ∈ S, surtoutAt (f x) := by
  ext t
  simp only [surtoutCount,Finset.mul_sum,Finset.sum_apply,surtoutAt]

lemma surtout_weight (S : Finset ℕ) (f : ℕ → ℝ) :
    IntervalIntegrable (fun t => 2*t*surtoutCount S f t) MeasureTheory.volume 0 1 := by
  rw [surtout_expand]
  exact IntervalIntegrable.sum S (fun x _ => surtout_good _)

lemma surtout_total (S : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (∫ t in (0:ℝ)..1, 2*t*surtoutCount S f t) = ∑ x ∈ S, f x ^ 2 := by
  simp only [surtoutCount,Finset.mul_sum]
  change (∫ t in (0:ℝ)..1, ∑ x ∈ S, surtoutAt (f x) t) = _
  rw [intervalIntegral.integral_finsetSum (fun x _ => surtout_good (f x))]
  exact sum_congr rfl fun x _ => surtout_term _ (h x).1 (h x).2

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Odd exits minus even entries plus twice the additional incoming
counts above the same threshold, with the home gate removed. -/
noncomputable def surtoutIndex (K : ℕ) (f : ℕ → ℝ) (t : ℝ) :=
  surtoutCount (surtoutOut K) f t - surtoutCount (surtoutIn K) f t +
    2 * surtoutCount ((range (K+1)).erase 4) (surtoutExtra f) t

theorem surtout_reading (K : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    surtoutIndex K f t =
      (((surtoutOut K).filter (fun x => t < f x)).card:ℝ) -
        (((surtoutIn K).filter (fun x => t < f x)).card:ℝ) +
      2 * ((((range (K+1)).erase 4).filter (fun z =>
        t < (∑ x ∈ parents (2*z) z, f x) - f z)).card:ℝ) := by
  simp only [surtoutIndex,surtout_count,surtoutExtra]
  congr 4

theorem surtout_integrable (K : ℕ) (f : ℕ → ℝ) :
    IntervalIntegrable (fun t => 2*t*surtoutIndex K f t) MeasureTheory.volume 0 1 := by
  simp only [surtoutIndex,mul_add,mul_sub,mul_left_comm (2*_ : ℝ) 2]
  exact ((surtout_weight _ _).sub (surtout_weight _ _)).add
    ((surtout_weight _ _).const_mul 2)

/-- The weighted integral at every cutoff is the full signed test. -/
theorem surtout_integral (p : DensityList f) (h : 4 ≤ K) :
    (∫ t in (0:ℝ)..1, 2*t*surtoutIndex K f t) = targetExcess K f := by
  have u (i : ℕ) := And.intro (visit_nonneg p i) (loom_one p i)
  simp only [surtoutIndex,mul_add,mul_sub,mul_left_comm (2*_ : ℝ) 2]
  rw [intervalIntegral.integral_add ((surtout_weight _ _).sub (surtout_weight _ _))
        ((surtout_weight _ _).const_mul 2),
      intervalIntegral.integral_sub (surtout_weight _ _) (surtout_weight _ _),
      intervalIntegral.integral_const_mul,
      surtout_total _ _ u,surtout_total _ _ u,surtout_total _ _ (surtout_extra p),
      surtout_squares p h]

theorem surtout_sign (p : DensityList f) :
    (∀ K : ℕ, 4 ≤ K → (∫ t in (0:ℝ)..1, 2*t*surtoutIndex K f t) ≤ 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [← target_test p]
  constructor
  · intro h K
    have e := h (max 4 K) (le_max_left ..)
    rw [surtout_integral p (le_max_left ..)] at e
    exact sub_nonpos.mp ((excess_mono_list f (le_max_right 4 K)).trans e)
  intro h K k
  rw [surtout_integral p k]
  exact sub_nonpos.mpr (h K)

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- A single unbounded path contributes one source and no other
local imbalance. The test is membership, with no visit multiplicity. -/
lemma surtout_ray (h : ¬Bounded a) (z : ℕ) :
    flag (reachesTarget z a) -
      (∑ x ∈ parents (2*z) z, flag (reachesTarget x a)) = flag (z = a) := by
  by_cases q : z = a
  · subst z
    have e : ∑ x ∈ parents (2*a) a, flag (reachesTarget x a) = 0 := by
      apply sum_eq_zero
      intro x m
      apply flag_no
      rintro ⟨j,rfl⟩
      exact h (Cyclic.bounded ⟨j+1,by omega,by
        rw [Function.iterate_succ_apply',loom_par.mp m]⟩)
    rw [e,sub_zero,flag_yes rfl,flag_yes (show reachesTarget a a from ⟨0,rfl⟩)]
  rw [flag_no q,sub_eq_zero]
  by_cases r : reachesTarget z a
  · have c : ¬Cyclic z := fun v => h ((ancestor_bounded r).mpr v.bounded)
    obtain ⟨j,d⟩ := r
    cases j with
    | zero => exact (q d.symm).elim
    | succ j =>
      have d' : reachesTarget z a := ⟨j+1,d⟩
      rw [Function.iterate_succ_apply'] at d
      have m := loom_par.mpr d
      have k : reachesTarget (collatzStep^[j] a) a := ⟨j,rfl⟩
      rw [sum_eq_single_of_mem _ m,flag_yes d',flag_yes k]
      intro x b e
      exact flag_no fun r => visit_exclusive c e (loom_par.mp b) d r k
  rw [flag_no r]
  symm
  exact sum_eq_zero fun x m => flag_no fun e => r (follows e ⟨1,loom_par.mp m⟩)

theorem surtout_unit (h : ¬Bounded a) (e : a ≤ K) :
    (∑ x ∈ surtoutOut K, flag (reachesTarget x a)) -
    (∑ x ∈ surtoutIn K, flag (reachesTarget x a)) = 1 := by
  rw [surtout_flux K (fun x => flag (reachesTarget x a))]
  simp only [surtout_ray h]
  rw [sum_eq_single_of_mem a (mem_range.mpr (by omega)),flag_yes rfl]
  exact fun _ _ d => flag_no d

lemma surtout_suffix (g : reachesTarget y x) :
    ∀ᶠ z : ℕ in atTop, reachesTarget z x → reachesTarget z y := by
  obtain ⟨j,rfl⟩ := g
  have b : ∀ᶠ z : ℕ in atTop, ∀ i ∈ range j, collatzStep^[i] x < z :=
    (Finset.eventually_all _).mpr fun i _ => eventually_gt_atTop _
  filter_upwards [b] with z h
  rintro ⟨i,rfl⟩
  have l : j ≤ i := le_of_not_gt fun t => (h i (mem_range.mpr t)).false
  exact ⟨i-j,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]⟩

def SurtoutFrom (S : Finset ℕ) (z : ℕ) := ∃ x ∈ S, reachesTarget z x

lemma surtout_insert (a z : ℕ) (S : Finset ℕ) :
    SurtoutFrom (insert a S) z ↔ reachesTarget z a ∨ SurtoutFrom S z := by
  simp [SurtoutFrom]

lemma surtout_forward (h : SurtoutFrom S y) (r : reachesTarget z y) : SurtoutFrom S z := by
  obtain ⟨x,m,k⟩ := h
  exact ⟨x,m,follows k r⟩

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- Take the first crossing on each of finitely many covering
orbits. All superlevel vertices are covered, wherever they occur. -/
theorem surtout_cover (p : DensityList f) (e : 0 < ε) :
    ∃ S : Finset ℕ, ∀ z, ε < f z ↔ SurtoutFrom S z := by
  obtain ⟨M,h⟩ := hem_many p e
  let L (x : ℕ) := ∃ i : ℕ, ε < f (collatzStep^[i] x)
  let a (x : ℕ) := if g : L x then collatzStep^[Nat.find g] x else 0
  refine ⟨((Icc 1 M).filter L).image a,fun z => ?_⟩
  constructor
  · intro l
    obtain ⟨x,m,i,q⟩ := h z l
    subst z
    have g : L x := ⟨i,l⟩
    refine ⟨a x,mem_image.mpr ⟨x,mem_filter.mpr ⟨m,g⟩,rfl⟩,i-Nat.find g,?_⟩
    unfold a
    rw [dite_eq_left g,← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.find_min' g l)]
  rintro ⟨y,m,r⟩
  obtain ⟨x,w,rfl⟩ := mem_image.mp m
  have g : L x := (mem_filter.mp w).2
  apply lt_of_lt_of_le _ (visit_along p r)
  unfold a
  rw [dite_eq_left g]
  exact Nat.find_spec g

/-- A finite family of paths has, above a finite height, a disjoint
representation by one escaping path from each surviving class. -/
def SurtoutTails (S A : Finset ℕ) : Prop :=
  A ⊆ S ∧ (∀ a ∈ A, ¬Bounded a) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ z, reachesTarget z a → reachesTarget z b → a=b) ∧
  ∀ᶠ z : ℕ in atTop, flag (SurtoutFrom S z) = ∑ a ∈ A, flag (reachesTarget z a)

lemma surtout_old (a : ℕ) (g : SurtoutTails S A)
    (h : ∀ᶠ z : ℕ in atTop, reachesTarget z a → SurtoutFrom S z) :
    SurtoutTails (insert a S) A := by
  refine ⟨g.1.trans (subset_insert ..),g.2.1,g.2.2.1,?_⟩
  filter_upwards [h,g.2.2.2] with z d r
  rw [← r,propext (surtout_insert a z S),or_iff_right_of_imp d]

lemma surtout_new (a : ℕ) (g : SurtoutTails S A) (v : ¬Bounded a)
    (h : ¬∃ z, reachesTarget z a ∧ SurtoutFrom S z) :
    SurtoutTails (insert a S) (insert a A) := by
  have b : a ∉ A := fun m => h ⟨a,⟨0,rfl⟩,a,g.1 m,0,rfl⟩
  refine ⟨insert_subset_insert a g.1,?_,?_,?_⟩
  · simpa only [forall_mem_insert] using And.intro v g.2.1
  · intro x l y k z r t
    rcases mem_insert.mp l with rfl|u <;> rcases mem_insert.mp k with rfl|w
    · rfl
    · exact (h ⟨z,r,_,g.1 w,t⟩).elim
    · exact (h ⟨z,t,_,g.1 u,r⟩).elim
    exact g.2.2.1 _ u _ w _ r t
  filter_upwards [g.2.2.2] with z d
  rw [sum_insert b,← d,propext (surtout_insert a z S)]
  by_cases r : reachesTarget z a
  · have u : ¬SurtoutFrom S z := fun w => h ⟨z,r,w⟩
    rw [flag_yes r,flag_no u,flag_yes (Or.inl r),add_zero]
  rw [flag_no r,zero_add,or_iff_right r]

theorem surtout_tails (S : Finset ℕ) : ∃ A, SurtoutTails S A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp [SurtoutTails,SurtoutFrom,flag]⟩
  | @insert a S _ ih =>
    obtain ⟨A,u⟩ := ih
    by_cases v : Bounded a
    · obtain ⟨H,d⟩ := v
      refine ⟨A,surtout_old a u ?_⟩
      filter_upwards [eventually_gt_atTop H] with z l
      rintro ⟨i,rfl⟩
      exact (l.not_ge (d _)).elim
    by_cases h : ∃ z, reachesTarget z a ∧ SurtoutFrom S z
    · obtain ⟨z,r,k⟩ := h
      refine ⟨A,surtout_old a u ?_⟩
      filter_upwards [surtout_suffix r] with y m e
      exact surtout_forward k (m e)
    exact ⟨insert a A,surtout_new a u v h⟩

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- For the fixed visit threshold, all sufficiently high cuts measure
one representative of each unbounded component above it. -/
theorem surtout_stable (p : DensityList f) (e : 0 < ε) :
    ∃ S A, (∀ z, ε < f z ↔ SurtoutFrom S z) ∧ SurtoutTails S A ∧
      ∀ᶠ K : ℕ in atTop,
        surtoutCount (surtoutOut K) f ε - surtoutCount (surtoutIn K) f ε = (A.card:ℝ) := by
  obtain ⟨S,h⟩ := surtout_cover p e
  obtain ⟨A,u⟩ := surtout_tails S
  refine ⟨S,A,h,u,?_⟩
  obtain ⟨H,d⟩ := eventually_atTop.mp u.2.2.2
  have b : ∀ᶠ K : ℕ in atTop, ∀ a ∈ A, a ≤ K :=
    (Finset.eventually_all _).mpr fun a _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (3*H+1),b] with K l c
  have w (B : Finset ℕ) (g : ∀ z ∈ B, H ≤ z) :
      surtoutCount B f ε = ∑ a ∈ A, ∑ z ∈ B, flag (reachesTarget z a) := by
    rw [surtoutCount,sum_comm (s:=A)]
    apply sum_congr rfl
    intro z m
    rw [h,d z (g _ m)]
  have out : ∀ z ∈ surtoutOut K, H ≤ z := by
    intro z m
    have := (surtout_odd.mp m).2.2
    omega
  have inn : ∀ z ∈ surtoutIn K, H ≤ z := by
    intro z m
    have := (surtout_even.mp m).1
    omega
  rw [w _ out,w _ inn,← sum_sub_distrib,
      sum_congr rfl (fun a m => surtout_unit (u.2.1 a m) (c a m))]
  simp

/-- The selected representatives actually cover every unbounded
component containing a site above the threshold. -/
theorem surtout_representative (h : ∀ z, ε < f z ↔ SurtoutFrom S z)
    (u : SurtoutTails S A) (q : ε < f x) (v : ¬Bounded x) :
    ∃ a ∈ A, ∃ z, reachesTarget z x ∧ reachesTarget z a := by
  obtain ⟨H,d⟩ := eventually_atTop.mp u.2.2.2
  have n : ¬Stays H x := fun w => v ⟨H,w⟩
  unfold Stays at n
  push Not at n
  obtain ⟨i,m⟩ := n
  let z := collatzStep^[i] x
  have r : reachesTarget z x := ⟨i,rfl⟩
  have b := d z m.le
  rw [flag_yes (surtout_forward ((h x).mp q) r)] at b
  by_contra! w
  rw [sum_eq_zero (fun a l => flag_no (w a l z r))] at b
  exact one_ne_zero b

lemma surtout_member (h : ∀ z, ε < f z ↔ SurtoutFrom S z)
    (u : SurtoutTails S A) (m : a ∈ A) : ε < f a ∧ ¬Bounded a :=
  ⟨(h a).mpr ⟨a,u.1 m,0,rfl⟩,u.2.1 a m⟩

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


lemma surtout_gate (p : DensityList f) (z : ℕ) (g : z ≠ 4) :
    surtoutExtra f z = feltGate f z := by
  rw [surtoutExtra,warp_fees p,feltGate,ite_eq_right g]

theorem surtout_gates (p : DensityList f) (e : 0 < ε) :
    ∃ B : Finset ℕ,
      (∀ z, z ∈ B ↔ z ≠ 4 ∧ ε < surtoutExtra f z) ∧
      ∀ᶠ K : ℕ in atTop,
        surtoutCount ((range (K+1)).erase 4) (surtoutExtra f) ε = (B.card:ℝ) := by
  obtain ⟨H,d⟩ := eventually_atTop.mp
    ((felt_sum p).1.tendsto_atTop_zero.eventually (gt_mem_nhds e))
  let B := ((range (H+1)).erase 4).filter fun z => ε < surtoutExtra f z
  have b (z : ℕ) : z ∈ B ↔ z ≠ 4 ∧ ε < surtoutExtra f z := by
    simp only [B,mem_filter,mem_erase,mem_range]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rw [surtout_gate p z h.1] at h
    exact lt_of_le_of_lt (le_of_not_gt fun l => h.2.not_ge (d _ l.le).le) (by omega)
  refine ⟨B,b,?_⟩
  filter_upwards [eventually_ge_atTop H] with K l
  have u : ((range (K+1)).erase 4).filter (fun z => ε < surtoutExtra f z) = B := by
    ext z
    rw [mem_filter,mem_erase,mem_range,b]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have m := (mem_range.mp (mem_erase.mp (mem_filter.mp
      (show z ∈ B from (b z).mpr h)).1).2)
    omega
  rw [surtout_count,u]

/-- At each fixed positive threshold the whole integer stabilizes.
S covers the heavy vertices. A selects disjoint rays. B contains
exactly the sites with an extra parent mass over the threshold. -/
theorem surtout_eventual (p : DensityList f) (e : 0 < ε) :
    ∃ S A B : Finset ℕ, (∀ z, ε < f z ↔ SurtoutFrom S z) ∧ SurtoutTails S A ∧
      (∀ z, z ∈ B ↔ z ≠ 4 ∧ ε < surtoutExtra f z) ∧
      ∀ᶠ K : ℕ in atTop, surtoutIndex K f ε = (A.card:ℝ) + 2 * (B.card:ℝ) := by
  obtain ⟨S,A,h,g,a⟩ := surtout_stable p e
  obtain ⟨B,b,v⟩ := surtout_gates p e
  refine ⟨S,A,B,h,g,b,?_⟩
  filter_upwards [a,v] with K l u
  rw [surtoutIndex,l,u]

lemma surtout_seen (p : DensityList f) (o : 0 < x) :
    ∃ y, reachesTarget y x ∧ 0 < f y := by
  let y := oddAdvance (oddStem x)
  have w : Odd y := spool_odd (visits_odd_stem o) 1
  have l : ¬3 ∣ y := by
    obtain ⟨k,u⟩ := spool_factor (T (oddStem x))
    have v := T_odd (visits_odd_stem o)
    rintro ⟨b,h⟩
    have d : 3 ∣ T (oddStem x) := ⟨2^k*b,by
      change oddStem (T (oddStem x)) = _ at h
      rw [u,h]
      ring⟩
    omega
  refine ⟨y,(dahlia_odd w x).mpr ⟨1,rfl⟩,?_⟩
  obtain ⟨C,c⟩ := dahlia_floor
  have v := w.pos
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) (c.2 _ p y w l)) c.1.le

end CollatzConjecture.Ceiling.VisitThresholdIndex

namespace CollatzConjecture.Ceiling.VisitThresholdIndex
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddGenerationRows MovingOddLevels OddTableSquare OddThresholdGain OddEndpointTest OddFirstHitCover
open RayAccounting (visit_nonneg visit_along visit_exclusive oddStem)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}


/-- No common date or rate of convergence in the threshold is needed. -/
theorem surtout_zero (p : DensityList f) (e : 0 < ε) :
    (∃ᶠ K : ℕ in atTop, surtoutIndex K f ε ≤ 0) ↔
      (∀ x, ε < f x → Bounded x) ∧ (∀ z, feltGate f z ≤ ε) := by
  obtain ⟨S,A,B,h,g,b,d⟩ := surtout_eventual p e
  constructor
  · intro l
    obtain ⟨K,r,w⟩ := (l.and_eventually d).exists
    rw [w] at r
    constructor
    · intro x u
      by_contra v
      obtain ⟨a,m,_⟩ := surtout_representative h g u v
      have n : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨a,m⟩)
      exact r.not_gt (by positivity)
    intro z
    by_cases q : z=4
    · rw [feltGate,ite_eq_left q]
      exact e.le
    by_contra! a
    have m : z ∈ B := (b z).mpr ⟨q,by rwa [surtout_gate p z q]⟩
    have n : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨z,m⟩)
    exact r.not_gt (by positivity)
  rintro ⟨v,u⟩
  have a : A = ∅ := eq_empty_of_forall_notMem fun i m => by
    obtain ⟨k,r⟩ := surtout_member h g m
    exact r (v i k)
  have w : B = ∅ := eq_empty_of_forall_notMem fun z m => by
    obtain ⟨i,k⟩ := (b z).mp m
    rw [surtout_gate p z i] at k
    exact k.not_ge (u z)
  apply Eventually.frequently
  filter_upwards [d] with K l
  simp [l,a,w]

/-- Every fixed positive start reaches a vertex of positive limiting
mass, and a foreign cycle forces a positive extra parent mass. -/
theorem surtout_test (p : DensityList f) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
       ∃ᶠ K : ℕ in atTop, surtoutIndex K f ε ≤ 0) ↔
      NoDivergentOrbit ∧ NoNontrivialCycle := by
  constructor
  · intro h
    constructor
    · intro x o
      obtain ⟨y,r,a⟩ := surtout_seen p o
      obtain ⟨ε,e,l,t⟩ := h _ a
      exact (ancestor_bounded r).mpr (((surtout_zero p e).mp t).1 _ l)
    rw [← felt_cycle_iff p,← (felt_sum p).2]
    have w : feltGate f = fun _ => 0 := by
      ext z
      refine le_antisymm ?_ (felt_nn p z)
      by_contra! a
      obtain ⟨ε,e,l,t⟩ := h _ a
      exact l.not_ge (((surtout_zero p e).mp t).2 z)
    rw [w,tsum_zero]
  rintro ⟨h,g⟩ δ b
  refine ⟨δ/2,half_pos b,half_lt_self b,(surtout_zero p (half_pos b)).mpr ⟨?_,?_⟩⟩
  · intro x _
    by_cases l : x = 0
    · subst x
      exact Cyclic.bounded ⟨1,by decide,by decide⟩
    exact h x (Nat.pos_of_ne_zero l)
  intro z
  have l := (felt_sum p).1.le_tsum z (fun i _ => felt_nn p i)
  rw [(felt_sum p).2,(felt_cycle_iff p).mpr g] at l
  exact l.trans (half_pos b).le

end CollatzConjecture.Ceiling.VisitThresholdIndex
