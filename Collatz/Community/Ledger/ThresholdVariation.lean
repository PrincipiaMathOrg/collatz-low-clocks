import Collatz.Community.Ledger.VisitThresholdIndex
import Collatz.Community.Ledger.LocalBalanceSupport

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
# Total variation at each visit threshold and a uniform square error

Using VisitThresholdIndex on the ordinary graph. For every positive
level t record the strict threshold indicator of a visiting density
minus the sum of those indicators at its parents.

* fibranne_sources. An orbit can visit only one site with a positive
  change. Their visit masses sum to at most one on every finite list.
* fibranne_variation, fibranne_global and fibranne_count. The sum of
  absolute changes over all heights is at most 2/t. At most 2/t sites
  can have a nonzero change, including the negative rows on cycles.
  The proof uses surtout_stable for the eventual nonnegative total.
* fibranne_l1. The sum of absolute parent balances after clipping
  every mass at t is at most 4*t, by layer integration.
* fibranne_error. For the sign at 4 keep only (f^2-t^2)_+ at each
  input and also at home. The error is at most 4*t at every height.
* fibranne_test. One may use any nonnegative levels tending to zero,
  however slowly, for this modified score. Its cofinal upper is
  equivalent to convergence to 1 from every positive integer.

The upper is open. No image estimate or trit asymptotic is needed
for the bounds here.
-/

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

/-- Change at a single site in the number of visits strictly above
a given level. Each active parent is charged once. -/
noncomputable def fibranneAt (f : ℕ → ℝ) (ε : ℝ) (z : ℕ) :=
  flag (ε < f z) - surtoutCount (parents (2*z) z) f ε

lemma fibranne_top (f : ℕ → ℝ) (ε : ℝ) (z : ℕ) :
    fibranneAt f ε z ≤ 1 := by
  rw [fibranneAt,surtout_count]
  have h : flag (ε < f z) ≤ 1 := by unfold flag; split <;> norm_num
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans h

lemma fibranne_start (w : 0 < fibranneAt f ε z) :
    ε < f z ∧ ∀ x, collatzStep x = z → f x ≤ ε := by
  rw [fibranneAt,surtout_count] at w
  have b : ε < f z := by
    by_contra v
    rw [flag_no v] at w
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).not_gt w
  refine ⟨b,fun x g => ?_⟩
  by_contra! h
  have a : x ≤ 2*z := g ▸ surtout_below x
  have m : x ∈ (parents (2*z) z).filter (fun u => ε < f u) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩,h⟩
  rw [flag_yes b] at w
  exact (sub_nonpos.mpr (Nat.one_le_cast.mpr (card_pos.mpr ⟨x,m⟩))).not_gt w

lemma fibranne_unique (p : DensityList f)
    (b : 0 < fibranneAt f ε x) (q : 0 < fibranneAt f ε y)
    (u : reachesTarget x a) (v : reachesTarget y a) : x = y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  have l (m n : ℕ) (g : 0 < fibranneAt f ε (collatzStep^[m] a))
      (s : 0 < fibranneAt f ε (collatzStep^[n] a)) : n ≤ m := by
    by_contra! t
    have r : reachesTarget (collatzStep^[n-1] a) (collatzStep^[m] a) :=
      ⟨n-1-m,by rw [← Function.iterate_add_apply,show n-1-m+m=n-1 by omega]⟩
    apply ((fibranne_start g).1.trans_le (visit_along p r)).not_ge
    apply (fibranne_start s).2
    rw [← Function.iterate_succ_apply' collatzStep,show (n-1).succ=n by omega]
  rw [le_antisymm (l j i q b) (l i j b q)]

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

/-- No orbit sees two positive changes at one threshold. Hence all
their visiting densities have total mass at most one. -/
theorem fibranne_sources (p : DensityList f)
    (s : ∀ z ∈ S, 0 < fibranneAt f ε z) : ∑ z ∈ S, f z ≤ 1 := by
  apply le_of_tendsto (tendsto_finsetSum S (fun z _ => p z))
  filter_upwards [eventually_gt_atTop 0] with N h
  have b (x : ℕ) : ∑ z ∈ S, flag (reachesTarget z x) ≤ 1 := by
    by_cases q : ∃ z ∈ S, reachesTarget z x
    · obtain ⟨z,m,r⟩ := q
      rw [sum_eq_single_of_mem z m,flag_yes r]
      intro y a d
      exact flag_no fun g => d (fibranne_unique p (s _ a) (s _ m) g r)
    push Not at q
    rw [sum_eq_zero (fun z m => flag_no (q z m))]
    norm_num
  have d (z : ℕ) : predecessorFraction z N =
      (∑ i ∈ range N, flag (reachesTarget z (i+1))) / N := by
    simp only [flag,sum_boole,predecessorFraction,positiveStartsFraction]
  simp only [d,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul,sum_comm]
  exact (sum_le_sum (fun i (_ : i ∈ range N) => b (i+1))).trans (by simp)

theorem fibranne_positive (p : DensityList f) (e : 0 < ε) (S : Finset ℕ) :
    ε * ∑ z ∈ S, max (fibranneAt f ε z) 0 ≤ 1 := by
  let A := S.filter fun z => 0 < fibranneAt f ε z
  have b : ∀ z ∈ A, 0 < fibranneAt f ε z := fun z m => (mem_filter.mp m).2
  refine le_trans ?_ (fibranne_sources p b)
  rw [Finset.mul_sum]
  unfold A
  rw [Finset.sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  next v =>
    rw [max_eq_left v.le]
    exact (mul_le_of_le_one_right e.le (fibranne_top f ε z)).trans (fibranne_start v).1.le
  next v => rw [max_eq_right (not_lt.mp v),mul_zero]

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

lemma fibranne_net (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, 0 ≤ ∑ z ∈ range (K+1), fibranneAt f ε z := by
  obtain ⟨S,A,_,_,h⟩ := surtout_stable p e
  filter_upwards [h] with K l
  unfold surtoutCount at l
  rw [surtout_flux K (fun x => flag (ε < f x))] at l
  exact (Nat.cast_nonneg A.card).trans_eq l.symm

/-- Uniform in every finite selection of sites, even when it omits
one side of the comparison. -/
theorem fibranne_variation (p : DensityList f) (e : 0 < ε) (S : Finset ℕ) :
    ε * ∑ z ∈ S, |fibranneAt f ε z| ≤ 2 := by
  obtain ⟨N,h⟩ := S.exists_nat_subset_range
  obtain ⟨K,b,l⟩ := ((fibranne_net p e).and (eventually_ge_atTop N)).exists
  let A := range (K+1)
  have m : S ⊆ A := h.trans (range_mono (by omega))
  have a : ∑ z ∈ S, |fibranneAt f ε z| ≤ ∑ z ∈ A, |fibranneAt f ε z| :=
    sum_le_sum_of_subset_of_nonneg m (fun _ _ _ => abs_nonneg _)
  have d (y : ℝ) : |y| = 2*max y 0 - y := by
    rcases le_total 0 y with t|t
    · rw [abs_of_nonneg t,max_eq_left t]; ring
    rw [abs_of_nonpos t,max_eq_right t]; ring
  refine (mul_le_mul_of_nonneg_left a e.le).trans ?_
  simp only [d,sum_sub_distrib,← Finset.mul_sum]
  have u : 0 ≤ ε * ∑ z ∈ A, fibranneAt f ε z := mul_nonneg e.le b
  linarith only [u,fibranne_positive p e A]

theorem fibranne_global (p : DensityList f) (e : 0 < ε) :
    Summable (fun z => |fibranneAt f ε z|) ∧
    ∑' z, |fibranneAt f ε z| ≤ 2/ε := by
  have b (S : Finset ℕ) : ∑ z ∈ S, |fibranneAt f ε z| ≤ 2/ε :=
    (le_div_iff₀' e).mpr (fibranne_variation p e S)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) b,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) b⟩

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

lemma fibranne_good (a b : ℝ) :
    IntervalIntegrable (surtoutAt a) MeasureTheory.volume 0 b := by
  rw [surtout_at,intervalIntegrable_iff]
  have h : Continuous (fun t : ℝ => 2*t) := by fun_prop
  exact (intervalIntegrable_iff.mp (h.intervalIntegrable 0 b)).indicator measurableSet_Iio

lemma fibranne_cut (a b : ℝ) (h : 0 ≤ a) (l : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, surtoutAt a t) = (min a b)^2 := by
  have v : Set.Ioo (0:ℝ) b ∩ Set.Iio a = Set.Ioo 0 (min a b) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioo,Set.mem_Iio,lt_min_iff]
    tauto
  rw [surtout_at,intervalIntegral.integral_of_le l,setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      setIntegral_indicator measurableSet_Iio,v,setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (le_min h l),intervalIntegral.integral_const_mul,
      integral_id]
  ring

noncomputable def fibranneSmall (f : ℕ → ℝ) (ε : ℝ) (z : ℕ) :=
  targetBalance (fun x => min (f x) ε) z

lemma fibranne_weight (f : ℕ → ℝ) (z : ℕ) :
    (fun t => 2*t*fibranneAt f t z) =
      surtoutAt (f z) - ∑ x ∈ parents (2*z) z, surtoutAt (f x) := by
  ext t
  simp only [fibranneAt,surtoutCount,Pi.sub_apply,Finset.sum_apply,surtoutAt,mul_sub,Finset.mul_sum]

lemma fibranne_meas (f : ℕ → ℝ) (z : ℕ) (ε : ℝ) :
    IntervalIntegrable (fun t => 2*t*fibranneAt f t z) MeasureTheory.volume 0 ε := by
  rw [fibranne_weight]
  exact (fibranne_good _ _).sub (IntervalIntegrable.sum _ (fun x _ => fibranne_good _ _))

theorem fibranne_integral (p : DensityList f) (e : 0 ≤ ε) (z : ℕ) :
    (∫ t in (0:ℝ)..ε, 2*t*fibranneAt f t z) = fibranneSmall f ε z := by
  simp only [fibranneAt,surtoutCount,mul_sub,Finset.mul_sum]
  change (∫ t in (0:ℝ)..ε, surtoutAt (f z) t -
    ∑ x ∈ parents (2*z) z, surtoutAt (f x) t) = _
  have g : IntervalIntegrable (fun t => ∑ x ∈ parents (2*z) z, surtoutAt (f x) t)
      MeasureTheory.volume 0 ε := by
    simp only [← Finset.sum_apply]
    exact IntervalIntegrable.sum _ (fun x _ => fibranne_good _ _)
  rw [intervalIntegral.integral_sub (fibranne_good _ _) g,
    intervalIntegral.integral_finsetSum (fun x _ => fibranne_good (f x) ε)]
  simp only [fibranneSmall,targetBalance,fibranne_cut _ _ (visit_nonneg p _) e]

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

/-- The contributions of all thresholds below ε have total absolute
balance at most 4ε, independently of the size and position of S. -/
theorem fibranne_cap (p : DensityList f) (e : 0 ≤ ε) (S : Finset ℕ) :
    ∑ z ∈ S, |fibranneSmall f ε z| ≤ 4*ε := by
  let g (z : ℕ) : ℝ → ℝ := fun t => ‖2*t*fibranneAt f t z‖
  have b (z : ℕ) : IntervalIntegrable (g z) MeasureTheory.volume 0 ε :=
    (fibranne_meas f z ε).norm
  have h (z : ℕ) : |fibranneSmall f ε z| ≤ ∫ t in (0:ℝ)..ε, g z t := by
    rw [← fibranne_integral p e z,← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_integral_norm e
  refine (sum_le_sum (s:=S) (fun z _ => h z)).trans ?_
  rw [← intervalIntegral.integral_finsetSum (fun z _ => b z)]
  have l : IntervalIntegrable (fun t => ∑ z ∈ S, g z t) MeasureTheory.volume 0 ε := by
    simp only [← Finset.sum_apply]
    exact IntervalIntegrable.sum _ (fun z _ => b z)
  have w : (∫ t in (0:ℝ)..ε, (4:ℝ)) = 4*ε := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  rw [← w]
  apply intervalIntegral.integral_mono_on_of_le_Ioo e l intervalIntegrable_const
  intro t m
  simp only [g,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos m.1,← Finset.mul_sum]
  linarith only [fibranne_variation p m.1 S]

theorem fibranne_l1 (p : DensityList f) (e : 0 ≤ ε) :
    Summable (fun z => |fibranneSmall f ε z|) ∧
    ∑' z, |fibranneSmall f ε z| ≤ 4*ε :=
  ⟨summable_of_sum_le (fun _ => abs_nonneg _) (fibranne_cap p e),
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (fibranne_cap p e)⟩

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

/-- Ignore all visitors through threshold ε by integrating the
remaining layers. At higher masses retain the excess of squares. -/
noncomputable def fibranneAbove (ε a : ℝ) :=
  if ε < a then a^2 - ε^2 else 0

lemma fibranne_above (ε a : ℝ) :
    fibranneAbove ε a = a^2 - (min a ε)^2 := by
  unfold fibranneAbove
  split
  next v => rw [min_eq_right v.le]
  next v => rw [min_eq_left (not_lt.mp v),sub_self]

noncomputable def fibranneRow (f : ℕ → ℝ) (ε : ℝ) (z : ℕ) :=
  fibranneAbove ε (f z) - ∑ x ∈ parents (2*z) z, fibranneAbove ε (f x)

lemma fibranne_split (f : ℕ → ℝ) (ε : ℝ) (z : ℕ) :
    targetBalance f z - fibranneRow f ε z = fibranneSmall f ε z := by
  simp only [fibranneRow,fibranne_above,fibranneSmall,targetBalance,sum_sub_distrib]
  ring

lemma fibranne_low (p : DensityList f) (h : f z ≤ ε) :
    fibranneRow f ε z = 0 := by
  have b (x : ℕ) (u : x ∈ parents (2*z) z) : f x ≤ ε :=
    (visit_along p (y:=z) ⟨1,(mem_filter.mp u).2⟩).trans h
  have g (a : ℝ) (u : a ≤ ε) : fibranneAbove ε a = 0 := by
    rw [fibranneAbove,ite_eq_right u.not_gt]
  rw [fibranneRow,sum_eq_zero (fun x u => g (f x) (b x u)),g _ h,sub_zero]

lemma fibranne_four (p : DensityList f) (ε : ℝ) :
    fibranneSmall f ε 4 = -((min (f 8) ε)^2) := by
  have b : f 4 = f 1 := le_antisymm (visit_along p ⟨2,by decide⟩)
    (visit_along p ⟨1,by decide⟩)
  have a : parents (2*4) 4 = {1,8} := canvas_parents (show Odd 1 by decide)
  rw [fibranneSmall,targetBalance,a,sum_pair (by decide : (1:ℕ) ≠ 8),b]
  ring

noncomputable def fibranneScore (K : ℕ) (f : ℕ → ℝ) (ε : ℝ) :=
  (∑ z ∈ (range (K+1)).erase 4, |fibranneRow f ε z|) - fibranneAbove ε (f 8)

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

/-- No condition on K times the threshold is required. -/
theorem fibranne_error (p : DensityList f) (e : 0 ≤ ε) (K : ℕ) :
    |targetExcess K f - fibranneScore K f ε| ≤ 4*ε := by
  let A := (range (K+1)).erase 4
  let d (z : ℕ) := |targetBalance f z| - |fibranneRow f ε z|
  have r : targetExcess K f - fibranneScore K f ε =
      fibranneSmall f ε 4 + ∑ z ∈ A, d z := by
    simp only [A,d,targetExcess,fibranneScore,fibranne_four p,fibranne_above,sum_sub_distrib]
    ring
  have v (z : ℕ) : |d z| ≤ |fibranneSmall f ε z| := by
    rw [← fibranne_split]
    exact abs_abs_sub_abs_le _ _
  have g : 4 ∉ A := notMem_erase _ _
  have b := fibranne_cap p e (insert 4 A)
  rw [sum_insert g] at b
  rw [r]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl
    ((abs_sum_le_sum_abs _ A).trans (sum_le_sum (fun z _ => v z)))).trans b)

theorem fibranne_test (p : DensityList f) (u : ∀ K, 0 ≤ w K)
    (h : Tendsto w atTop (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → ∃ᶠ K : ℕ in atTop, fibranneScore K f (w K) ≤ δ) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  rw [← target_test p]
  have low (δ : ℝ) (e : 0 < δ) : ∀ᶠ K : ℕ in atTop, 4*w K < δ := by
    have r : Tendsto (fun K => 4*w K) atTop (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul 4
    exact r.eventually (gt_mem_nhds e)
  constructor
  · intro l N
    apply sub_nonpos.mp
    change targetExcess N f ≤ 0
    by_contra! a
    let δ := targetExcess N f/2
    have d : 0 < δ := half_pos a
    obtain ⟨K,b,t,q⟩ :=
      ((l δ d).and_eventually ((low δ d).and (eventually_ge_atTop N))).exists
    have s : targetExcess N f ≤ targetExcess K f := excess_mono_list f q
    have v := (abs_le.mp (fibranne_error p (u K) K)).2
    unfold δ at b t
    linarith only [s,v,b,t]
  intro l δ d
  apply Eventually.frequently
  filter_upwards [low δ d] with K b
  have v := (abs_le.mp (fibranne_error p (u K) K)).1
  have s : targetExcess K f ≤ 0 := sub_nonpos.mpr (l K)
  linarith only [v,s,b]

end CollatzConjecture.Ceiling.ThresholdVariation

namespace CollatzConjecture.Ceiling.ThresholdVariation
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CommonOrbitPower CappedParentBalance OddThresholdGain VisitThresholdIndex OddEndpointTest LocalBalanceSupport
open RayAccounting (visit_along visit_nonneg)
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

lemma fibranne_unit (g : fibranneAt f ε z ≠ 0) : 1 ≤ |fibranneAt f ε z| := by
  rw [fibranneAt,surtout_count] at g ⊢
  generalize ((parents (2*z) z).filter (fun x => ε < f x)).card = n at g ⊢
  by_cases a : ε < f z
  · rw [flag_yes a] at g ⊢
    cases n with
    | zero => norm_num
    | succ n =>
      cases n with
      | zero => norm_num at g
      | succ n =>
        rw [abs_sub_comm]
        exact (le_abs_self _).trans' (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [flag_no a] at g ⊢
  cases n with
  | zero => norm_num at g
  | succ n =>
    rw [zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.one_le_cast.mpr (by omega)

/-- A finite list contains every change of the index before the
correction for the cycle entrances, with a bound on the list size. -/
theorem fibranne_count (p : DensityList f) (e : 0 < ε) :
    ∃ S : Finset ℕ, (∀ z, z ∈ S ↔ fibranneAt f ε z ≠ 0) ∧ ε*S.card ≤ 2 := by
  obtain ⟨H,h⟩ := eventually_atTop.mp
    ((fibranne_global p e).1.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  let S := (range H).filter fun z => fibranneAt f ε z ≠ 0
  have b (z : ℕ) : z ∈ S ↔ fibranneAt f ε z ≠ 0 := by
    unfold S
    rw [mem_filter,mem_range]
    exact ⟨And.right,fun a => ⟨lt_of_not_ge fun l => (h _ l).not_ge (fibranne_unit a),a⟩⟩
  refine ⟨S,b,?_⟩
  have q : ∑ _z ∈ S, (1:ℝ) ≤ ∑ z ∈ S, |fibranneAt f ε z| :=
    sum_le_sum fun z u => fibranne_unit ((b z).mp u)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (mul_le_mul_of_nonneg_left q e.le).trans (fibranne_variation p e S)

end CollatzConjecture.Ceiling.ThresholdVariation
