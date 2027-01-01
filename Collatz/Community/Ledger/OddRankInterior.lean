import Collatz.Community.Ledger.OddRankCriterion
import Collatz.Community.Ledger.OddSegmentCriterion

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
# Sorted prefix gains below the odd date

Use OddRankCriterion with m=n+2. The two histograms use the same odd
inputs, omitting 1 at each date. WeltFirst n K d says the maximum
prefix gain through rank K, empty prefix included, is at most d.

* cord_capped. For any fixed cap on individual row masses, any positive
  error is eventually valid for all K less than m minus a fixed offset.
  Starting from reel_local, match selected rows on each watched escaping
  ray to their predecessors as far as a missing row. Injectivity survives
  overlaps. The cost telescopes by the visit-density increments. Watched
  cycles eventually reach the cap at every vertex.
* cord_high and cord_lift. Above a large fixed cap the excess gain is
  nonincreasing in threshold. Only periodic labels can contribute old
  mass there and the odd map acts injectively on them. Lift the capped
  comparison using the excess gain at the cap.
* cord_upper. The raw maximum through those same ranks is eventually
  bounded by scale/2 times warpForeign plus any positive error.
* cord_lower_event. For every fixed X at least scale/2, the matching
  lower bound holds eventually for all K with K*X >= 4*(n+1).
* cord_half_limit and cord_test. The maximum through floor(m/2)
  tends to scale/2 times warpForeign. Arbitrarily small cofinal upper
  bounds through this rank are equivalent to NoNontrivialCycle.

This formalizes the half-date case of n-68dd418ab1, with a different
upper proof by capping. Neither open obligation is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_fee (p : DensityList f) (o : Odd a) (v : ¬Bounded a)
    (c : DahliaFloor C) (S : Finset ℕ) (n i : ℕ) :
    spoolRow S (n+1) (oddAdvance^[i+1] a) - spoolRow S n (oddAdvance^[i] a) ≤
      6*C * (f (oddAdvance^[i+1] a) - f (oddAdvance^[i] a)) := by
  let y := oddAdvance^[i] a
  have b : ¬Cyclic (oddAdvance^[1] y) := by
    unfold y
    rw [← Function.iterate_add_apply]
    exact dahlia_off v _
  rw [weft_first_eq (dahlia_off v _) (spool_odd o _) S (n+1),
    weft_first_eq (dahlia_off v _) (spool_odd o _) S n,Function.iterate_succ_apply' oddAdvance i,
    weftHits,weftHits,← sum_sub_distrib]
  have g : (∑ x ∈ S, (ashWeight {oddAdvance y} (n+1+1) x - ashWeight {y} (n+1) x)) =
      ∑ x ∈ S.filter (DahliaNew y (n+1) 1), 1/(x:ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun x _ => dahlia_row b _ x
  rw [g]
  exact dahlia_cut p (spool_odd o i) b c (Nat.succ_pos n) (fun _ h => (mem_filter.mp h).2)

noncomputable def cordFee (f : ℕ → ℝ) (C : ℝ) (e : ℕ × ℕ) :=
  6*C * (f (oddAdvance^[e.2+1] e.1) - f (oddAdvance^[e.2] e.1))

lemma cord_nn (p : DensityList f) (c : DahliaFloor C) (e : ℕ × ℕ) :
    0 ≤ cordFee f C e :=
  mul_nonneg (mul_nonneg (by norm_num) c.1.le)
    (sub_nonneg.mpr (dahlia_mono p e.1 (Nat.le_succ e.2)))

lemma cord_total (p : DensityList f) (c : DahliaFloor C) (A : Finset ℕ) (h : d ≤ m) :
    (∑ e ∈ A ×ˢ Ico d m, cordFee f C e) ≤
      ∑ x ∈ A, 6*C * (dahliaMass f x - f (oddAdvance^[d] x)) := by
  rw [sum_product]
  refine sum_le_sum fun x _ => ?_
  simp only [cordFee,← mul_sum,sum_Ico_sub (fun j => f (oddAdvance^[j] x)) h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (dahlia_bound p x m) le_rfl)
    (mul_nonneg (by norm_num) c.1.le)

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_tail (p : DensityList f) (C : ℝ) (A : Finset ℕ) (u : 0 < ε) :
    ∃ d : ℕ, (∑ x ∈ A, 6*C * (dahliaMass f x - f (oddAdvance^[d] x))) ≤ ε := by
  have h : Tendsto (fun d => ∑ x ∈ A, 6*C * (dahliaMass f x - f (oddAdvance^[d] x)))
      atTop (𝓝 (∑ _x ∈ A, (0:ℝ))) := by
    refine tendsto_finsetSum (f:=fun a i => 6*C * (dahliaMass f a - f (oddAdvance^[i] a)))
      _ fun a _ => ?_
    simpa only [sub_self,mul_zero] using
      ((tendsto_const_nhds (x:=dahliaMass f a)).sub (dahlia_density p a)).const_mul (6*C)
  rw [sum_const_zero] at h
  exact (h.eventually (gt_mem_nhds u)).exists.imp (fun _ q => q.le)

noncomputable def cordRays (H : ℕ) := (range H).filter fun a => Odd a ∧ ¬Bounded a

def cordPrev (e : ℕ × ℕ) := oddAdvance^[e.2] e.1

def CordGap (A : Finset ℕ) (H d m z : ℕ) (e : ℕ × ℕ) : Prop :=
  e ∈ cordRays H ×ˢ Ico d m ∧ oddAdvance (cordPrev e) = z ∧
  ∃ l, d ≤ l ∧ l ≤ e.2 ∧ oddAdvance^[l] e.1 ∉ A

def CordMark (A : Finset ℕ) (H d m z : ℕ) : Prop := ∃ e, CordGap A H d m z e

lemma cord_miss (v : ¬Bounded a) (l : #A < m-d) :
    ∃ i ∈ Ico d m, oddAdvance^[i] a ∉ A := by
  by_contra! h
  have b : ((Ico d m).image fun i => oddAdvance^[i] a) ⊆ A := image_subset_iff.mpr h
  have q := card_le_card b
  rw [card_image_of_injective _ (clock_injective odd_advance_clock v),Nat.card_Ico] at q
  exact l.not_ge q

lemma cord_marked (b : a ∈ cordRays H) (l : #A < m-d) :
    CordMark A H d m (oddAdvance^[m] a) := by
  obtain ⟨i,g,w⟩ := cord_miss (mem_filter.mp b).2.2 l
  obtain ⟨u,v⟩ := mem_Ico.mp g
  refine ⟨(a,m-1),mem_product.mpr ⟨b,mem_Ico.mpr ⟨by dsimp;omega,by dsimp;omega⟩⟩,
    ?_,i,u,by dsimp;omega,w⟩
  rw [cordPrev]
  dsimp only
  rw [← Function.iterate_succ_apply' oddAdvance,show (m-1).succ=m by omega]

lemma cord_back {e : ℕ × ℕ} (g : CordGap A H d m z e) (l : cordPrev e ∈ A) :
    CordMark A H d m (cordPrev e) := by
  obtain ⟨b,_,i,u,v,r⟩ := g
  obtain ⟨t,k⟩ := mem_product.mp b
  obtain ⟨w,q⟩ := mem_Ico.mp k
  have s : i ≠ e.2 := by rintro rfl;exact r l
  refine ⟨(e.1,e.2-1),mem_product.mpr ⟨t,mem_Ico.mpr ⟨by dsimp;omega,by dsimp;omega⟩⟩,
      ?_,i,u,by dsimp;omega,r⟩
  simp only [cordPrev,← Function.iterate_succ_apply' oddAdvance,show (e.2-1).succ=e.2 by omega]

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_prev_ok {e : ℕ × ℕ} (g : CordGap A H d m z e) :
    Odd (cordPrev e) ∧ cordPrev e ≠ 1 := by
  obtain ⟨o,v⟩ := (mem_filter.mp (mem_product.mp g.1).1).2
  exact ⟨spool_odd o _,fun r => dahlia_off v e.2
    (by change Cyclic (cordPrev e);rw [r];exact ⟨3,by decide,by decide⟩)⟩

lemma cord_cap_le {x y t b : ℝ} (p : 0 ≤ b) (h : x-y ≤ b) :
    min t x - min t y ≤ b := by
  rcases le_total t y with l|l
  · rw [min_eq_left l]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans p
  rw [min_eq_right l]
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans h

noncomputable def cordDiff (n : ℕ) (X : ℝ) (z y : ℕ) :=
  min X (spoolRow (silkSample n) (n+1) z) - min X (spoolRow (silkSample n) n y)

lemma cord_single (p : DensityList f) (c : DahliaFloor C)
    (n : ℕ) (X : ℝ) {e : ℕ × ℕ} (g : CordGap A H d m z e) :
    cordDiff n X z (cordPrev e) ≤ cordFee f C e := by
  obtain ⟨o,v⟩ := (mem_filter.mp (mem_product.mp g.1).1).2
  refine cord_cap_le (cord_nn p c e) ?_
  rw [← g.2.1,cordPrev,← Function.iterate_succ_apply' oddAdvance]
  exact cord_fee p o v c _ n e.2

lemma cord_mark_cost {B : Finset ℕ} (p : DensityList f) (c : DahliaFloor C)
    (n : ℕ) (X : ℝ) {r : ℕ → ℕ × ℕ}
    (h : ∀ z ∈ B, CordGap A H d m z (r z)) :
    (∑ z ∈ B, cordDiff n X z (cordPrev (r z))) ≤
      ∑ e ∈ cordRays H ×ˢ Ico d m, cordFee f C e := by
  have b : B.image r ⊆ cordRays H ×ˢ Ico d m :=
    image_subset_iff.mpr fun z u => (h z u).1
  have u : Set.InjOn r B := by
    intro x g y l w
    rw [← (h x g).2.1,← (h y l).2.1,w]
  have k := sum_le_sum_of_subset_of_nonneg (f:=cordFee f C) b (fun e _ _ => cord_nn p c e)
  rw [sum_image u] at k
  exact (sum_le_sum (fun z g => cord_single p c n X (h z g))).trans k

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_periodic (o : Odd y) (v : Cyclic y) (X : ℝ) :
    ∀ᶠ n in atTop, X ≤ spoolRow (silkSample n) n y := by
  obtain ⟨f,p⟩ := density_list
  have b := mul_pos (half_pos scale_pos) (weft_positive p o v)
  obtain ⟨t,l,u⟩ := weft_loop o v
  obtain ⟨a,s⟩ := exists_nat_gt (X/(scale/2*f y/2))
  have g := (div_lt_iff₀ (half_pos b)).mp s
  filter_upwards [weft_many o l u (silk_first p) b a 1] with n q
  exact g.le.trans q

lemma cord_still (o : Odd a) (v : Bounded a) (X : ℝ) :
    ∀ᶠ n in atTop, X ≤ spoolRow (silkSample n) n (oddAdvance^[n+2] a) := by
  obtain ⟨i,u⟩ := lace_loop v
  obtain ⟨t,g,b⟩ := weft_loop (spool_odd o i) u
  let L := laceBlock (oddAdvance^[i] a) 0 t
  have w : ∀ᶠ n in atTop, ∀ z ∈ L, X ≤ spoolRow (silkSample n) n z := by
    refine (Finset.eventually_all _).mpr ?_
    intro z l
    obtain ⟨j,_,rfl⟩ := mem_image.mp l
    exact cord_periodic (spool_odd (spool_odd o i) _) (u.forward
      (clock_reach odd_advance_clock _ _)) X
  filter_upwards [w,eventually_ge_atTop i] with n k r
  apply k
  have e := lace_closed (lace_block_closed g b 0) (lace_turn g b 0) (n+2-i)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ n+2)] at e

def CordFull (n H : ℕ) (X : ℝ) := ∀ a ∈ (range H).filter Odd, Bounded a →
  X ≤ spoolRow (silkSample n) n (oddAdvance^[n+2] a)

lemma cord_full (H : ℕ) (X : ℝ) : ∀ᶠ n in atTop, CordFull n H X := by
  unfold CordFull
  refine (Finset.eventually_all _).mpr fun a m => ?_
  by_cases v : Bounded a
  · filter_upwards [cord_still (mem_filter.mp m).2 v X] with n g _
    exact g
  exact Eventually.of_forall fun _ h => (v h).elim

lemma cord_idle (w : CordFull n H X) (b : #A < n+2-d)
    (u : ¬CordMark A H d (n+2) z) :
    cordDiff n X z z ≤ if z ∈ reelSeen H n then 0 else max 0 (reelDelta n z) := by
  split
  · rename_i h
    obtain ⟨a,g,rfl⟩ := mem_image.mp h
    have l : Bounded a := by
      by_contra v
      obtain ⟨k,o⟩ := mem_filter.mp g
      exact u (cord_marked (mem_filter.mpr ⟨k,o,v⟩) b)
    rw [cordDiff,min_eq_left (w a g l)]
    exact sub_nonpos.mpr (min_le_left _ _)
  exact cord_cap_le (le_max_left ..) (le_max_right ..)

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_idle_cost (w : CordFull n H X) (b : #A < n+2-d) (l : A ⊆ reelRows n) :
    (∑ z ∈ A.filter (fun z => ¬CordMark A H d (n+2) z), cordDiff n X z z) ≤
      reelLeak H n := by
  let L := A.filter (fun z => ¬CordMark A H d (n+2) z)
  have h : (L.filter fun z => z ∉ reelSeen H n) ⊆ reelRows n \ reelSeen H n := by
    intro z g
    obtain ⟨k,t⟩ := mem_filter.mp g
    exact mem_sdiff.mpr ⟨l (mem_filter.mp k).1,t⟩
  have v := sum_le_sum_of_subset_of_nonneg (f:=fun z => max 0 (reelDelta n z))
    h (fun _ _ _ => le_max_left ..)
  rw [sum_filter] at v
  refine le_trans (sum_le_sum (s:=L) (fun z g => cord_idle w b (z:=z) (mem_filter.mp g).2)) ?_
  simpa only [ite_not,reelLeak] using v

lemma cord_map (A : Finset ℕ) (H d m : ℕ) :
    ∃ r : ℕ → ℕ × ℕ, ∀ z, CordMark A H d m z → CordGap A H d m z (r z) := by
  have a : ∀ z, CordMark A H d m z → ∃ e, CordGap A H d m z e := fun _ h => h
  choose! r u using a
  exact ⟨r,u⟩

noncomputable def cordMap (A : Finset ℕ) (H d m : ℕ) (r : ℕ → ℕ × ℕ) (z : ℕ) :=
  if CordMark A H d m z then cordPrev (r z) else z

lemma cord_inj {r : ℕ → ℕ × ℕ}
    (h : ∀ z, CordMark A H d m z → CordGap A H d m z (r z)) :
    Set.InjOn (cordMap A H d m r) A := by
  intro x g y l w
  unfold cordMap at w
  split_ifs at w with i j j
  · rw [← (h x i).2.1,← (h y j).2.1,w]
  · subst y
    exact (j (cord_back (h x i) l)).elim
  · subst x
    exact (i (cord_back (h y j) g)).elim
  exact w

lemma cord_valid (l : A ⊆ reelRows n) {r : ℕ → ℕ × ℕ}
    (h : ∀ z, CordMark A H d m z → CordGap A H d m z (r z))
    (g : z ∈ A.image (cordMap A H d m r)) : Odd z ∧ z ≠ 1 := by
  obtain ⟨x,b,rfl⟩ := mem_image.mp g
  rw [cordMap]
  split
  · exact cord_prev_ok (h x ‹_›)
  obtain ⟨u,v⟩ := mem_erase.mp (l b)
  exact ⟨(mem_filter.mp v).2,u⟩

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_cost (p : DensityList f) (c : DahliaFloor C)
    (w : CordFull n H X) (b : #A < n+2-d) (l : A ⊆ reelRows n)
    {r : ℕ → ℕ × ℕ} (h : ∀ z, CordMark A H d (n+2) z → CordGap A H d (n+2) z (r z)) :
    (∑ z ∈ A, cordDiff n X z (cordMap A H d (n+2) r z)) ≤
      (∑ x ∈ cordRays H, 6*C * (dahliaMass f x - f (oddAdvance^[d] x))) + reelLeak H n := by
  let M := CordMark A H d (n+2)
  rw [← sum_filter_add_sum_filter_not A M]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (cord_total p c (cordRays H) (by omega : d ≤ n+2))
    have s := cord_mark_cost (B:=A.filter M) p c n X
      (fun z k => h z (mem_filter.mp k).2)
    refine le_trans (le_of_eq ?_) s
    exact sum_congr rfl fun z k => by rw [cordMap,ite_eq_left (mem_filter.mp k).2]
  refine le_trans (le_of_eq ?_) (cord_idle_cost w b l)
  exact sum_congr rfl fun z k => by rw [cordMap,ite_eq_right (mem_filter.mp k).2]

lemma cord_pad {J : Finset ℕ} (l : A ⊆ reelRows n) (k : #J = #A)
    (g : ∀ z ∈ J, Odd z ∧ z ≠ 1) (p : 0 ≤ X) :
    ∃ B ⊆ reelRows n, #B = #A ∧
      (∑ i ∈ J, min X (spoolRow (silkSample n) n i)) ≤
      ∑ i ∈ B, min X (spoolRow (silkSample n) n i) := by
  let E := J ∩ reelRows n
  have b : E ⊆ J := inter_subset_left
  obtain ⟨B,h,u,q⟩ := exists_subsuperset_card_eq
    (show E ⊆ reelRows n from inter_subset_right) ((card_le_card b).trans_eq k)
    (card_le_card l)
  refine ⟨B,u,q,?_⟩
  have w : (∑ i ∈ E, min X (spoolRow (silkSample n) n i)) =
      ∑ i ∈ J, min X (spoolRow (silkSample n) n i) := by
    refine sum_subset b fun z m v => ?_
    obtain ⟨o,r⟩ := g z m
    have d : spoolEnd (silkSample n) n ≤ z := le_of_not_gt fun t =>
      v (mem_inter.mpr ⟨m,mem_erase.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr t,o⟩⟩⟩)
    rw [spool_zero (by unfold spoolEnd spoolStop at d;omega :
      spoolBound (silkSample n) n ≤ z),min_eq_right p]
  rw [← w]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_min p (spool_row_nn ..))

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

def CordCap (n K : ℕ) (X ε : ℝ) :=
  WeltTop (reelRows n) (fun z => min X (spoolRow (silkSample n) (n+1) z))
    (fun z => min X (spoolRow (silkSample n) n z)) K ε

theorem cord_capped (q : 0 ≤ X) (e : 0 < ε) :
    ∃ d : ℕ, ∀ᶠ n in atTop, ∀ K, K < n+2-d → CordCap n K X ε := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨C,c⟩ := dahlia_floor
  obtain ⟨H,h⟩ := reel_local (half_pos e)
  obtain ⟨d,u⟩ := cord_tail p C (cordRays H) (half_pos e)
  refine ⟨d,?_⟩
  filter_upwards [h,cord_full H X] with n v w K k A l b
  obtain ⟨r,t⟩ := cord_map A H d (n+2)
  let R := cordMap A H d (n+2) r
  have g : Set.InjOn R A := cord_inj t
  obtain ⟨B,m,a,z⟩ := cord_pad l (card_image_iff.mpr g) (fun _ j => cord_valid l t j) q
  refine ⟨B,m,a,?_⟩
  have y := cord_cost p c w (b.trans_lt k) l t
  have j := y.trans ((add_le_add u v).trans_eq (add_halves ε))
  simp only [cordDiff, sum_sub_distrib] at j
  rw [sum_image g] at z
  exact (sub_le_iff_le_add'.mp j).trans (add_le_add_left z _)

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_along (S : Finset ℕ) (n : ℕ) (o : Odd x) :
    spoolRow S n x ≤ spoolRow S (n+1) (oddAdvance x) := by
  have a : Odd (oddAdvance x) := spool_odd o 1
  rw [spoolRow,spoolRow,ite_eq_right a.pos.ne',ite_eq_right o.pos.ne']
  refine sum_le_sum fun y _ => ?_
  by_cases h : SpoolHit n y x
  · have u : SpoolHit (n+1) y (oddAdvance x) :=
      (spool_hit_odd a h.1).mpr (by
        rw [Function.iterate_succ_apply' oddAdvance (n+1),(spool_hit_odd o h.1).mp h])
    rw [ite_eq_left h,ite_eq_left u]
  rw [ite_eq_right h]
  split <;> positivity

lemma cord_loop (v : oddAdvance^[t] x = x) (r : ℕ) : oddAdvance^[t*r] x = x := by
  induction r with
  | zero => simp
  | succ r h => rw [Nat.mul_succ,Function.iterate_add_apply,v,h]

lemma cord_unique (o : Odd x) (v : Cyclic x) (b : Odd y) (w : Cyclic y)
    (u : oddAdvance x = oddAdvance y) : x = y := by
  obtain ⟨t,l,p⟩ := weft_loop o v
  obtain ⟨s,r,q⟩ := weft_loop b w
  have k := congrArg (oddAdvance^[t*s-1]) u
  rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,
    show (t*s-1).succ=t*s by have := Nat.mul_pos l r;omega,cord_loop p,mul_comm,cord_loop q] at k
  exact k

lemma cord_old (p : DensityList f) (c : DahliaFloor C) (k : 6*C ≤ X)
    (z : ℕ) (h : X < spoolRow (silkSample n) n z) : Cyclic z := by
  by_contra v
  exact h.not_ge ((spool_off p v c _ n).trans ((mul_le_of_le_one_right
    (mul_nonneg (by norm_num) c.1.le) (loom_one p z)).trans k))

lemma cord_in (o : Odd z) (v : Cyclic z) (w : z ≠ 1)
    (h : 0 < spoolRow (silkSample n) n z) : oddAdvance z ∈ reelRows n := by
  have a : Odd (oddAdvance z) := spool_odd o 1
  have b : Cyclic 1 := ⟨3,by decide,by decide⟩
  refine mem_erase.mpr ⟨fun g => w (cord_unique o v odd_one b (g.trans reel_one.symm)),
    mem_filter.mpr ⟨mem_range.mpr ?_,a⟩⟩
  by_contra! r
  have j := h.trans_le (cord_along _ n o)
  rw [spool_zero (by unfold spoolEnd spoolStop at r;omega :
    spoolBound (silkSample n) (n+1) ≤ oddAdvance z)] at j
  exact j.false

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

def CordHigh (X : ℝ) (S : Finset ℕ) (u v : ℕ → ℝ) :=
  ∀ t, X ≤ t → weltExcess S u t - weltExcess S v t ≤
      weltExcess S u X - weltExcess S v X

lemma cord_push_high (p : DensityList f) (c : DahliaFloor C) (k : 6*C ≤ X)
    (n : ℕ) {w : ℝ → ℝ} (g : ∀ s, 0 ≤ w s)
    (b : ∀ s ≤ X, w s = 0) (l : Monotone w) :
    (∑ z ∈ reelRows n, w (spoolRow (silkSample n) n z)) ≤
      ∑ z ∈ reelRows n, w (spoolRow (silkSample n) (n+1) z) := by
  let V := spoolRow (silkSample n) n
  let A := (reelRows n).filter fun z => X < V z
  have t : 0 ≤ X := (mul_nonneg (by norm_num) c.1.le).trans k
  have a (z : ℕ) (m : z ∈ A) : Odd z ∧ Cyclic z ∧ oddAdvance z ∈ reelRows n := by
    obtain ⟨r,h⟩ := mem_filter.mp m
    obtain ⟨q,y⟩ := mem_erase.mp r
    have o := (mem_filter.mp y).2
    have v := cord_old p c k z h
    exact ⟨o,v,cord_in o v q (t.trans_lt h)⟩
  have u : Set.InjOn oddAdvance A :=
    fun x m y d => cord_unique (a x m).1 (a x m).2.1 (a y d).1 (a y d).2.1
  have r : A.image oddAdvance ⊆ reelRows n := image_subset_iff.mpr fun z m => (a z m).2.2
  have j := sum_le_sum_of_subset_of_nonneg
    (f:=fun z => w (spoolRow (silkSample n) (n+1) z)) r (fun _ _ _ => g _)
  rw [sum_image u] at j
  have h : (∑ z ∈ A, w (V z)) = ∑ z ∈ reelRows n, w (V z) :=
    sum_filter_of_ne fun z _ m => lt_of_not_ge fun e => m (b _ e)
  rw [← h]
  exact (sum_le_sum (fun z m => l (cord_along _ _ (a z m).1))).trans j

lemma cord_high (p : DensityList f) (c : DahliaFloor C) (k : 6*C ≤ X) (n : ℕ) :
    CordHigh X (reelRows n) (spoolRow (silkSample n) (n+1))
      (spoolRow (silkSample n) n) := by
  intro t r
  let w (s : ℝ) := min t s - min X s
  have a : ∀ s, 0 ≤ w s := fun s => sub_nonneg.mpr (min_le_min r le_rfl)
  have b : ∀ s ≤ X, w s = 0 := fun s e => by
    unfold w
    rw [min_eq_right (e.trans r),min_eq_right e,sub_self]
  have l : Monotone w := by
    intro x y g
    rcases le_total x X with u|u
    · rw [b x u]
      exact a y
    unfold w
    rw [min_eq_left u,min_eq_left (u.trans g)]
    exact sub_le_sub (min_le_min le_rfl g) le_rfl
  have j := cord_push_high p c k n a b l
  simp only [w,sum_sub_distrib] at j
  simp only [weltExcess,warpRise,sum_sub_distrib]
  linarith only [j]

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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
variable {J : Finset ℕ} {u₁ v₁ : ℕ → ℝ}

lemma cord_part (h : A ⊆ S) (u₁ : ℕ → ℝ) (X : ℝ) :
    (∑ i ∈ A, u₁ i) - (∑ i ∈ A, min X (u₁ i)) ≤ weltExcess S u₁ X := by
  rw [← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg h (fun i _ _ => sub_nonneg.mpr (min_le_right ..))

lemma cord_exact (h : A ⊆ S) (r : ∀ i ∈ S, i ∉ A → u₁ i ≤ X) :
    weltExcess S u₁ X = (∑ i ∈ A, u₁ i) - ∑ i ∈ A, min X (u₁ i) := by
  rw [← sum_sub_distrib]
  exact (sum_subset h (fun i m k => by rw [warpRise,min_eq_right (r i m k),sub_self])).symm

lemma cord_max (h : A ⊆ S) (l : J ⊆ S) (v : #J = #A)
    (b : ∀ i ∈ J, Y ≤ v₁ i) (w : ∀ i ∈ S, i ∉ J → v₁ i ≤ Y) (X : ℝ) :
    (∑ i ∈ A, min X (v₁ i)) ≤ ∑ i ∈ J, min X (v₁ i) := by
  have t := welt_partial h (fun i => min X (v₁ i)) (min X Y)
  rw [welt_exact l (fun i m => min_le_min le_rfl (b i m))
    (fun i m k => min_le_min le_rfl (w i m k)),v] at t
  linarith only [t]

theorem cord_lift (w : CordHigh X S u₁ v₁) (p : 0 ≤ Y) (e : 0 ≤ ε)
    (r : weltExcess S u₁ X - weltExcess S v₁ X ≤ Y)
    (g : WeltTop S (fun i => min X (u₁ i)) (fun i => min X (v₁ i)) K ε) :
    WeltTop S u₁ v₁ K (Y+ε) := by
  intro A l k
  obtain ⟨J,m,t,b⟩ := welt_choose l v₁
  refine ⟨J,m,t,?_⟩
  rcases J.eq_empty_or_nonempty with z|z
  · have a : A=∅ := card_eq_zero.mp (t.symm.trans (by simp [z]))
    simpa only [a,z,sum_empty,zero_add] using add_nonneg p e
  obtain ⟨x,o,d⟩ := J.exists_min_image v₁ z
  rcases le_total X (v₁ x) with j|j
  · have h := (w _ j).trans r
    rw [welt_exact m d (b x o),t] at h
    linarith only [e,h,welt_partial l u₁ (v₁ x)]
  obtain ⟨B,h,q,a⟩ := g A l k
  have i := cord_max h m (t.trans q.symm) d (b x o) X
  rw [cord_exact m (fun y u c => (b x o y u c).trans j)] at r
  linarith only [r,i,a,cord_part l u₁ X]

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

lemma cord_gain (n : ℕ) (X : ℝ) :
    warpGain (warpRise X) (silkSample n) n =
    weltExcess (reelRows n) (spoolRow (silkSample n) (n+1)) X -
      weltExcess (reelRows n) (spoolRow (silkSample n) n) X := by
  rw [warpGain,sum_sub_distrib]
  rfl

theorem cord_upper (p : DensityList f) (e : 0 < ε) :
    ∃ d : ℕ, ∀ᶠ n in atTop, ∀ K, K < n+2-d →
      WeltFirst n K (scale/2 * warpForeign f + ε) := by
  obtain ⟨C,c⟩ := dahlia_floor
  let X := max 1 (6*C)
  have q : scale/2 ≤ X := silk_small.trans (le_max_left ..)
  have l := warp_plateau p (silk_first p) (half_pos scale_pos) q
  obtain ⟨d,h⟩ := cord_capped ((half_pos scale_pos).le.trans q) (half_pos e)
  refine ⟨d,?_⟩
  filter_upwards [h,l.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos e)))]
    with n w r K k
  rw [cord_gain] at r
  have y := add_nonneg (mul_nonneg (half_pos scale_pos).le (felt_foreign_nn p)) (half_pos e).le
  have a := cord_lift (cord_high p c (le_max_right 1 (6*C)) n) y (half_pos e).le r.le (w K k)
  rw [add_assoc,add_halves] at a
  exact a

lemma cord_lower (u : 0 < X) (v : 4*((n:ℝ)+1) ≤ K*X) (w : WeltFirst n K ε) :
    warpGain (warpRise X) (silkSample n) n ≤ ε := by
  rw [cord_gain,sub_le_iff_le_add']
  exact welt_partial_test (fun _ _ => spool_row_nn ..) u ((welt_total n).trans v) w

theorem cord_lower_event (p : DensityList f) (v : scale/2 ≤ X) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 4*((n:ℝ)+1) ≤ K*X →
      ¬WeltFirst n K (scale/2 * warpForeign f - ε) := by
  have h := warp_plateau p (silk_first p) (half_pos scale_pos) v
  filter_upwards [h.eventually (lt_mem_nhds (sub_lt_self _ e))] with n a K l w
  exact a.not_ge (cord_lower ((half_pos scale_pos).trans_le v) l w)

lemma cord_half (n : ℕ) : 4*((n:ℝ)+1) ≤ (↑((n+2)/2:ℕ):ℝ)*8 := by
  exact_mod_cast (show 4*(n+1) ≤ (n+2)/2*8 by omega)

end CollatzConjecture.Ceiling.OddRankInterior

namespace CollatzConjecture.Ceiling.OddRankInterior
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier CappedParentBalance OddTableSquare MovingOddLevels OddGenerationRows IntegerTritTrace SameOddDateMass HarmonicLevels AdjacentGenerationBalance MedianGenerationBalance OddBoundaryTransfer OddEndpointTest OddThresholdGain OddEndpointLocalization OddRankCriterion OddRaySegment OddSegmentCriterion
open RayAccounting (clock_reach clock_injective)
open FourthLevelFlux (scale scale_pos)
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

/-- The order characterization of convergence at the half-date rank. -/
theorem cord_half_limit (p : DensityList f) (e : 0 < ε) :
    ∀ᶠ n in atTop,
      WeltFirst n ((n+2)/2) (scale/2 * warpForeign f + ε) ∧
      ¬WeltFirst n ((n+2)/2) (scale/2 * warpForeign f - ε) := by
  obtain ⟨d,h⟩ := cord_upper p e
  have v := cord_lower_event p (silk_small.trans (by norm_num : (1:ℝ) ≤ 8)) e
  filter_upwards [h,v,eventually_ge_atTop (2*d)] with n a b k
  exact ⟨a _ (by omega),b _ (cord_half n)⟩

def CordHalf := ∀ ε : ℝ, 0 < ε → ∀ N, ∃ n ≥ N, WeltFirst n ((n+2)/2) ε

theorem cord_test : CordHalf ↔ NoNontrivialCycle := by
  obtain ⟨f,p⟩ := density_list
  rw [← felt_cycle_iff p]
  constructor
  · intro h
    by_contra v
    have e := mul_pos (half_pos scale_pos) (lt_of_le_of_ne (felt_foreign_nn p) (Ne.symm v))
    obtain ⟨N,k⟩ := eventually_atTop.1 (cord_half_limit p (half_pos e))
    obtain ⟨n,l,u⟩ := h _ (half_pos e) N
    exact (k n l).2 (by rw [sub_half];exact u)
  intro v ε e N
  obtain ⟨n,a,b,_⟩ := ((eventually_ge_atTop N).and (cord_half_limit p e)).exists
  rw [v,mul_zero,zero_add] at b
  exact ⟨n,a,b⟩

end CollatzConjecture.Ceiling.OddRankInterior
