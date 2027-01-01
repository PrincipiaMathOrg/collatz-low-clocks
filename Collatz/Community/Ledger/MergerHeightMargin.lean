import Collatz.Community.Ledger.MergerHeightThreshold
import Collatz.Community.Ledger.InwardBalance
import Collatz.Community.Ledger.RayAccounting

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
# Integer excursion tests for the parent inequality at 4

For any given finite list of targets through K, full saturation of the
density of successful heights is unnecessary. The landing graph gives a
positive tolerance. Either test can use any single fixed binary depth k.
Its sample sizes must be unbounded.

* aster_read counts the starts in the same column whose futures stay
  strictly under its height yet miss 1. This detects a different cycle.
* aster_one uses only the successful heights in MergerHeightThreshold.
* aster_two distinguishes the other cycles from the remaining shortfall.
* aster_test and aster_split_test. Both conditions, required for every
  K at some depth depending on K, are equivalent to Collatz.

No cofinal lower bound or new verified target range is claimed.
-/

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma active_width_pos (g : Width K (active R) L) (r : 1 ≤ R) : 0 < L := by
  have a : 1 ∈ active R := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have h : FreeSet K {1} := by
    intro x hx y hy _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  change 1 ≤ L
  simpa using g {1} (singleton_subset_iff.mpr a) h

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma aster_total (p : DensityList f) :
    1-f 1 = escapeRate + otherRate := by
  have t := (escape_law.add other_fraction)
  have w : Tendsto (fun N => 1-densitiesAt N 1) atTop (𝓝 (1-f 1)) :=
    tendsto_const_nhds.sub (p 1)
  refine tendsto_nhds_unique w (t.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with N h
  rw [← miss_sample h,← total_norm,← total_norm,← add_div,total,total,total,
    ← sum_add_distrib]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => ?_)
  by_cases a : One x
  · simp [Other,Miss,a,home_bounded a,flag]
  by_cases b : Bounded x <;> simp [Other,Miss,a,b,flag]

lemma aster_calm : Calm Other :=
  late_shift (fun _ => (CommonOrbitPower.flag_bounds _).1) (fun _ => (CommonOrbitPower.flag_bounds _).2) 0
    (fun x _ => congrArg flag (propext (other_stays x)))

lemma aster_other_nonneg : 0 ≤ otherRate :=
  (calm_density aster_calm other_fraction).1

lemma aster_both (h : FiniteAway (Common x y)) : Other x ∧ Other y := by
  have f : Common y x = Common x y := by
    ext z
    exact and_comm
  exact ⟨(common_away.mp h).2,(common_away.mp (f.symm ▸ h)).2⟩

lemma aster_finite (g : CommonLaw μ) : μ FiniteAway ≤ otherRate^2 := by
  refine le_of_tendsto_of_tendsto' (g.at_event FiniteAway) (other_fraction.pow 2) fun N => ?_
  rw [observation,sq,← pairFraction_rect]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine sum_le_sum fun i _ => ?_
  exact positiveStartsFraction_mono (fun _ q => aster_both q) N

lemma aster_infinite (g : CommonLaw μ) : μ Set.Infinite ≤ escapeRate^2 := by
  refine le_of_tendsto_of_tendsto' (g.at_event Set.Infinite) (escape_law.pow 2) fun N => ?_
  rw [observation,sq,← pairFraction_rect]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine sum_le_sum fun i _ => ?_
  exact positiveStartsFraction_mono (fun _ q => both_escape q) N

theorem aster_margin (p : DensityList f) (l : 4 ≤ K) :
    (reduced K:ℝ)*targetExcess K f + f 1 ^ 2 ≤
      (reduced K:ℝ)*(escapeRate^2 + 2*otherRate^2) := by
  obtain ⟨μ,g⟩ := common_law
  have t := matching_variation p g l
  rw [same_density p] at t
  have v := aster_finite g
  rw [tarn_gates g] at v
  have z : obstruction μ ≤ escapeRate^2 + 2*otherRate^2 := by
    unfold obstruction
    linarith only [v,CommonOrbitPower.event_nonneg g BareCycle,aster_infinite g]
  linarith only [t,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (reduced K))]

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Count a different cycle only if the entire future after the new
height stays strictly below that height. Success at 1 is excluded. -/
noncomputable def asterClosed (N : ℕ) :=
  (Icc 1 N).filter fun x => SorrelBand N x ∧ OtherAt (2*x-1) x

noncomputable def asterPart (N t : ℕ) :=
  (cloverSet N t).filter fun x => OtherAt (2*x-1) x

lemma aster_sub (N t : ℕ) : asterPart N t ⊆ asterClosed N := by
  intro x g
  obtain ⟨a,r⟩ := mem_filter.mp g
  obtain ⟨b,h,_⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨b,h,r⟩

lemma aster_drop {J Y₀ : ℕ} (p : ExactRows N J L Y₀ S) (l : L ≤ t) (u : t*L ≤ N) :
    (asterClosed N).card ≤ (asterPart N t).card + S.card := by
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro x g
  by_cases b : x ∈ S
  · exact mem_union_right _ b
  obtain ⟨a,q,h⟩ := mem_filter.mp g
  exact mem_union_left _ (mem_filter.mpr
    ⟨(clover_rises p l u a b).mpr ⟨q,fun i _ => h.1 i⟩,h⟩)

noncomputable def asterRate (N : ℕ) := 6*((asterClosed N).card:ℝ)/(N:ℝ)

lemma aster_unweighted (w : RidgePlan id T₁) (e : 0 < ε) :
    ∀ᶠ N in atTop, |asterRate N -
      6 * (vetchDensity N (T₁ N) * cloverRead N (T₁ N) OtherAt)| ≤ ε := by
  obtain ⟨J,Y,g⟩ := simultaneous_heights (ε/6) (by positivity)
  obtain ⟨L,B,_,t⟩ := g J le_rfl
  obtain ⟨c,h,D,_,q⟩ := clover_positive
  filter_upwards [w.grows.eventually (eventually_ge_atTop D),w.thin D,q,
    w.grows.eventually (eventually_ge_atTop L),w.thin L,eventually_ge_atTop B,
    eventually_gt_atTop 0] with N u v a l r b y
  have f : 0 < ((cloverSet N (T₁ N)).card:ℝ) :=
    lt_of_lt_of_le (by positivity) (a _ u v)
  have z : 6 * (vetchDensity N (T₁ N) * cloverRead N (T₁ N) OtherAt) =
      6 * ((asterPart N (T₁ N)).card:ℝ) / N := by
    rw [asterPart,cloverRead,vetchDensity]
    field_simp
  have m : 0 < (N:ℝ) := by positivity
  obtain ⟨E,_,k,s⟩ := t N b
  have i := (Nat.cast_le (α:=ℝ)).mpr (aster_drop s l r)
  rw [Nat.cast_add] at i
  have j := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (aster_sub N (T₁ N)))
  rw [z,asterRate,← sub_div,abs_div,abs_of_pos m,div_le_iff₀ m,abs_le]
  constructor <;> linarith only [i,j,k,mul_pos e m]

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

theorem aster_read :
    Tendsto asterRate atTop (𝓝 (vetchConstant * otherRate)) := by
  have t := clover_limit ridge_sqrt aster_calm
    (calm_density aster_calm other_fraction) other_reads
  have g := ((vetch_density ridge_sqrt).mul t).const_mul (6:ℝ)
  rw [show 6*(vetchConstant/6*otherRate) = vetchConstant*otherRate by ring] at g
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [aster_unweighted ridge_sqrt (half_pos e),
    Metric.tendsto_nhds.mp g (ε/2) (half_pos e)] with N h k
  rw [Real.dist_eq] at k ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h k).trans_eq (add_halves ε))

lemma aster_sign (p : DensityList f) (l : 4 ≤ K)
    (q : (reduced K:ℝ) * (escapeRate^2 + 2*otherRate^2) ≤ f 1 ^ 2) :
    targetExcess K f ≤ 0 := by
  have r : 0 < (reduced K:ℝ) := Nat.cast_pos.mpr (active_width_pos (reduced_width K) (by omega))
  apply nonpos_of_mul_nonpos_right _ r
  linarith only [q,aster_margin p l]

lemma aster_single (p : DensityList f) (l : 4 ≤ K)
    (q : 2 * (reduced K:ℝ) * (1-f 1)^2 ≤ f 1^2) : targetExcess K f ≤ 0 := by
  apply aster_sign p l
  rw [aster_total p] at q
  refine le_trans ?_ q
  rw [mul_comm (2:ℝ) (reduced K:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith only [sq_nonneg escapeRate,mul_nonneg escapeRate_nonneg aster_other_nonneg]

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

noncomputable def asterWords (k : ℕ) :=
  ((Icc 1 (2^k)).filter (VetchGood k)).card

/-- All arithmetic in the finite test is on naturals. A surplus costs zero. -/
def AsterTest (L B H J N : ℕ) : Prop :=
  L * ((N*B-H-J)^2 + 2*J^2) ≤ H^2

noncomputable def asterCost (L : ℕ) (b x y : ℝ) :=
  (L:ℝ) * ((max (b-x-y) 0)^2 + 2*y^2)

lemma aster_cast (b : B * Z = (s:ℝ)) (x : X * Z = (u:ℝ)) (y : Y * Z = (v:ℝ))
    (p : 0 < Z) : max (B-X-Y) 0 * Z = ((s-u-v:ℕ):ℝ) := by
  rw [max_mul_of_nonneg _ _ p.le,zero_mul,sub_mul,sub_mul,b,x,y,Nat.sub_sub]
  by_cases a : u+v ≤ s
  · rw [Nat.cast_sub a,Nat.cast_add,← sub_add_eq_sub_sub]
    exact max_eq_left (sub_nonneg.mpr (by exact_mod_cast a))
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge a),Nat.cast_zero,← sub_add_eq_sub_sub]
  exact max_eq_right (sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge a)))

lemma aster_scale (b : B * Z = ((N*s:ℕ):ℝ)) (x : X * Z = (u:ℝ)) (y : Y * Z = (v:ℝ))
    (p : 0 < Z) : AsterTest L s u v N ↔ asterCost L B X Y ≤ X^2 := by
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos p),asterCost,mul_assoc,add_mul,mul_assoc (2:ℝ),
    ← mul_pow,← mul_pow,← mul_pow,aster_cast b x y p,x,y]
  unfold AsterTest
  norm_cast

lemma aster_base (N k : ℕ) :
    vetchShare k * ((2:ℝ)^k * N) = ((N*asterWords k:ℕ):ℝ) := by
  rw [vetchShare,← mul_assoc,div_mul_cancel₀ _ (by positivity),vetchCount,
    asterWords,Nat.cast_mul,mul_comm]

lemma aster_votes (h : 0 < N) (k n : ℕ) :
    6*(n:ℝ)/N * ((2:ℝ)^k * N) = ((6*2^k*n:ℕ):ℝ) := by
  push_cast
  field_simp

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

def AsterSamples (L k : ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ N ≥ M, AsterTest L (asterWords k) (6*2^k*(vetchHome N).card) (6*2^k*D N) N

lemma aster_at (h : 0 < N) (D : ℕ → ℕ) (L k : ℕ) :
    AsterTest L (asterWords k) (6*2^k*(vetchHome N).card) (6*2^k*D N) N ↔
      asterCost L (vetchShare k) (vetchRead N) (6*(D N:ℝ)/N) ≤ vetchRead N ^ 2 :=
  aster_scale (aster_base N k) (aster_votes h k _) (aster_votes h k _) (by positivity)

lemma aster_cost_limit (L k : ℕ) (p : DensityList f)
    (q : Tendsto (fun N => 6*(D N:ℝ)/N) atTop (𝓝 (vetchConstant*Y))) :
    Tendsto (fun N => asterCost L (vetchShare k) (vetchRead N) (6*(D N:ℝ)/N))
      atTop (𝓝 (asterCost L (vetchShare k) (vetchConstant*f 1) (vetchConstant*Y))) := by
  have t := (tendsto_const_nhds (x:=vetchShare k)).sub (vetch_read p) |>.sub q
  exact ((((t.max tendsto_const_nhds).pow 2).add ((q.pow 2).const_mul 2))).const_mul (L:ℝ)

lemma aster_cofinal (p : DensityList f)
    (q : Tendsto (fun N => 6*(D N:ℝ)/N) atTop (𝓝 (vetchConstant*Y)))
    (u : 0 ≤ 1-f 1-Y) (g : AsterSamples L k D) :
    (L:ℝ)*((1-f 1-Y)^2+2*Y^2) ≤ f 1 ^ 2 := by
  have z : asterCost L (vetchShare k) (vetchConstant*f 1) (vetchConstant*Y) ≤
      (vetchConstant*f 1)^2 := by
    refine le_of_tendsto_of_tendsto_of_frequently
      (aster_cost_limit L k p q) ((vetch_read p).pow 2) (frequently_atTop.mpr ?_)
    intro M
    obtain ⟨N,l,h⟩ := g (M+1)
    exact ⟨N,by omega,(aster_at (by omega : 0 < N) D L k).mp h⟩
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos vetch_positive)).mp
  rw [← mul_pow]
  refine le_trans ?_ z
  rw [asterCost,mul_left_comm,mul_add,mul_left_comm _ (2:ℝ),← mul_pow,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_left
  refine pow_le_pow_left₀ (mul_nonneg vetch_positive.le u) ?_ 2
  linarith only [(vetch_interval k).2, le_max_left
      (vetchShare k-vetchConstant*f 1-vetchConstant*Y) 0]

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma aster_zero :
    Tendsto (fun N : ℕ => 6*(((fun _ : ℕ => 0) N:ℕ):ℝ)/N)
      atTop (𝓝 (vetchConstant*0)) := by
  simp only [Nat.cast_zero,mul_zero,zero_div]
  exact tendsto_const_nhds

/-- At fixed K the one-count test can use any single finite depth k.
The sample sizes satisfying the inequality must be unbounded. -/
theorem aster_one (p : DensityList f) (l : 4 ≤ K)
    (g : AsterSamples (2*reduced K) k (fun _ => 0)) :
    targetExcess K f ≤ 0 := by
  have a : 0 ≤ 1-f 1-0 := by
    rw [aster_total p,sub_zero]
    exact add_nonneg escapeRate_nonneg aster_other_nonneg
  have h := aster_cofinal p aster_zero a g
  apply aster_single p l
  simpa only [Nat.cast_mul,Nat.cast_ofNat,sub_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] using h

/-- The two-count version charges a strict return to the high level
in the remaining deficit. Only cycles strictly below it are priced twice. -/
theorem aster_two (p : DensityList f) (l : 4 ≤ K)
    (g : AsterSamples (reduced K) k (fun N => (asterClosed N).card)) :
    targetExcess K f ≤ 0 := by
  have a : 1-f 1-otherRate = escapeRate := by rw [aster_total p,add_sub_cancel_right]
  have h := aster_cofinal p (Y:=otherRate) (D:=fun N => (asterClosed N).card)
    aster_read (by rw [a];exact escapeRate_nonneg) g
  rw [a] at h
  exact aster_sign p l h

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma aster_reverse (p : DensityList f) (h : f 1 = 1)
    (q : Tendsto (fun N => 6*(D N:ℝ)/N) atTop (𝓝 (vetchConstant*0))) (L : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      AsterTest L (asterWords k) (6*2^k*(vetchHome N).card) (6*2^k*D N) N := by
  let c := vetchConstant
  have t : Tendsto (fun k => asterCost L (vetchShare k) (c*f 1) (c*0))
      atTop (𝓝 0) := by
    have g : Tendsto (fun k => asterCost L (vetchShare k) (c*f 1) (c*0))
        atTop (𝓝 (asterCost L c (c*f 1) (c*0))) :=
      (((((vetch_tends.sub tendsto_const_nhds).sub tendsto_const_nhds).max
        tendsto_const_nhds).pow 2).add ((tendsto_const_nhds.pow 2).const_mul 2)).const_mul _
    rwa [show asterCost L c (c*f 1) (c*0) = 0 by simp [asterCost,h]] at g
  have u : 0 < (c*f 1)^2 := by rw [h,mul_one];exact sq_pos_of_pos vetch_positive
  filter_upwards [t.eventually (gt_mem_nhds u)] with k b
  filter_upwards [eventually_gt_atTop 0,
    (((vetch_read p).pow 2).sub (aster_cost_limit L k p q)).eventually
      (lt_mem_nhds (sub_pos.mpr b))] with N a e
  exact (aster_at a D L k).mpr (sub_pos.mp e).le

lemma aster_reverse_samples (p : DensityList f) (h : f 1 = 1)
    (q : Tendsto (fun N => 6*(D N:ℝ)/N) atTop (𝓝 (vetchConstant*0))) (L : ℕ) :
    ∃ k, AsterSamples L k D := by
  obtain ⟨k,e⟩ := (aster_reverse p h q L).exists
  exact ⟨k,frequently_atTop.mp e.frequently⟩

end CollatzConjecture.Ceiling.MergerHeightMargin

namespace CollatzConjecture.Ceiling.MergerHeightMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower DiagonalVisibility CertifiedTargetMargin BulkComponentLaw AllComponentSquares BareCycleBalance ConditionalCeilingLaw OctaveAgreementVariation OctaveMergerLaw SelectedCeilingLaw SuccessorMergerLaw SuccessorUnitCount MergerHeightThreshold
open InwardBalance (matching_variation escapeRate otherRate escapeRate_nonneg escape_law other_fraction other_stays home_bounded)
open RayAccounting (both_escape)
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma aster_all (p : DensityList f)
    (z : ∀ K ≥ 4, targetExcess K f ≤ 0) :
    ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  apply (target_test p).mp
  intro K
  exact sub_nonpos.mp ((CommonOrbitPower.excess_mono_list f (le_max_right 4 K)).trans
    (z _ (le_max_left 4 K)))

theorem aster_test :
    (∀ K ≥ 4, ∃ k : ℕ, AsterSamples (2*reduced K) k (fun _ => 0)) ↔
    ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    apply aster_all p
    intro K l
    obtain ⟨k,g⟩ := h K l
    exact aster_one p l g
  intro h K _
  exact aster_reverse_samples p ((clover_full p).mpr h) aster_zero _

theorem aster_split_test :
    (∀ K ≥ 4, ∃ k : ℕ, AsterSamples (reduced K) k (fun N => (asterClosed N).card)) ↔
    ∀ n : ℕ, n > 0 → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨f,p⟩ := density_list
  constructor
  · intro h
    apply aster_all p
    intro K l
    obtain ⟨k,g⟩ := h K l
    exact aster_two p l g
  intro h K _
  have g := (clover_full p).mpr h
  have t : otherRate = 0 := by
    linarith only [aster_total p,g,escapeRate_nonneg,aster_other_nonneg]
  exact aster_reverse_samples p g (D:=fun N => (asterClosed N).card)
    (by have r := aster_read; rw [t] at r; exact r) _

end CollatzConjecture.Ceiling.MergerHeightMargin
