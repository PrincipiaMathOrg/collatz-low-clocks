import Collatz.Community.Ledger.SimultaneousRecordTail
import Collatz.Community.Ledger.TiltedRecordUpper
import Collatz.Community.Ledger.ClippedComponentMass
import Collatz.Community.Ledger.InwardBalance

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
Separate sample maxima for every escaping component and every gate into a cycle.
The sum of their 19/20 powers is finite, without an external image estimate.
Use the first retained nonperiodic stop and pay each such stop at most once.
This controls the combined mass of the small labels, leaving their maximum open.
-/

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


/-- Only closure up to the last nonperiodic site is needed. -/
def CamelineClass (P : ℕ → Prop) :=
  ∀ x, 0 < x → P x → ¬Cyclic x ∧
    ∀ t, ¬Cyclic (shortcutStep^[t] x) → P (shortcutStep^[t] x)

lemma cameline_slope : CoutilSlope boltonC := by
  refine ⟨bolton_gap.pos,bolton_gap.short,?_⟩
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/1000000) by norm_num) 150
  rw [show (1:ℝ)+ -(1/1000000) = boltonC by norm_num [boltonC]] at v
  exact le_trans (by norm_num) v

/-- Assign a retained member of the same class. The date may be zero. -/
lemma cameline_stop (h : CamelineClass P) (a : 0 < x) (q : P x) :
    ∃ y, 0 < y ∧ y ≤ x ∧ P y ∧ BoltonUnion boltonC y ∧ CoutilVisit boltonC y x := by
  have c := cameline_slope.pos
  have d := cameline_slope.short
  obtain ⟨t,y,w⟩ := camlet_first c d (fun u => ¬Cyclic u) (fun _ _ => True) x
  have r : 0 < y := by
    have e := lower_clock x t
    rw [w.endpt] at e
    exact Nat.pos_of_ne_zero fun p => by rw [p,mul_zero] at e;omega
  have g : ¬Cyclic y := by
    rcases (w.profile (fun i u f b => f (burlap_cyclic b _)) c d).1 with l|l
    · have e := w.endpt
      rw [l,Function.iterate_zero_apply] at e
      exact e ▸ (h x a q).1
    exact l
  have b : P y := by
    rw [← w.endpt] at g ⊢
    exact (h x a q).2 t g
  refine ⟨y,r,(w.record camlet_all c d).start,b,?_,t,w.endpt,coutil_first camlet_all c d w r⟩
  refine ⟨boltonC,fun u => ¬Cyclic u,le_rfl,fun _ e => not_not.mp e,?_⟩
  rintro ⟨i,p,_,v,z⟩
  exact w.stop ⟨i,p,trivial,v,z⟩

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


noncomputable def camelineFactor (p : ℝ) := (2:ℝ)^(1-p)
noncomputable def camelineMass (p : ℝ) (y : ℕ) := ((1:ℝ)/y)^p

lemma cameline_pos (p : ℝ) : 0 < camelineFactor p := by
  unfold camelineFactor
  positivity

lemma cameline_ratio : camelineFactor (19/20) * boltonR < 1 := by
  apply lt_of_pow_lt_pow_left₀ 20 (by norm_num)
  rw [mul_pow,one_pow,camelineFactor,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [boltonR]

lemma cameline_site (v : 0 < x) (h : x ≤ 2^j) (q : α ≤ 1) :
    camelineMass α x ≤ camelineFactor α^j * ((1:ℝ)/x) := by
  have a : 0 < (x:ℝ) := by exact_mod_cast v
  have b : (x:ℝ) ≤ 2^j := by exact_mod_cast h
  have f := Real.rpow_le_rpow a.le b (sub_nonneg.mpr q)
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm (j:ℝ),Real.rpow_mul_natCast
    (by norm_num)] at f
  rw [camelineMass,Real.div_rpow (by norm_num) a.le,Real.one_rpow,one_div,
    ← Real.rpow_neg a.le,show -α = 1-α-1 by ring,Real.rpow_sub_one a.ne',
    camelineFactor,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right f a.le

lemma cameline_octave (a : BoltonRate C ρ B) (q : α ≤ 1)
    (u : ∀ y ∈ S, 0 < y ∧ BoltonUnion C y) (j : ℕ) :
    (∑ y ∈ S with Nat.log 2 y = j, camelineMass α y) ≤
      B*camelineFactor α * (camelineFactor α*ρ)^j := by
  let G := S.filter fun y => Nat.log 2 y = j
  have b (y : ℕ) (h : y ∈ G) : 2^j ≤ y ∧ y < 2^(j+1) := by
    obtain ⟨v,rfl⟩ := mem_filter.mp h
    exact ⟨Nat.pow_log_le_self _ (u y v).1.ne',Nat.lt_pow_succ_log_self (by decide) y⟩
  have k := a.2 (S:=G) (fun y h => (b y h).1) (fun y h => (u y (mem_filter.mp h).1).2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left k (pow_nonneg (cameline_pos α).le (j+1))).trans_eq
    (by rw [pow_succ,mul_pow]; ring))
  rw [targetFee,mul_sum]
  exact sum_le_sum fun y h => cameline_site (u y (mem_filter.mp h).1).1 (b y h).2.le q

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


lemma cameline_series (v : 0 ≤ ρ) (r : ρ < 1) (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1)*ρ^j) ≤ 1/(1-ρ)^2 := by
  have g : (∑ j ∈ range n, ((j:ℝ)+1)*ρ^j)*(1-ρ)^2 =
      1-(1+(n:ℝ)*(1-ρ))*ρ^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ,Nat.cast_succ]
      ring
  have f := sub_pos.mpr r
  rw [le_div_iff₀ (by positivity),g]
  exact sub_le_self _ (by positivity)

noncomputable def camelineWeight (α : ℝ) (y : ℕ) :=
  ((Nat.log 2 y:ℝ)+1)*camelineMass α y

lemma cameline_nn (α : ℝ) (y : ℕ) : 0 ≤ camelineMass α y := by
  unfold camelineMass
  positivity

theorem cameline_weight (a : BoltonRate C ρ B) (v : 0 ≤ ρ)
    (q : α ≤ 1) (r : camelineFactor α*ρ < 1) (u : ∀ y ∈ S, 0 < y ∧ BoltonUnion C y) :
    (∑ y ∈ S, camelineWeight α y) ≤ B*camelineFactor α*(1/(1-camelineFactor α*ρ)^2) := by
  let L := S.sup (Nat.log 2)+1
  have h (y) (e : y ∈ S) : Nat.log 2 y ∈ range L :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Nat.log 2) e))
  have b := a.1
  have c := cameline_pos α
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cameline_series (mul_nonneg c.le v) r L)
    (by positivity : 0 ≤ B*camelineFactor α))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have z := mul_le_mul_of_nonneg_left (cameline_octave a q u j)
    (by positivity : 0 ≤ (j:ℝ)+1)
  rw [mul_sum] at z
  refine le_trans ?_ (z.trans_eq (by ring))
  exact sum_le_sum fun y e => by rw [camelineWeight,(mem_filter.mp e).2]

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


noncomputable def camelineSites (P : ℕ → Prop) (N : ℕ) :=
  (Icc 1 N).filter (fun y => P y ∧ BoltonUnion boltonC y)

lemma cameline_sites : y ∈ camelineSites P N ↔
    0 < y ∧ y ≤ N ∧ P y ∧ BoltonUnion boltonC y := by
  simp only [camelineSites,mem_filter,mem_Icc,and_assoc]
  rfl

lemma cameline_rate (P : ℕ → Prop) (N : ℕ) :
    (↑((Icc 1 N).filter P).card : ℝ)/N = positiveStartsFraction P N := by
  have t : Icc 1 N = Ico 1 (N+1) := by ext;simp
  rw [← sum_boole,t,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [sum_boole,positiveStartsFraction,add_comm 1]

/-- Every sample, including the initial point and without an error on multiples of three. -/
theorem cameline_class :
    ∃ B : ℝ, 0 < B ∧ ∀ {P : ℕ → Prop}, CamelineClass P →
      ∀ N, positiveStartsFraction P N ≤ B*targetFee (camelineSites P N) := by
  obtain ⟨B,b,v⟩ := coutil_visit cameline_slope
  refine ⟨B,b,?_⟩
  intro P p N
  rw [← cameline_rate]
  rcases N.eq_zero_or_pos with rfl|u
  · rw [Nat.cast_zero,div_zero]
    exact mul_nonneg b.le (targetFee_nn _)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  let U := camelineSites P N
  let f (y : ℕ) := (Icc 1 N).filter (CoutilVisit boltonC y)
  have s : (Icc 1 N).filter P ⊆ U.biUnion f := by
    intro x hx
    obtain ⟨h,q⟩ := mem_filter.mp hx
    obtain ⟨y,a,r,w,k,e⟩ := cameline_stop p (mem_Icc.mp h).1 q
    exact mem_biUnion.mpr ⟨y,cameline_sites.mpr
      ⟨a,r.trans (mem_Icc.mp h).2,w,k⟩,mem_filter.mpr ⟨h,e⟩⟩
  have d := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans card_biUnion_le)
  rw [Nat.cast_sum] at d
  refine d.trans ?_
  rw [targetFee,mul_sum,sum_mul]
  refine sum_le_sum fun y hy => ?_
  have h := (cameline_sites.mp hy).1
  have a := v N y h (f y) (filter_subset ..) fun x e => (mem_filter.mp e).2
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact a

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


lemma cameline_subadd {ι : Type*} (q : 0 < α) (r : α ≤ 1) (I : Finset ι)
    (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) : (∑ i ∈ I, f i)^α ≤ ∑ i ∈ I, (f i)^α := by
  induction I using Finset.induction_on with
  | empty => simp [Real.zero_rpow q.ne']
  | @insert i I m ih =>
    rw [sum_insert m,sum_insert m]
    exact (Real.rpow_add_le_add_rpow (h i) (sum_nonneg fun j _ => h j) q.le r).trans
      (add_le_add_right ih _)

lemma cameline_dom (P : ℕ → Prop) (N : ℕ) (b : 0 < B) (q : 0 < α) (r : α ≤ 1)
    (u : positiveStartsFraction P N ≤ B*targetFee (camelineSites P N)) :
    positiveStartsFraction P N^α ≤ B^α*(∑ y ∈ camelineSites P N, camelineWeight α y) := by
  have v : 0 ≤ positiveStartsFraction P N := by unfold positiveStartsFraction;positivity
  have g : 0 ≤ targetFee (camelineSites P N) := targetFee_nn _
  refine (Real.rpow_le_rpow v u q.le).trans ?_
  rw [Real.mul_rpow b.le g]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (cameline_subadd q r _ (fun y : ℕ => (1:ℝ)/y) (fun _ => by positivity)).trans ?_
  exact sum_le_sum fun y _ => le_mul_of_one_le_left (cameline_nn α y)
    (by have := Nat.cast_nonneg (Nat.log 2 y) (α:=ℝ);linarith)

def CamelineFamily {ι : Type*} (I : Finset ι) (P : ι → ℕ → Prop) :=
  (∀ i ∈ I, CamelineClass (P i)) ∧ ∀ i ∈ I, ∀ j ∈ I, ∀ x, 0 < x → P i x → P j x → i = j

lemma cameline_disjoint {ι : Type*} {I : Finset ι} {P : ι → ℕ → Prop}
    (h : CamelineFamily I P) (f : ι → ℕ) :
    (↑I : Set ι).PairwiseDisjoint (fun i => camelineSites (P i) (f i)) := by
  intro i hi j hj d
  refine disjoint_left.mpr fun x a b => d ?_
  exact h.2 i hi j hj x (cameline_sites.mp a).1
    (cameline_sites.mp a).2.2.1 (cameline_sites.mp b).2.2.1

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


/-- The list of classes, and a separate sample size per class, can all be chosen at once. -/
theorem cameline_maximal {ι : Type*} :
    ∃ B : ℝ, 0 < B ∧ ∀ {I : Finset ι} {P : ι → ℕ → Prop}, CamelineFamily I P →
      ∀ f : ι → ℕ, (∑ i ∈ I, positiveStartsFraction (P i) (f i) ^ (19/20:ℝ)) ≤ B := by
  obtain ⟨D,a,h⟩ := cameline_class
  obtain ⟨G,g⟩ := bolton_tail bolton_gap
  have b := g.1
  have c := cameline_pos (19/20)
  have p := sub_pos.mpr cameline_ratio
  refine ⟨D^(19/20:ℝ)*(G*camelineFactor (19/20)*(1/(1-camelineFactor (19/20)*boltonR)^2)),
    by positivity,?_⟩
  intro I P v f
  let S := I.biUnion fun i => camelineSites (P i) (f i)
  have u (y) (e : y ∈ S) : 0 < y ∧ BoltonUnion boltonC y := by
    obtain ⟨i,_,w⟩ := mem_biUnion.mp e
    exact ⟨(cameline_sites.mp w).1,(cameline_sites.mp w).2.2.2⟩
  have z := cameline_weight g bolton_gap.positive.le (by norm_num) cameline_ratio u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ D^(19/20:ℝ)))
  unfold S
  rw [sum_biUnion (cameline_disjoint v f),mul_sum]
  exact sum_le_sum fun i e =>
    cameline_dom _ _ a (by norm_num) (by norm_num) (h (v.1 i e) _)

/-- Mass on small frequencies. The bound also applies after a separate choice of sample per class. -/
lemma cameline_small {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (u : ∀ i ∈ I, 0 ≤ f i) (d : 0 ≤ δ)
    (h : ∀ i ∈ I, f i ≤ δ) :
    (∑ i ∈ I, f i) ≤ δ^((1:ℝ)/20) * ∑ i ∈ I, f i^(19/20:ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun i e => ?_
  rcases (u i e).eq_or_lt with q|q
  · rw [← q]
    positivity
  have z := Real.rpow_le_rpow q.le (h i e) (by norm_num : (0:ℝ) ≤ 1/20)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ f i ^ (19/20:ℝ)))
  rw [← Real.rpow_add q,show (1:ℝ)/20+19/20=1 by norm_num,Real.rpow_one]

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


noncomputable def camelinePeak (P : ℕ → Prop) := ⨆ N, positiveStartsFraction P N

lemma cameline_fraction (P : ℕ → Prop) (N : ℕ) :
    0 ≤ positiveStartsFraction P N ∧ positiveStartsFraction P N ≤ 1 := by
  unfold positiveStartsFraction
  refine ⟨by positivity,?_⟩
  rcases N.eq_zero_or_pos with rfl|u
  · simp
  rw [div_le_one (by positivity : 0 < (N:ℝ))]
  exact Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range _))

lemma cameline_le (P : ℕ → Prop) (N : ℕ) : positiveStartsFraction P N ≤ camelinePeak P :=
  le_ciSup (show BddAbove (Set.range (positiveStartsFraction P)) from
    ⟨1,by rintro _ ⟨i,rfl⟩;exact (cameline_fraction P i).2⟩) N

lemma cameline_nn_peak (P : ℕ → Prop) : 0 ≤ camelinePeak P :=
  (cameline_fraction P 0).1.trans (cameline_le P 0)

lemma cameline_select (P : ℕ → Prop) : ∃ N, camelinePeak P ≤ 2*positiveStartsFraction P N := by
  rcases (cameline_nn_peak P).eq_or_lt with h|h
  · exact ⟨0,h ▸ mul_nonneg (by norm_num) (cameline_fraction P 0).1⟩
  obtain ⟨i,u⟩ := exists_lt_of_lt_ciSup (f:=positiveStartsFraction P) (half_lt_self h)
  exact ⟨i,by change camelinePeak P/2 < _ at u;linarith only [u]⟩

/-- A summable majorant, even after taking a different sample supremum for each class. -/
theorem cameline_summable {ι : Type*} {P : ι → ℕ → Prop}
    (h : ∀ I, CamelineFamily I P) :
    Summable fun i => camelinePeak (P i) ^ (19/20:ℝ) := by
  obtain ⟨B,_,u⟩ := cameline_maximal (ι:=ι)
  choose f e using fun i => cameline_select (P i)
  refine summable_of_sum_le (c:=(2:ℝ)^(19/20:ℝ)*B)
    (fun i => Real.rpow_nonneg (cameline_nn_peak (P i)) _) (fun I => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u (h I) f) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow (by norm_num) (cameline_fraction _ _).1]
  exact Real.rpow_le_rpow (cameline_nn_peak _) (e i) (by norm_num)

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


/-- The sample sizes may grow at different speeds, with no uniform lower bound over labels. -/
theorem cameline_limit {ι : Type*} {P : ι → ℕ → Prop} {b : ι → ℝ}
    (h : ∀ I, CamelineFamily I P) (u : ∀ i, Tendsto (positiveStartsFraction (P i)) atTop (𝓝 (b i)))
    (f : ℕ → ι → ℕ) (g : ∀ i, Tendsto (fun n => f n i) atTop atTop) :
    Tendsto (fun n => ∑' i, |positiveStartsFraction (P i) (f n i)-b i|^(19/20:ℝ))
      atTop (𝓝 0) := by
  have t := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) (cameline_summable h)
    (f:=fun n i => |positiveStartsFraction (P i) (f n i)-b i|^(19/20:ℝ))
    (g:=fun _ => (0:ℝ))
  have p (i) : Tendsto (fun n => |positiveStartsFraction (P i) (f n i)-b i|^(19/20:ℝ))
      atTop (𝓝 0) := by
    have d := (((u i).comp (g i)).sub_const (b i)).abs
    rw [sub_self,abs_zero] at d
    simpa only [Real.zero_rpow (by norm_num : (19/20:ℝ) ≠ 0),Function.comp_apply] using
      d.rpow_const (p:=19/20) (Or.inr (by norm_num))
  have q (n : ℕ) (i : ι) :
      ‖|positiveStartsFraction (P i) (f n i)-b i|^(19/20:ℝ)‖ ≤ camelinePeak (P i) ^ (19/20:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |positiveStartsFraction (P i) (f n i)-b i|^(19/20:ℝ))]
    refine Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_,?_⟩) (by norm_num)
    · exact (sub_le_self _ (ge_of_tendsto' (u i) fun n => (cameline_fraction _ n).1)).trans
        (cameline_le _ _)
    · exact (sub_le_self _ (cameline_fraction _ _).1).trans
        (le_of_tendsto' (u i) (cameline_le _))
  simpa only [tsum_zero] using t p (Eventually.of_forall q)

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


/-- Clipping includes the whole mass below the threshold and one unit of the
threshold per larger class. Both contributions are controlled by the same sum. -/
noncomputable def camelineClip (δ a : ℝ) :=
  min a (max δ 0)/(max δ 0)^((1:ℝ)/20)

lemma cameline_clip (v : 0 ≤ X) (δ : ℝ) :
    0 ≤ camelineClip δ X ∧ camelineClip δ X ≤ (max δ 0)^(19/20:ℝ) ∧
    camelineClip δ X ≤ X^(19/20:ℝ) := by
  let d := max δ 0
  let a := min X d
  have g : 0 ≤ d := le_max_right ..
  have r : 0 ≤ a := le_min v g
  have p := min_le_right X d
  have h : camelineClip δ X ≤ a^(19/20:ℝ) := by
    rcases g.eq_or_lt with z|z
    · change a/d^((1:ℝ)/20) ≤ _
      rw [← z,Real.zero_rpow (by norm_num : (1:ℝ)/20 ≠ 0),div_zero]
      exact Real.rpow_nonneg r _
    change a/d^((1:ℝ)/20) ≤ _
    rw [div_le_iff₀ (by positivity)]
    rcases r.eq_or_lt with j|j
    · rw [← j];positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow r p (by norm_num : (0:ℝ) ≤ 1/20)) (by positivity))
    rw [← Real.rpow_add j,show (19:ℝ)/20+1/20=1 by norm_num,Real.rpow_one]
  exact ⟨div_nonneg r (Real.rpow_nonneg g _),h.trans (Real.rpow_le_rpow r p (by norm_num)),
    h.trans (Real.rpow_le_rpow r (min_le_left ..) (by norm_num))⟩

theorem cameline_clipped {ι : Type*} {P : ι → ℕ → Prop} (h : ∀ I, CamelineFamily I P) :
    Tendsto (fun δ => ∑' i, camelineClip δ (camelinePeak (P i))) (𝓝 0) (𝓝 0) := by
  have z : Tendsto (fun δ : ℝ => (max δ 0) ^ (19/20:ℝ)) (𝓝 0) (𝓝 0) := by
    have d : Tendsto (fun δ : ℝ => max δ 0) (𝓝 0) (𝓝 (max 0 0)) :=
      tendsto_id.max tendsto_const_nhds
    simpa only [max_self,Real.zero_rpow (by norm_num : (19/20:ℝ) ≠ 0)] using
      d.rpow_const (p:=19/20) (Or.inr (by norm_num))
  have v (i : ι) (δ : ℝ) := cameline_clip (cameline_nn_peak (P i)) δ
  have l (i : ι) : Tendsto (fun δ => camelineClip δ (camelinePeak (P i))) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
      (fun δ => (v i δ).1) (fun δ => (v i δ).2.1)
  have f := tendsto_tsum_of_dominated_convergence (𝓕:=𝓝 0) (cameline_summable h)
    (f:=fun δ i => camelineClip δ (camelinePeak (P i))) (g:=fun _ => (0:ℝ))
    l (Eventually.of_forall fun δ i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (v i δ).1];exact (v i δ).2.2)
  simpa only [tsum_zero] using f

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


abbrev CamelineRay := {a : ℕ // ¬Bounded a}
abbrev CamelineDoor := {a : ℕ // Door a}

def camelineRay (a : CamelineRay) (x : ℕ) := ridgeRoot x = a.val
def camelineDoor (a : CamelineDoor) (x : ℕ) := reachesTarget a.val x

lemma cameline_rays (I : Finset CamelineRay) : CamelineFamily I camelineRay := by
  refine ⟨?_,fun i _ j _ _ _ a b => Subtype.ext (a.symm.trans b)⟩
  intro i _ x _ h
  have v := ridge_true x
  rw [show ridgeRoot x = i.val from h] at v
  obtain ⟨z,u,p⟩ := common_nonempty.mpr v
  refine ⟨fun c => i.property ((ancestor_bounded p).mpr ((ancestor_bounded u).mp c.bounded)),?_⟩
  intro t _
  exact (ridge_same (same_ancestor (burlap_track x t))).symm.trans h

lemma cameline_door_after (d : Door a) (h : reachesTarget a x)
    (w : reachesTarget y x) (q : ¬Cyclic y) : reachesTarget a y := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := w
  rcases le_or_gt t s with p|p
  · exact ⟨s-t,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel p]⟩
  have g : reachesTarget (collatzStep^[t] x) (collatzStep (collatzStep^[s] x)) := by
    refine ⟨t-(s+1),?_⟩
    rw [← Function.iterate_succ_apply' collatzStep,← Function.iterate_add_apply,
      Nat.sub_add_cancel p]
  exact (q (d.2.forward g)).elim

lemma cameline_doors (I : Finset CamelineDoor) : CamelineFamily I camelineDoor := by
  refine ⟨?_,fun i _ j _ _ _ a b => Subtype.ext (door_unique i.property j.property a b)⟩
  intro i _ x _ h
  exact ⟨fun c => i.property.1 (c.forward h),fun t q =>
    cameline_door_after i.property h (burlap_track x t) q⟩

theorem cameline_peaks :
    (Summable fun i => camelinePeak (camelineRay i) ^ (19/20:ℝ)) ∧
    (Summable fun i => camelinePeak (camelineDoor i) ^ (19/20:ℝ)) :=
  ⟨cameline_summable cameline_rays,cameline_summable cameline_doors⟩

end CollatzConjecture.Ceiling.MaximalClassFrequencies

namespace CollatzConjecture.Ceiling.MaximalClassFrequencies
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass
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


/-- For escaping roots and individual entrances, with no ratio condition between the samples. -/
theorem cameline_both (h : DensityList f)
    (u : ℕ → CamelineRay → ℕ) (v : ℕ → CamelineDoor → ℕ)
    (p : ∀ i, Tendsto (fun n => u n i) atTop atTop)
    (q : ∀ i, Tendsto (fun n => v n i) atTop atTop) :
    Tendsto (fun n => ∑' i, |positiveStartsFraction (camelineRay i) (u n i)
      - ridgeMass i.val|^(19/20:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑' i, |positiveStartsFraction (camelineDoor i) (v n i)
      - f i.val|^(19/20:ℝ)) atTop (𝓝 0) := by
  have a (i : CamelineRay) :
      Tendsto (positiveStartsFraction (camelineRay i)) atTop (𝓝 (ridgeMass i.val)) := by
    unfold camelineRay
    exact coriander_density _
  have b (i : CamelineDoor) :
      Tendsto (positiveStartsFraction (camelineDoor i)) atTop (𝓝 (f i.val)) := by
    unfold camelineDoor
    have e := h i.val
    unfold predecessorFraction at e
    exact e
  exact ⟨cameline_limit (P:=camelineRay) (b:=fun i => ridgeMass i.val) cameline_rays a u p,
    cameline_limit (P:=camelineDoor) (b:=fun i => f i.val) cameline_doors b v q⟩

theorem cameline_tails :
    Tendsto (fun δ => ∑' i, camelineClip δ (camelinePeak (camelineRay i))) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun δ => ∑' i, camelineClip δ (camelinePeak (camelineDoor i))) (𝓝 0) (𝓝 0) :=
  ⟨cameline_clipped cameline_rays,cameline_clipped cameline_doors⟩

end CollatzConjecture.Ceiling.MaximalClassFrequencies
