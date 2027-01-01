import Collatz.Community.Ledger.ReciprocalParentComparison
import Collatz.Community.Ledger.SimultaneousRecordTail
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
# Truncating the reciprocal class squares at a polynomial height

For C = 999999/1000000, write W(M) = tiltStage C M for the two
class sums of squares from ReciprocalParentComparison. The labels
still use full orbits. This is a finite list, with no bound on
the time needed to classify its members.

* lappet_increment and lappet_limit give a sharp continuity bound:
  sqrt W can increase by at most sqrt(2) times the added reciprocal
  weight. In the pair kernel F, two agreements through x imply
  F(x,y) F(x,z) <= 2 F(y,z).
* lappet_bracket prices the limiting parent obstruction on both
  sides using the truncated W and the simultaneous record tail.
* lappet_margin and lappet_sign retain the actual graph reserve.
* lappet_threshold gives A > 0 such that for every sufficiently
  large n, any nonnegative target excess at 4 <= K <= 4^n forces
  4^n W(M) > A at every M >= 2^(20n). lappet_cofinal states the
  remaining sufficient upper bound, which is not proved here.

No numerical onset or new interval of certified starts is claimed.
-/

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

/-- Off the home basin the pair receives weight one or two according
to the common path. All meetings only on a cycle receive zero. -/
noncomputable def lappetKernel (x y : ℕ) :=
  tiltMatch tiltEscape x y + 2*tiltMatch Other x y

lemma lappet_stable (h : DenimJoint x y) :
    (tiltEscape x ↔ tiltEscape y) ∧ (Other x ↔ Other y) := by
  obtain ⟨z,_,u,v⟩ := h
  exact ⟨not_congr ((ancestor_bounded u).trans (ancestor_bounded v).symm),
    (denim_stable other_stable u).trans (denim_stable other_stable v).symm⟩

lemma lappet_off (h : ¬DenimJoint x y) : lappetKernel x y = 0 := by
  simp [lappetKernel,tiltMatch,flag,h]

lemma lappet_sym (x y : ℕ) : lappetKernel x y = lappetKernel y x := by
  by_cases h : DenimJoint x y
  · obtain ⟨u,v⟩ := lappet_stable h
    simp only [lappetKernel,tiltMatch,h,lawn_flip h,true_and,u,v]
  rw [lappet_off h,lappet_off (fun b => h (lawn_flip b))]

lemma lappet_bounds (x y : ℕ) : 0 ≤ lappetKernel x y ∧ lappetKernel x y ≤ 2 := by
  by_cases b : Bounded x
  · have g := tabby_range Other x y
    have r : tiltMatch tiltEscape x y = 0 := by simp [tiltMatch,flag,tiltEscape,b]
    rw [lappetKernel,r]
    constructor <;> linarith
  have g := tabby_range tiltEscape x y
  have r : tiltMatch Other x y = 0 := by simp [tiltMatch,flag,Other,b]
  rw [lappetKernel,r]
  constructor <;> linarith

lemma lappet_row (h : DenimJoint x y) : lappetKernel x z = lappetKernel y z := by
  have t : DenimJoint x z ↔ DenimJoint y z :=
    ⟨tabby_trans (lawn_flip h),tabby_trans h⟩
  obtain ⟨u,v⟩ := lappet_stable h
  simp only [lappetKernel,tiltMatch,t,u,v]

lemma lappet_triangle (x y z : ℕ) :
    lappetKernel x y * lappetKernel x z ≤ 2*lappetKernel y z := by
  by_cases h : DenimJoint x y
  · rw [lappet_row (z:=z) h]
    exact mul_le_mul_of_nonneg_right (lappet_bounds _ _).2 (lappet_bounds _ _).1
  rw [lappet_off h,zero_mul]
  exact mul_nonneg (by norm_num) (lappet_bounds _ _).1

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

noncomputable def lappetRow (A : Finset ℕ) (x : ℕ) :=
  ∑ y ∈ A, lappetKernel x y/(y:ℝ)

noncomputable def lappetTable (S A : Finset ℕ) :=
  ∑ x ∈ S, ∑ y ∈ A, lappetKernel x y/((x:ℝ)*y)

lemma lappet_stage (N : ℕ) (C : ℝ) :
    tiltStage C N = lappetTable (tiltList C tiltOpen N) (tiltList C tiltOpen N) := by
  simp only [tiltStage,lappetTable,lappetKernel,tiltTable,add_div,sum_add_distrib,
    mul_sum,mul_div_assoc]

lemma lappet_nonneg (S A : Finset ℕ) : 0 ≤ lappetTable S A := by
  unfold lappetTable
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    div_nonneg (lappet_bounds _ _).1 (by positivity)

lemma lappet_flip (S A : Finset ℕ) : lappetTable A S = lappetTable S A := by
  unfold lappetTable
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [lappet_sym,mul_comm]

lemma lappet_square (A : Finset ℕ) (x : ℕ) :
    lappetRow A x ^ 2 ≤ 2*lappetTable A A := by
  rw [lappetRow,sq,sum_mul,lappetTable,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [div_mul_div_comm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (lappet_triangle ..) (by positivity)

lemma lappet_cross (S A : Finset ℕ) :
    lappetTable S A ≤ Real.sqrt 2 * Real.sqrt (lappetTable A A) * targetFee S := by
  rw [← Real.sqrt_mul (by norm_num),targetFee,mul_sum,lappetTable]
  refine sum_le_sum fun x _ => ?_
  have h := Real.le_sqrt_of_sq_le (lappet_square A x)
  rw [← mul_div_assoc,mul_one]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (Nat.cast_nonneg x))
  rw [lappetRow,sum_div]
  exact sum_congr rfl fun y _ => by rw [div_div,mul_comm]

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lappet_trivial (S A : Finset ℕ) :
    lappetTable S A ≤ 2*targetFee S*targetFee A := by
  rw [mul_assoc,targetFee,targetFee,sum_mul,mul_sum,lappetTable]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [div_mul_div_comm,one_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (lappet_bounds _ _).2 (by positivity)

lemma lappet_split (l : S ⊆ A) (G : Finset ℕ) :
    lappetTable A G = lappetTable (A \ S) G + lappetTable S G := by
  unfold lappetTable
  exact (sum_sdiff l).symm

lemma lappet_expand (l : S ⊆ A) :
    lappetTable A A = lappetTable S S + 2*lappetTable (A \ S) S +
      lappetTable (A \ S) (A \ S) := by
  rw [lappet_split l,lappet_flip A (A \ S),lappet_split l (A \ S),
    lappet_flip A S,lappet_split l S,lappet_flip (A \ S) S]
  ring

theorem lappet_increment (l : S ⊆ A) :
    Real.sqrt (lappetTable A A) ≤
      Real.sqrt (lappetTable S S) + Real.sqrt 2 * targetFee (A \ S) := by
  have t := targetFee_nn (A \ S)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [lappet_expand l,add_sq,mul_pow,Real.sq_sqrt (lappet_nonneg S S),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [lappet_trivial (A \ S) (A \ S),lappet_cross (A \ S) S]

lemma lappet_mono (l : S ⊆ A) : lappetTable S S ≤ lappetTable A A := by
  rw [lappet_expand l]
  linarith only [lappet_nonneg (A \ S) S,lappet_nonneg (A \ S) (A \ S)]

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lappet_tail (g : BoltonRate C ρ Z) (p : 2^k ≤ M) (N : ℕ) :
    targetFee (tiltList C tiltOpen N \ tiltList C tiltOpen M) ≤ Z*ρ^k := by
  apply g.2
  · intro x l
    obtain ⟨e,u⟩ := mem_sdiff.mp l
    obtain ⟨f,_,q⟩ := tilt_list.mp e
    exact le_of_not_gt fun t => u (tilt_list.mpr ⟨f,t.le.trans p,q⟩)
  intro x l
  exact ⟨C,tiltOpen,le_rfl,tilt_transient.allow,(tilt_list.mp (mem_sdiff.mp l).1).2.2.2.2⟩

lemma lappet_finite (g : BoltonRate C ρ Z) (p : 2^k ≤ M) (l : M ≤ N) :
    Real.sqrt (tiltStage C M) ≤ Real.sqrt (tiltStage C N) ∧
    Real.sqrt (tiltStage C N) ≤ Real.sqrt (tiltStage C M) + Real.sqrt 2*(Z*ρ^k) := by
  rw [lappet_stage,lappet_stage]
  exact ⟨Real.sqrt_le_sqrt (lappet_mono (tilt_list_mono l)),
    (lappet_increment (tilt_list_mono l)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (lappet_tail g p N)
        (Real.sqrt_nonneg _)) _)⟩

theorem lappet_limit (c : TiltSlope C) (v : DescentPrices C X Y)
    (g : BoltonRate C ρ Z) (p : 2^k ≤ M) :
    Real.sqrt (tiltStage C M) ≤ Real.sqrt (tiltMagnet C) ∧
    Real.sqrt (tiltMagnet C) ≤ Real.sqrt (tiltStage C M) + Real.sqrt 2*(Z*ρ^k) := by
  obtain ⟨μ,h⟩ := common_law
  have t := (tilt_magnet c v h).1.sqrt
  constructor
  · exact ge_of_tendsto t ((eventually_ge_atTop M).mono fun _ d => (lappet_finite g p d).1)
  exact le_of_tendsto t ((eventually_ge_atTop M).mono fun _ d => (lappet_finite g p d).2)

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

variable {μ : (Set ℕ → Prop) → ℝ}

theorem lappet_bracket (c : TiltSlope C) (v : DescentPrices C X Y)
    (g : BoltonRate C ρ Z) (p : 2^k ≤ M) (h : CommonLaw μ) :
    X^2*tiltStage C M ≤ obstruction μ ∧
    obstruction μ ≤ Y^2*(Real.sqrt (tiltStage C M)+Real.sqrt 2*(Z*ρ^k))^2 := by
  obtain ⟨t,a,b⟩ := tilt_magnet c v h
  have n : ∀ i, 0 ≤ tiltStage C i := fun i => by rw [lappet_stage];exact lappet_nonneg ..
  have m : 0 ≤ tiltMagnet C := ge_of_tendsto' t n
  obtain ⟨l,u⟩ := lappet_limit c v g p
  constructor
  · have f := pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
    rw [Real.sq_sqrt (n M),Real.sq_sqrt m] at f
    exact (mul_le_mul_of_nonneg_left f (sq_nonneg _)).trans a
  have f := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [Real.sq_sqrt m] at f
  exact b.trans (mul_le_mul_of_nonneg_left f (sq_nonneg _))

theorem lappet_margin (c : TiltSlope C) (v : DescentPrices C X Y)
    (g : BoltonRate C ρ Z) (p : 2^k ≤ M) (w : DensityList f) (l : 4 ≤ K) :
    (reduced K:ℝ)*targetExcess K f + f 8 ^ 2 ≤
      (reduced K:ℝ)*Y^2*(Real.sqrt (tiltStage C M)+Real.sqrt 2*(Z*ρ^k))^2 := by
  obtain ⟨μ,h⟩ := common_law
  have t := (lappet_bracket c v g p h).2
  linarith only [matching_variation w h l,mul_le_mul_of_nonneg_left t
    (Nat.cast_nonneg (α:=ℝ) (reduced K))]

theorem lappet_sign (c : TiltSlope C) (v : DescentPrices C X Y)
    (g : BoltonRate C ρ Z) (p : 2^k ≤ M) (w : DensityList f) (l : 4 ≤ K)
    (q : (reduced K:ℝ)*Y^2*(Real.sqrt (tiltStage C M)+Real.sqrt 2*(Z*ρ^k))^2 ≤ f 8 ^ 2) :
    targetExcess K f ≤ 0 := by
  obtain ⟨μ,h⟩ := common_law
  have u : 0 < (reduced K:ℝ) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun z => ?_
    have m := matching_variation w h l
    rw [← z,zero_mul,same_density w] at m
    exact (sq_pos_of_pos (one_pos w)).not_ge m
  apply le_of_mul_le_mul_left _ u
  rw [mul_zero]
  linarith only [lappet_margin c v g p w l,q]

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lappet_gap : 2*boltonR^20 < 1 := by norm_num [boltonR]

lemma lappet_width (p : K ≤ 4^n) : (reduced K:ℝ) ≤ ((2:ℝ)^n)^2 := by
  rw [← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2=4 by norm_num]
  exact_mod_cast (show reduced K ≤ 4^n by unfold reduced branches;omega)

lemma lappet_absorb (p : DensityList f) (Y Z : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2^n*Y*(Real.sqrt 2*(Z*boltonR^(20*n))) < f 8/2 := by
  have t := bolton_gap.positive
  have r : 0 < f 8/2 := by rw [same_density p];exact half_pos (one_pos p)
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 2*boltonR^20) lappet_gap).const_mul (Y*Real.sqrt 2*Z)
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds r)] with n e
  rw [mul_pow] at e
  rw [pow_mul]
  exact lt_of_eq_of_lt (by ring) e

theorem lappet_floor (v : DescentPrices boltonC X Y) (g : BoltonRate boltonC boltonR Z)
    (p : DensityList f) :
    ∀ᶠ n : ℕ in atTop, ∀ {K M : ℕ}, 4 ≤ K → K ≤ 4^n → 2^(20*n) ≤ M →
      0 ≤ targetExcess K f → f 8/2 < 2^n*Y*Real.sqrt (tiltStage boltonC M) := by
  filter_upwards [lappet_absorb p Y Z] with n e
  intro K M l a b h
  have u := lappet_margin bolton_gap.toTiltSlope v g b p l
  let D := Real.sqrt (tiltStage boltonC M)+Real.sqrt 2*(Z*boltonR^(20*n))
  have w : f 8 ^ 2 ≤ (2^n*Y*D)^2 := by
    rw [mul_pow,mul_pow]
    refine le_trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) h)) (u.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (lappet_width a) (sq_nonneg _)) (sq_nonneg _)
  have y := v.upper
  have z := g.1
  have c := bolton_gap.positive
  have o : 0 ≤ f 8 := by rw [same_density p];exact (one_pos p).le
  have m := (sq_le_sq₀ o (by unfold D;positivity)).mp w
  unfold D at m
  linarith only [m,e]

end CollatzConjecture.Ceiling.TruncatedParentMargin

namespace CollatzConjecture.Ceiling.TruncatedParentMargin
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower CertifiedTargetMargin InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount ReciprocalParentComparison SimultaneousRecordTail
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

variable {W₀ : ℕ → ℕ → Prop}

lemma lappet_slope : Real.sqrt 3/2 < boltonC :=
  (div_lt_iff₀ (by norm_num)).mpr ((Real.sqrt_lt' (by norm_num [boltonC])).mpr
    (by norm_num [boltonC]))

/-- One lower threshold for the entire range of target cutoffs.
The class labels at the finite stage still use the full orbits. -/
theorem lappet_threshold (p : DensityList f) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ {K M : ℕ},
      4 ≤ K → K ≤ 4^n → 2^(20*n) ≤ M → 0 ≤ targetExcess K f →
        A < 4^n * tiltStage boltonC M := by
  obtain ⟨X,Y,v⟩ := descent_prices lappet_slope bolton_gap.short
  obtain ⟨Z,g⟩ := bolton_tail bolton_gap
  have y := v.upper
  have h : 0 < f 8/2 := by rw [same_density p];exact half_pos (one_pos p)
  refine ⟨(f 8/2)^2/Y^2,by positivity,?_⟩
  filter_upwards [lappet_floor v g p] with n a
  intro K M l b w t
  have d := pow_lt_pow_left₀ (a l b w t) h.le (by decide : 2 ≠ (0:ℕ))
  have s : 0 ≤ tiltStage boltonC M := by rw [lappet_stage];exact lappet_nonneg ..
  rw [mul_pow,mul_pow,Real.sq_sqrt s,← pow_mul,mul_comm n,pow_mul,
    show (2:ℝ)^2=4 by norm_num] at d
  rw [div_lt_iff₀ (by positivity)]
  exact d.trans_eq (by ring)

/-- A sufficient criterion at unbounded precision. -/
theorem lappet_cofinal
    (h : ∀ a : ℝ, 0 < a → ∃ᶠ n : ℕ in atTop,
      4^n * tiltStage boltonC (2^(20*n)) ≤ a) :
    ∀ x : ℕ, 0 < x → ∃ t : ℕ, collatzStep^[t] x = 1 := by
  obtain ⟨f,p⟩ := density_list
  obtain ⟨A,u,d⟩ := lappet_threshold p
  apply (target_test p).mp
  intro K
  have r : ∀ᶠ n : ℕ in atTop, max K 4 ≤ 4^n :=
    (eventually_ge_atTop (max K 4)).mono fun n w =>
      w.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  obtain ⟨n,j,v,b⟩ := ((h A u).and_eventually (d.and r)).exists
  have g : targetExcess (max K 4) f < 0 :=
    lt_of_not_ge fun t => j.not_gt (v (le_max_right ..) b le_rfl t)
  exact sub_nonpos.mp ((CertifiedTargetMargin.excess_mono_list f (le_max_left K 4)).trans g.le)

end CollatzConjecture.Ceiling.TruncatedParentMargin
