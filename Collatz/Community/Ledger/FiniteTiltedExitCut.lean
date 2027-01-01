import Collatz.Community.Ledger.MaximalClassFrequencies
import Collatz.Community.Ledger.BinaryGainOccupation
import Collatz.Community.Ledger.LateEntranceTail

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
# A common cut for late exits from a finite box

At any stopping dates with at least floor(log_3 N)+1 earlier odd inputs
and endpoint at least N/3, keep any colour which follows each stopped path.
cassinet_colours bounds the number of colours by 6 N^(19/20), using only
the last floor(log_2 N) steps, or a full period from the start on short paths.

cassinet_cover splits payers at a finite tilted minimum. A set of at
most 4 N^(139/144) starts covers all high minima (cassinet_exceptional).
Every remaining minimum gives a CoutilVisit of the right colour. It
either lies in BoltonUnion, or has size at most N^(483/500) and a short
suffix. Through M there are at most 384 M^2/N possible short sites in all
(cassinet_count). All estimates are finite. No distribution or eventual
descent is assumed.
-/

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- A tilted minimizer over an arbitrary finite prefix. It is not
necessary to know whether the subsequent path ever repeats. -/
structure CassinetMin (t x i y : ℕ) : Prop where
  date : i ≤ t
  site : T^[i] x = y
  least : ∀ j ≤ t, boltonC^j*y ≤ boltonC^i*(T^[j] x:ℝ)

lemma cassinet_min (t x : ℕ) : ∃ i y, CassinetMin t x i y := by
  let f (i : ℕ) := (T^[i] x:ℝ)/boltonC^i
  obtain ⟨i,p,q⟩ := exists_min_image (range (t+1)) f ⟨0,mem_range.mpr (by omega)⟩
  have c := cameline_slope.pos
  refine ⟨i,_,⟨Nat.le_of_lt_succ (mem_range.mp p),rfl,?_⟩⟩
  intro j u
  have z := q j (mem_range.mpr (by omega))
  unfold f at z
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm (T^[j] x:ℝ)] at z
  exact z

lemma CassinetMin.early (v : CassinetMin t x i y) (d : j ≤ i) :
    (y:ℝ) ≤ boltonC^(i-j)*(T^[j] x:ℝ) := by
  have c := cameline_slope.pos
  apply le_of_mul_le_mul_left _ (pow_pos c j)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le d]
  exact v.least _ (d.trans v.date)

lemma CassinetMin.late (v : CassinetMin t x i y) (d : i+j ≤ t) :
    boltonC^j*y ≤ (T^[j] y:ℝ) := by
  have c := cameline_slope.pos
  apply le_of_mul_le_mul_left _ (pow_pos c i)
  rw [← mul_assoc,← pow_add]
  have z := v.least _ d
  rw [Nat.add_comm i j,Function.iterate_add_apply,v.site,Nat.add_comm j i] at z
  exact z

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

lemma CassinetMin.bounds (v : CassinetMin t x i y) (a : 0 < x) :
    0 < y ∧ y ≤ x := by
  constructor
  · have e := lower_clock x i
    rw [v.site] at e
    exact Nat.pos_of_ne_zero fun p => by rw [p,mul_zero] at e;omega
  have b := v.early (Nat.zero_le _)
  rw [Nat.sub_zero,Function.iterate_zero_apply] at b
  exact_mod_cast b.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ cameline_slope.pos.le cameline_slope.short.le))

lemma CassinetMin.long (v : CassinetMin t x i y) (h : Nat.log 2 y ≤ t-i) :
    BoltonUnion boltonC y := by
  refine ⟨boltonC,fun _ => True,le_rfl,fun _ b => False.elim (b trivial),?_⟩
  rintro ⟨j,_,hj,d,_⟩
  unfold camletLog at hj
  exact d.not_ge (v.late (by have := v.date; omega))

lemma CassinetMin.visit (v : CassinetMin L x t y) (l : 0 < y) : CoutilVisit boltonC y x := by
  refine ⟨t,v.site,?_⟩
  have c := cameline_slope.pos
  intro i h
  rcases h.eq_or_lt with rfl|b
  · rw [Nat.sub_self,pow_zero,one_mul]
  let j := t-i
  have e : T^[j] (T^[i] x) = y := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h,v.site]
  have f := (shortcut_affine_bounds (T^[i] x) j).1
  rw [e,odds_count] at f
  have g : (T^[i] x:ℝ) ≤ coutilR j (shortcutOddCount j (T^[i] x))*y := by
    rw [coutilR,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast f
  have u := (v.early b.le).trans (mul_le_mul_of_nonneg_left g (pow_nonneg c.le _))
  rw [← mul_assoc] at u
  have a : 1 ≤ boltonC^j*coutilR j (shortcutOddCount j (T^[i] x)) :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact u) (by positivity : 0 < (y:ℝ))
  have z : i+j=t := Nat.add_sub_of_le h
  have r : coutilR t (shortcutOddCount t x) =
      coutilR i (shortcutOddCount i x)*coutilR j (shortcutOddCount j (T^[i] x)) := by
    rw [← z,shortcutOddCount_add,coutil_add]
    rfl
  rw [r,mul_left_comm]
  exact le_mul_of_one_le_right (coutil_pos ..).le a

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

set_option exponentiation.threshold 12000 in
lemma cassinet_base :
    (19534:ℝ)/10000 ≤ boltonC*2^((483:ℝ)/500) := by
  apply le_of_pow_le_pow_left₀ (n:=500) (by decide)
    (mul_nonneg cameline_slope.pos.le (by positivity))
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (483:ℝ)/500*(500:ℕ) = (483:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [boltonC]

lemma cassinet_power :
    (3:ℝ)^(2/5:ℝ) ≤ 155185/100000 := by
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (2:ℝ)/5*(5:ℕ) = (2:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

lemma cassinet_ratio :
    1+(3:ℝ)^(2/5:ℝ) ≤ 2^(139/144:ℝ)*((19534:ℝ)/10000)^(2/5:ℝ) := by
  have a : (13071:ℝ)/10000 ≤ ((19534:ℝ)/10000)^(2/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (2:ℝ)/5*(5:ℕ) = (2:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have b : (19524:ℝ)/10000 ≤ 2^(139/144:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=144) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (139:ℝ)/144*(144:ℕ) = (139:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  exact le_trans (by linarith only [cassinet_power])
    (mul_le_mul b a (by norm_num) (by positivity))

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- A test on a single full binary period of the start. -/
def CassinetHot (n x : ℕ) :=
  ((19534:ℝ)/10000)^n ≤ 3*(3:ℝ)^shortcutOddCount n x

lemma cassinet_top (h : x ≤ N) : x < 2*2^Nat.log 2 N := by
  rw [← pow_succ']
  exact h.trans_lt (Nat.lt_pow_succ_log_self (by decide) N)

lemma CassinetMin.hot (v : CassinetMin t x i y) (a : 0 < x) (h : x ≤ N)
    (d : Nat.log 3 N < shortcutOddCount t x)
    (e : (N:ℝ)^(483/500:ℝ) ≤ y) : CassinetHot (Nat.log 2 N) x := by
  have p := a.trans_le h
  let n := Nat.log 2 N
  have b : ((19534:ℝ)/10000)^n ≤ boltonC^n*y := by
    refine (pow_le_pow_left₀ (by norm_num) cassinet_base n).trans ?_
    rw [mul_pow,Real.rpow_pow_comm (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 p.ne') (by norm_num : (0:ℝ) ≤ 483/500)).trans e)
      (pow_nonneg cameline_slope.pos.le _)
  have c : ∀ j, boltonC^j ≤ 1 := fun j =>
    pow_le_one₀ cameline_slope.pos.le cameline_slope.short.le
  refine b.trans ?_
  rcases le_or_gt n t with k|k
  · have u := v.least n k
    refine (u.trans (mul_le_of_le_one_left (by positivity) (c _))).trans ?_
    have f := (shortcut_affine_bounds x n).2
    rw [odds_count] at f
    have r : (2:ℝ)^n*T^[n] x ≤ 3^shortcutOddCount n x*((x:ℝ)+2^n) := by exact_mod_cast f
    have z : (x:ℝ) ≤ 2*2^n := by exact_mod_cast (cassinet_top h).le
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
    change (2:ℝ)^n*T^[n] x ≤ 2^n*(3*(3:ℝ)^shortcutOddCount n x)
    linarith only [r,mul_le_mul_of_nonneg_left z
      (show (0:ℝ) ≤ 3^shortcutOddCount n x by positivity)]
  have l : shortcutOddCount t x ≤ shortcutOddCount n x := by
    obtain ⟨j,jh⟩ := Nat.exists_eq_add_of_le k.le
    rw [jh,shortcutOddCount_add]
    omega
  have m : N ≤ 3^shortcutOddCount n x :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
      (Nat.pow_le_pow_right (by decide) (d.trans_le l))
  refine (mul_le_of_le_one_left (by positivity) (c _)).trans ?_
  exact le_trans (by exact_mod_cast (v.bounds a).2.trans (h.trans m))
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

lemma cassinet_period (b : S ⊆ range (2*2^n))
    (d : ∀ x ∈ S, CassinetHot n x) :
    (S.card:ℝ) ≤ 4*((2:ℝ)^(139/144:ℝ))^n := by
  let u := (3:ℝ)^(2/5:ℝ)
  let a := ((19534:ℝ)/10000)^(2/5:ℝ)
  have f : ∀ x ∈ S, a^n ≤ u*u^shortcutOddCount n x := by
    intro x h
    unfold a u
    rw [Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (d x h) (by norm_num)
  have p : 0 < u := by unfold u; positivity
  have q : 0 < a := by unfold a; positivity
  have g : ∑ x ∈ S, u^shortcutOddCount n x ≤ 2*(1+u)^n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg b fun _ _ _ => by positivity) ?_
    have l := sum_shortcutOddCount_pow_dyadic u n 2
    rw [mul_comm (2^n),two_smul] at l
    exact l.trans_le (two_mul _).symm.le
  apply le_of_mul_le_mul_right _ (pow_pos q n)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum f).trans ?_
  rw [← mul_sum,mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_left g p.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by unfold u; linarith only [cassinet_power])
    (pow_le_pow_left₀ (by positivity) cassinet_ratio _) (by positivity) (by norm_num)

/-- A finite exceptional set of starts pays for all high minima together. -/
theorem cassinet_exceptional (a : 0 < N) (b : S ⊆ Icc 1 N)
    (d : ∀ x ∈ S, CassinetHot (Nat.log 2 N) x) :
    (S.card:ℝ) ≤ 4*(N:ℝ)^(139/144:ℝ) := by
  have r : S ⊆ range (2*2^Nat.log 2 N) := fun x hx =>
    mem_range.mpr (cassinet_top (mem_Icc.mp (b hx)).2)
  refine (cassinet_period r d).trans ?_
  rw [Real.rpow_pow_comm (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 a.ne') (by norm_num)) (by norm_num)

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- The suffix to the last odd site fits in one full period at y. -/
def CassinetShort (N y : ℕ) :=
  ∃ l, 2^l ≤ y ∧ N ≤ 3*T^[l] y

lemma CassinetMin.short (v : CassinetMin t x i y) (a : 0 < y)
    (b : N ≤ 3*T^[t] x) (h : ¬ BoltonUnion boltonC y) :
    CassinetShort N y := by
  refine ⟨t-i,Nat.pow_le_of_le_log a.ne' (lt_of_not_ge (mt v.long h)).le,?_⟩
  rwa [← v.site,← Function.iterate_add_apply,Nat.sub_add_cancel v.date]

lemma cassinet_gain (h : 2^l ≤ y) (u : y ≤ M) (b : N ≤ 3*T^[l] y) :
    (N:ℝ)/(6*M) ≤ verelGain l y := by
  have p := h.trans u
  have z : 0 < M := lt_of_lt_of_le (by positivity) p
  have k := (shortcut_affine_bounds y l).2
  rw [odds_count] at k
  rw [verelGain,div_le_div_iff₀ (by positivity) (by positivity)]
  have g : N*2^l ≤ 3^shortcutOddCount l y*(6*M) := by
    calc
      _ ≤ 3*(2^l*T^[l] y) := by
        rw [mul_left_comm 3, mul_comm N]
        exact Nat.mul_le_mul_left _ b
      _ ≤ 3*(3^shortcutOddCount l y*(y+2^l)) := Nat.mul_le_mul_left _ k
      _ ≤ _ := by
        rw [mul_left_comm 3]
        exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast g

lemma cassinet_residue (a : ∀ x ∈ S, x ≤ N)
    (b : ∀ x ∈ S, x%2^t = u) (p : 2^t ≤ N) :
    (S.card:ℝ) ≤ 2*N*(1/(2:ℝ)^t) := by
  have v : S.card ≤ N / 2^t + 1 := by
    refine le_trans ?_ (card_range _).le
    refine card_le_card_of_injOn (fun x => x/2^t) ?_ ?_
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (a x hx)))
    intro x hx y hy d
    have e := Nat.mod_add_div x (2^t)
    change x/2^t = y/2^t at d
    rw [d,b x hx,← b y hy,Nat.mod_add_div] at e
    exact e.symm
  have m := Nat.mul_le_mul_right (2^t) v
  rw [add_mul,one_mul] at m
  have q := Nat.div_mul_le_self N (2^t)
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (show S.card*2^t ≤ 2*N by omega)

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- No loss for summation over the possible suffix lengths. -/
theorem cassinet_count (a : 0 < N) (b : 0 < M) (h : ∀ y ∈ S, y ≤ M)
    (e : ∀ y ∈ S, CassinetShort N y) :
    (S.card:ℝ) ≤ 384*(M:ℝ)^2/N := by
  let X := (N:ℝ)/(6*M)
  let L := Nat.log 2 M+1
  let R (p : ℕ × ℕ) (y : ℕ) := y%2^p.1 = p.2
  have v (y) (u : y ∈ S) : ∃ p ∈ verelWords X L, R p y := by
    obtain ⟨l,k,g⟩ := e y u
    refine ⟨(l,y%2^l),verel_mem.mpr ⟨?_,Nat.mod_lt _ (by positivity),?_⟩,rfl⟩
    · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (k.trans (h y u)))
    exact (cassinet_gain k (h y u) g).trans_eq (verel_mod l y).symm
  have f := verel_union (a:=fun _ => (1:ℝ)) (fun _ => by norm_num) v
  simp only [sum_const,nsmul_eq_mul,mul_one] at f
  refine f.trans ?_
  have xp : 0 < X := by unfold X; positivity
  calc
    _ ≤ ∑ p ∈ verelWords X L, 2*M*verelMass p := by
      refine sum_le_sum fun p hp => ?_
      refine cassinet_residue (fun y u => h y (mem_filter.mp u).1)
        (u:=p.2) (fun y u => (mem_filter.mp u).2) ?_
      exact Nat.pow_le_of_le_log b.ne' (Nat.le_of_lt_succ (verel_mem.mp hp).1)
    _ ≤ 2*M*(32/X) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (verel_words xp L) (by positivity)
    _ = _ := by unfold X;field_simp;ring

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

def CassinetFull (n x : ℕ) := (2:ℝ)^n ≤ 9*3^shortcutOddCount n x

lemma cassinet_sparse_ratio :
    1+(3:ℝ)^(1/2:ℝ) ≤ 2^(19/20:ℝ)*(2:ℝ)^(1/2:ℝ) := by
  rw [← Real.rpow_add (by norm_num)]
  have g : (3:ℝ)^(1/2:ℝ) ≤ 1732051/1000000 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr (by norm_num)
  refine (add_le_add_right g 1).trans ?_
  apply le_of_pow_le_pow_left₀ (n:=20) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show ((19:ℝ)/20+1/2)*(20:ℕ) = (29:ℕ) by norm_num,Real.rpow_natCast]
  norm_num

lemma cassinet_half_period (b : S ⊆ range (2*2^n))
    (d : ∀ x ∈ S, CassinetFull n x) :
    (S.card:ℝ) ≤ 6*((2:ℝ)^(19/20:ℝ))^n := by
  let u := (3:ℝ)^(1/2:ℝ)
  let a := (2:ℝ)^(1/2:ℝ)
  have f : ∀ x ∈ S, a^n ≤ 3*u^shortcutOddCount n x := by
    intro x h
    unfold a u
    have g := Real.rpow_le_rpow (by positivity) (show (2:ℝ)^n ≤ 9*3^shortcutOddCount n x from d x h)
      (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.mul_rpow (by positivity) (by positivity),show (9:ℝ)^(1/2:ℝ) = 3 by
      rw [← Real.sqrt_eq_rpow];norm_num] at g
    rwa [Real.rpow_pow_comm (by positivity),Real.rpow_pow_comm (by positivity)]
  have p : 0 < u := by unfold u; positivity
  have q : 0 < a := by unfold a; positivity
  have g : ∑ x ∈ S, u^shortcutOddCount n x ≤ 2*(1+u)^n := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg b fun _ _ _ => by positivity) ?_
    have l := sum_shortcutOddCount_pow_dyadic u n 2
    rw [mul_comm (2^n),two_smul] at l
    exact l.trans_le (two_mul _).symm.le
  apply le_of_mul_le_mul_right _ (pow_pos q n)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum f).trans ?_
  rw [← mul_sum,mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_left g (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (by positivity) cassinet_sparse_ratio _) (by positivity) (by norm_num)

/-- A common set of representatives for all the labels. -/
theorem cassinet_sparse (a : 0 < N) (b : S ⊆ Icc 1 N)
    (d : ∀ x ∈ S, CassinetFull (Nat.log 2 N) x) :
    (S.card:ℝ) ≤ 6*(N:ℝ)^(19/20:ℝ) := by
  have r : S ⊆ range (2*2^Nat.log 2 N) := fun x hx =>
    mem_range.mpr (cassinet_top (mem_Icc.mp (b hx)).2)
  refine (cassinet_half_period r d).trans ?_
  rw [Real.rpow_pow_comm (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 a.ne') (by norm_num)) (by norm_num)

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- A stop after more than the critical number of odd inputs.
The colour must follow the whole stopped path. -/
def CassinetRun (N H : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  ∃ t, N ≤ 3*T^[t] x ∧ Nat.log 3 N < shortcutOddCount t x ∧
    ∀ j ≤ t, H < T^[j] x ∧ T^[j] x ≤ N ∧ f (T^[j] x) = f x

variable {χ : ℕ → ℕ}

lemma cassinet_full (a : 0 < N) (b : x ≤ N) (h : N ≤ 3*T^[Nat.log 2 N] x) :
    CassinetFull (Nat.log 2 N) x := by
  let n := Nat.log 2 N
  have v := (shortcut_affine_bounds x n).2
  rw [odds_count] at v
  have r : 2^n ≤ N := Nat.pow_log_le_self _ a.ne'
  have k := cassinet_top b
  have z : x+2^n ≤ 3*2^n := by change x < 2*2^n at k; omega
  have q : 2^n ≤ 9*3^shortcutOddCount n x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^n by positivity)
    calc
      _ ≤ 2^n*(3*T^[n] x) := Nat.mul_le_mul_left _ (r.trans h)
      _ = 3*(2^n*T^[n] x) := by ring
      _ ≤ 3*(3^shortcutOddCount n x*(x+2^n)) := Nat.mul_le_mul_left _ v
      _ ≤ 3*(3^shortcutOddCount n x*(3*2^n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)
      _ = _ := by ring
  unfold CassinetFull
  exact_mod_cast q

lemma CassinetRun.rep (a : 0 < N) (v : CassinetRun N H χ x) :
    ∃ y ∈ (Icc 1 N).filter (CassinetFull (Nat.log 2 N)), χ y = χ x := by
  obtain ⟨t,h,d,p⟩ := v
  let n := Nat.log 2 N
  rcases le_or_gt n t with k|k
  · obtain ⟨u,b,r⟩ := p (t-n) (Nat.sub_le ..)
    refine ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,cassinet_full a b ?_⟩,r⟩
    rwa [← Function.iterate_add_apply,Nat.add_sub_of_le k]
  have z := p 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at z
  refine ⟨x,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,z.2.1⟩,?_⟩,rfl⟩
  have l : shortcutOddCount t x ≤ shortcutOddCount n x := by
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le k.le
    rw [e,shortcutOddCount_add]
    omega
  have m : N ≤ 3^shortcutOddCount n x :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
      (Nat.pow_le_pow_right (by decide) (d.trans_le l))
  have g : 2^n ≤ 9*3^shortcutOddCount n x :=
    (Nat.pow_log_le_self 2 a.ne').trans (m.trans (by omega))
  unfold CassinetFull
  exact_mod_cast g

/-- Only the last full octave of steps, or a full period from the
start for shorter paths, is needed to price all distinct colours. -/
theorem cassinet_colours (a : 0 < N) (h : ∀ x ∈ S, CassinetRun N H χ x) :
    ((S.image χ).card:ℝ) ≤ 6*(N:ℝ)^(19/20:ℝ) := by
  let U := (Icc 1 N).filter (CassinetFull (Nat.log 2 N))
  have r : S.image χ ⊆ U.image χ := by
    intro z b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ((h x hx).rep a)
  exact (Nat.cast_le.mpr ((card_le_card r).trans card_image_le)).trans
    (cassinet_sparse (S:=U) a (filter_subset ..) fun _ p => (mem_filter.mp p).2)

end CollatzConjecture.Ceiling.FiniteTiltedExitCut

namespace CollatzConjecture.Ceiling.FiniteTiltedExitCut
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier FourthLevelFlux PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail SquareRootClock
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

/-- A common set of starts plus a common table of possible sites.
Every remaining payer has the colour of its chosen site. -/
theorem cassinet_cover {χ : ℕ → ℕ} (a : 0 < x) (b : x ≤ N)
    (v : CassinetRun N H χ x) :
    CassinetHot (Nat.log 2 N) x ∨
      ∃ y, H < y ∧ y ≤ N ∧ χ y = χ x ∧ CoutilVisit boltonC y x ∧
        (BoltonUnion boltonC y ∨
        ((y:ℝ) ≤ (N:ℝ)^(483/500:ℝ) ∧ CassinetShort N y)) := by
  obtain ⟨t,h,d,p⟩ := v
  obtain ⟨i,y,w⟩ := cassinet_min t x
  rcases le_total ((N:ℝ)^(483/500:ℝ)) y with e|e
  · exact Or.inl (w.hot a b d e)
  have f := p i w.date
  rw [w.site] at f
  have r := (w.bounds a).1
  refine Or.inr ⟨y,f.1,f.2.1,f.2.2,w.visit r,?_⟩
  exact or_iff_not_imp_left.mpr fun k => ⟨e,w.short r h k⟩

end CollatzConjecture.Ceiling.FiniteTiltedExitCut
