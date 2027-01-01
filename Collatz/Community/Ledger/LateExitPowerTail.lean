import Collatz.Community.Ledger.FiniteTiltedExitCut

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
# A uniform concave power bound for actual late exterior payments

This checks the exterior estimate (3) in n-8956b394bf with power 193/200.
All the hypotheses are finite. The box and denominator are N. The sample
R may be smaller. No bound on a stopping date is assumed.

* dormette_power is a finite moment for arbitrary colours constant on
  stopped shortcut paths which stay above H. Use FiniteTiltedExitCut,
  the CoutilVisit price and the summable powers of long tilted minima.
* dormette_exterior uses the project's actual chambrayD. Require that
  no start through H has paid this exterior label, including early exits.
  The sum of powers over all these labels is O(H^(-3/200)+N^(-19/100000)).
* dormette_clip and dormette_uniform give uniform control on small rows
  even if the ceiling, subsample and clipping level change together.

No conclusion about a fixed represented row vanishing is used or proved.
-/

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_upper (a : 0 < N) (b : 0 < M) (h : ∀ y ∈ S, y ≤ M)
    (e : ∀ y ∈ S, CassinetShort N y) (k : ∀ y ∈ S, M/2 < y) :
    (∑ y ∈ S, (1:ℝ)/y) ≤ 768*(M:ℝ)/N := by
  calc
    _ ≤ ∑ _y ∈ S, (2:ℝ)/M := by
      refine sum_le_sum fun y p => ?_
      have l := k y p
      have u : 0 < y := by omega
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast (show M ≤ 2*y by omega)
    _ ≤ 384*(M:ℝ)^2/N * (2/M) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (cassinet_count a b h e) (by positivity)
    _ = _ := by field_simp;ring

theorem dormette_reciprocal (a : 0 < N) (h : ∀ y ∈ S, y ≤ M)
    (e : ∀ y ∈ S, CassinetShort N y) :
    (∑ y ∈ S, (1:ℝ)/y) ≤ 1536*(M:ℝ)/N := by
  induction M using Nat.strong_induction_on generalizing S with
  | ind M ih =>
    rcases M.eq_zero_or_pos with rfl|b
    · have r : S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y u
        obtain ⟨l,p,_⟩ := e y u
        exact (lt_of_lt_of_le (by positivity) (p.trans (h y u))).false
      simp [r]
    have d := ih (M/2) (by omega) (S:=S.filter fun y => y ≤ M/2)
      (fun y u => (mem_filter.mp u).2) (fun y u => e y (mem_filter.mp u).1)
    have g := dormette_upper a b (S:=S.filter fun y => ¬ y ≤ M/2)
      (fun y u => h y (mem_filter.mp u).1) (fun y u => e y (mem_filter.mp u).1)
      (fun y u => lt_of_not_ge (mem_filter.mp u).2)
    rw [← sum_filter_add_sum_filter_not S (fun y => y ≤ M/2)]
    refine (add_le_add d g).trans ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have r : 2*((M/2:ℕ):ℝ) ≤ M := by exact_mod_cast (show 2*(M/2) ≤ M by omega)
    linarith only [r]

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_point (a : 0 < y) (b : (y:ℝ) ≤ X) (r : α ≤ 1) :
    camelineMass α y ≤ X^(1-α)*((1:ℝ)/y) := by
  have p : 0 < (y:ℝ) := by exact_mod_cast a
  have f := Real.rpow_le_rpow p.le b (sub_nonneg.mpr r)
  rw [camelineMass,Real.div_rpow (by norm_num) p.le,Real.one_rpow,one_div,
    ← Real.rpow_neg p.le,show -α = 1-α-1 by ring,Real.rpow_sub_one p.ne',
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right f p.le

theorem dormette_short (a : 0 < N)
    (h : ∀ y ∈ S, (y:ℝ) ≤ (N:ℝ)^(483/500:ℝ) ∧ CassinetShort N y) :
    (∑ y ∈ S, camelineMass (193/200) y) ≤ 1536*(N:ℝ)^(-(19:ℝ)/100000) := by
  let X := (N:ℝ)^(483/500:ℝ)
  let M := ⌊X⌋₊
  have p : 0 < (N:ℝ) := by positivity
  have f : 0 < X := by unfold X; positivity
  have v : (M:ℝ) ≤ X := Nat.floor_le f.le
  have q (y) (u : y ∈ S) : y ≤ M := Nat.le_floor (h y u).1
  have g : (∑ y ∈ S, (1:ℝ)/y) ≤ 1536*X/N :=
    (dormette_reciprocal a q fun y u => (h y u).2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v (by norm_num)) p.le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ X^(1-193/200:ℝ))).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun y u => dormette_point ?_ (h y u).1 (by norm_num)
    obtain ⟨l,b,_⟩ := (h y u).2
    exact lt_of_lt_of_le (by positivity) b
  rw [← mul_div_assoc, mul_left_comm,← Real.rpow_add_one f.ne',
    mul_div_assoc,show X=(N:ℝ)^(483/500:ℝ) from rfl,← Real.rpow_mul p.le,
    ← Real.rpow_sub_one p.ne']
  norm_num

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_le (a : 0 < H) (h : H < y) :
    camelineMass (193/200) y ≤ (H:ℝ)^(-(3:ℝ)/200)*camelineWeight (19/20) y := by
  have b : 0 < (H:ℝ) := by exact_mod_cast a
  have p : 0 < (y:ℝ) := by exact_mod_cast a.trans h
  have z : ((1:ℝ)/y)^(3/200:ℝ) ≤ (H:ℝ)^(-(3:ℝ)/200) := by
    rw [show -(3:ℝ)/200= -(3/200) by ring,Real.rpow_neg b.le,← Real.inv_rpow b.le,
      ← one_div (H:ℝ)]
    exact Real.rpow_le_rpow (by positivity)
      (one_div_le_one_div_of_le b (by exact_mod_cast h.le)) (by norm_num)
  rw [camelineMass,show (193:ℝ)/200=3/200+19/20 by norm_num,
    Real.rpow_add (by positivity)]
  refine mul_le_mul z ?_ (by positivity) (by positivity)
  exact le_mul_of_one_le_left (cameline_nn _ _) (by simp)

theorem dormette_long :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ℕ}, 0 < H → ∀ {S : Finset ℕ},
      (∀ y ∈ S, H < y ∧ BoltonUnion boltonC y) →
      (∑ y ∈ S, camelineMass (193/200) y) ≤ B*(H:ℝ)^(-(3:ℝ)/200) := by
  obtain ⟨G,g⟩ := bolton_tail bolton_gap
  have b := g.1
  have c := cameline_pos (19/20)
  have p := sub_pos.mpr cameline_ratio
  refine ⟨G*camelineFactor (19/20)*(1/(1-camelineFactor (19/20)*boltonR)^2),by positivity,?_⟩
  intro H a S h
  have u (y) (e : y ∈ S) : 0 < y ∧ BoltonUnion boltonC y :=
    ⟨a.trans (h y e).1,(h y e).2⟩
  have z := cameline_weight g bolton_gap.positive.le (by norm_num) cameline_ratio u
  rw [mul_comm _ ((H:ℝ)^_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun y e => dormette_le a (h y e).1

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

noncomputable def dormetteSites (H N : ℕ) :=
  (Ioc H N).filter (fun y => BoltonUnion boltonC y ∨
    ((y:ℝ) ≤ (N:ℝ)^(483/500:ℝ) ∧ CassinetShort N y))

theorem dormette_sites :
    ∃ B : ℝ, 0 < B ∧ ∀ {H N : ℕ}, 0 < H → 0 < N →
      (∑ y ∈ dormetteSites H N, camelineMass (193/200) y) ≤
        B*(H:ℝ)^(-(3:ℝ)/200)+1536*(N:ℝ)^(-(19:ℝ)/100000) := by
  obtain ⟨G,g,v⟩ := dormette_long
  refine ⟨G,g,?_⟩
  intro H N h a
  rw [← sum_filter_add_sum_filter_not (dormetteSites H N) (BoltonUnion boltonC)]
  refine add_le_add (v h ?_) (dormette_short a ?_)
  · intro y p
    obtain ⟨u,b⟩ := mem_filter.mp p
    exact ⟨(mem_Ioc.mp (mem_filter.mp u).1).1,b⟩
  intro y p
  obtain ⟨u,b⟩ := mem_filter.mp p
  exact (mem_filter.mp u).2.resolve_left b

noncomputable def dormetteHot (N : ℕ) (S : Finset ℕ) :=
  S.filter (CassinetHot (Nat.log 2 N))

noncomputable def dormetteRate (N : ℕ) (S : Finset ℕ) (χ : ℕ → ℕ) (z : ℕ) :=
  (↑(S.filter (fun x => χ x = z)).card:ℝ)/N

lemma dormette_nn (N : ℕ) (S : Finset ℕ) (χ : ℕ → ℕ) (z : ℕ) :
    0 ≤ dormetteRate N S χ z := by unfold dormetteRate; positivity

variable {χ : ℕ → ℕ}

lemma dormette_sum (N : ℕ) (h : A ⊆ S) (χ : ℕ → ℕ) :
    (∑ z ∈ S.image χ, dormetteRate N A χ z) = (A.card:ℝ)/N := by
  have r : ∀ x ∈ A, χ x ∈ S.image χ := fun x p => mem_image_of_mem χ (h p)
  unfold dormetteRate
  rw [← sum_div]
  have v := sum_fiberwise_of_maps_to r (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one] using congrArg (fun t : ℝ => t/N) v

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_holder (a : 0 < α) (b : α < 1) (p : ∀ i, 0 ≤ w i) (S : Finset ℕ) :
    (∑ z ∈ S, (w z)^α) ≤ (S.card:ℝ)^(1-α) * (∑ i ∈ S, w i)^α := by
  have g : 1 ≤ α⁻¹ := (one_le_inv₀ a).mpr b.le
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg S g
    (f:=fun i => (w i)^α) fun i _ => Real.rpow_nonneg (p i) _
  have s (i : ℕ) : ((w i)^α)^α⁻¹=w i := by
    rw [← Real.rpow_mul (p i),mul_inv_cancel₀ a.ne',Real.rpow_one]
  simp only [s] at h
  have t := Real.rpow_le_rpow (Real.rpow_nonneg
    (sum_nonneg (s:=S) (fun i _ => Real.rpow_nonneg (p i) α)) _) h a.le
  rw [← Real.rpow_mul (sum_nonneg (fun i _ => Real.rpow_nonneg (p i) α)),inv_mul_cancel₀ a.ne',
    Real.rpow_one,Real.mul_rpow (by positivity) (sum_nonneg (fun i _ => p i)),
    ← Real.rpow_mul (by positivity),sub_mul,inv_mul_cancel₀ a.ne',one_mul] at t
  exact t

lemma dormette_exponent (a : 0 < N) :
    (6*(N:ℝ)^(19/20:ℝ))^(1-193/200:ℝ)*(4*(N:ℝ)^(139/144:ℝ)/N)^(193/200:ℝ)
      ≤ 6*(N:ℝ)^(-(19:ℝ)/100000) := by
  have p : 0 < (N:ℝ) := by positivity
  have e : (1:ℝ) ≤ N := by exact_mod_cast a
  rw [mul_div_assoc,← Real.rpow_sub_one p.ne', Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity),mul_mul_mul_comm,
    ← Real.rpow_mul p.le,← Real.rpow_mul p.le,← Real.rpow_add p]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le e (by norm_num))
    (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (4:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 193/200))
    (by positivity : 0 ≤ (6:ℝ)^(1-193/200:ℝ))).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 6), sub_add_cancel,Real.rpow_one]

theorem dormette_hot {χ : ℕ → ℕ} (a : 0 < N) (b : S ⊆ Icc 1 N)
    (h : ∀ x ∈ S, CassinetRun N H χ x) :
    (∑ z ∈ S.image χ, dormetteRate N (dormetteHot N S) χ z ^ (193/200:ℝ)) ≤
      6*(N:ℝ)^(-(19:ℝ)/100000) := by
  have u : dormetteHot N S ⊆ S := filter_subset .. 
  have v := cassinet_exceptional a (u.trans b) fun _ p => (mem_filter.mp p).2
  have d := dormette_holder (by norm_num : (0:ℝ) < 193/200) (by norm_num)
    (dormette_nn N (dormetteHot N S) χ) (S.image χ)
  rw [dormette_sum N u] at d
  refine d.trans (le_trans ?_ (dormette_exponent a))
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (cassinet_colours a h) (by norm_num))
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right v (by positivity))
      (by norm_num)) (by positivity) (by positivity)

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

/-- Row by row, split off the same exceptional set of starts. -/
theorem dormette_row :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H : ℕ} {S : Finset ℕ} {χ : ℕ → ℕ},
      0 < N → S ⊆ Icc 1 N → (∀ x ∈ S, CassinetRun N H χ x) → ∀ z,
      dormetteRate N S χ z ≤ dormetteRate N (dormetteHot N S) χ z +
        B * targetFee ((dormetteSites H N).filter (fun y => χ y = z)) := by
  obtain ⟨B,p,v⟩ := coutil_visit cameline_slope
  refine ⟨B,p,?_⟩
  intro N H S χ a b h z
  let U := (dormetteSites H N).filter (fun y => χ y = z)
  let f (y : ℕ) := (Icc 1 N).filter (CoutilVisit boltonC y)
  let V := (dormetteHot N S).filter (fun x => χ x = z)
  have s : S.filter (fun x => χ x = z) ⊆ V ∪ U.biUnion f := by
    intro x e
    obtain ⟨m,r⟩ := mem_filter.mp e
    have d := mem_Icc.mp (b m)
    rcases cassinet_cover d.1 d.2 (h x m) with l | ⟨y,u,w,g,k,j⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨m,l⟩,r⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨u,w⟩,j⟩,g.trans r⟩,mem_filter.mpr ⟨b m,k⟩⟩)
  have d := (card_le_card s).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have g := Nat.cast_le (α:=ℝ) |>.mpr d
  rw [Nat.cast_add,Nat.cast_sum] at g
  refine (div_le_div_of_nonneg_right g (by positivity : 0 ≤ (N:ℝ))).trans ?_
  rw [add_div, targetFee,mul_sum,Finset.sum_div]
  refine add_le_add le_rfl (sum_le_sum fun y e => ?_)
  have l : H < y := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp e).1).1).1
  have t : 0 < y := by omega
  have u := v N y t (f y) (filter_subset ..) fun x q => (mem_filter.mp q).2
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  exact u

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_compress (χ : ℕ → ℕ) (I U : Finset ℕ) :
    (∑ z ∈ I, targetFee (U.filter (fun y => χ y = z)) ^ (193/200:ℝ)) ≤
      ∑ y ∈ U, camelineMass (193/200) y := by
  refine le_trans (b:=∑ z ∈ I, ∑ y ∈ U.filter (fun y => χ y = z),
    camelineMass (193/200) y) ?_ ?_
  · exact sum_le_sum fun z _ => cameline_subadd (by norm_num) (by norm_num) _
      (fun y : ℕ => (1:ℝ)/y) (fun _ => by positivity)
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_ite_eq I (χ y) (fun _ => camelineMass (193/200) y)]
  split <;> first | exact le_rfl | exact cameline_nn ..

theorem dormette_split :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H : ℕ} {S : Finset ℕ} {χ : ℕ → ℕ},
      0 < N → S ⊆ Icc 1 N → (∀ x ∈ S, CassinetRun N H χ x) →
      (∑ z ∈ S.image χ, dormetteRate N S χ z ^ (193/200:ℝ)) ≤
        6*(N:ℝ)^(-(19:ℝ)/100000)+B*∑ y ∈ dormetteSites H N, camelineMass (193/200) y := by
  obtain ⟨D,p,v⟩ := dormette_row
  refine ⟨D^(193/200:ℝ),by positivity,?_⟩
  intro N H S χ a b h
  have t := dormette_compress χ (S.image χ) (dormetteSites H N)
  refine le_trans ?_ (add_le_add (dormette_hot a b h)
    (mul_le_mul_of_nonneg_left t (by positivity)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let U := (dormetteSites H N).filter (fun y => χ y = z)
  have f : 0 ≤ targetFee U := targetFee_nn _
  refine (Real.rpow_le_rpow (dormette_nn ..) (v a b h z)
    (by norm_num : (0:ℝ) ≤ 193/200)).trans ?_
  refine (Real.rpow_add_le_add_rpow (dormette_nn ..) (mul_nonneg p.le f)
    (by norm_num : (0:ℝ) ≤ 193/200) (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow p.le f]

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

/-- A finite concave moment at all stopping dates. The sample may
be restricted arbitrarily, with the original denominator N. -/
theorem dormette_power :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H : ℕ} {S : Finset ℕ} {χ : ℕ → ℕ},
      0 < N → 0 < H → S ⊆ Icc 1 N → (∀ x ∈ S, CassinetRun N H χ x) →
      (∑ z ∈ S.image χ, dormetteRate N S χ z ^ (193/200:ℝ)) ≤
        B*((H:ℝ)^(-(3:ℝ)/200)+(N:ℝ)^(-(19:ℝ)/100000)) := by
  obtain ⟨D,p,v⟩ := dormette_sites
  obtain ⟨G,q,g⟩ := dormette_split
  refine ⟨G*D+6+G*1536,by positivity,?_⟩
  intro N H S χ a d b h
  refine (g a b h).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (v d a) q.le)).trans ?_)
  rw [mul_add,mul_add]
  have u : 0 ≤ (H:ℝ)^(-(3:ℝ)/200) := by positivity
  have t : 0 ≤ (N:ℝ)^(-(19:ℝ)/100000) := by positivity
  linarith only [mul_nonneg (mul_nonneg q.le p.le) t,
    mul_nonneg (show (0:ℝ) ≤ 6+G*1536 by positivity) u]

theorem dormette_selected :
    ∃ B : ℝ, 0 < B ∧ ∀ {N H : ℕ} {S : Finset ℕ} {χ : ℕ → ℕ},
      0 < N → 0 < H → S ⊆ Icc 1 N → (∀ x ∈ S, CassinetRun N H χ x) →
      ∀ (I : Finset ℕ) (f : ℕ → ℝ), (∀ z ∈ I, 0 ≤ f z ∧ f z ≤ dormetteRate N S χ z) →
      (∑ z ∈ I, f z ^ (193/200:ℝ)) ≤
        B*((H:ℝ)^(-(3:ℝ)/200)+(N:ℝ)^(-(19:ℝ)/100000)) := by
  obtain ⟨B,p,v⟩ := dormette_power
  refine ⟨B,p,?_⟩
  intro N H S χ a d b h I f g
  refine le_trans ?_ (v a d b h)
  let r (z : ℕ) := dormetteRate N S χ z ^ (193/200:ℝ)
  have q : ∀ z, 0 ≤ r z := fun z => Real.rpow_nonneg (dormette_nn ..) _
  have k : (∑ z ∈ I, f z ^ (193/200:ℝ)) ≤ ∑ z ∈ I, r z :=
    sum_le_sum fun z e => Real.rpow_le_rpow (g z e).1 (g z e).2 (by norm_num)
  refine k.trans ((sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=S.image χ))
    fun z _ _ => q z).trans_eq ?_)
  symm
  refine sum_subset subset_union_right fun z _ n => ?_
  have e : S.filter (fun x => χ x = z) = ∅ := by
    refine eq_empty_of_forall_notMem fun x o => n ?_
    exact mem_image.mpr ⟨x,mem_filter.mp o⟩
  simp [dormetteRate,e,Real.zero_rpow (by norm_num : (193/200:ℝ) ≠ 0)]

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

/-- An actual ordinary arrow leaving the box. -/
def DormetteExit (N x z : ℕ) :=
  N < z ∧ ∃ i, Visible i N x ∧ collatzStep (collatzStep^[i] x) = z

lemma dormette_first (a : Visible j N x) (q : N < z)
    (u : collatzStep (collatzStep^[i] x) = z) : j ≤ i := by
  by_contra! h
  have v := a (i+1) h
  rw [Function.iterate_succ_apply',u] at v
  exact q.not_ge v

lemma DormetteExit.unique (a : DormetteExit N x z) (b : DormetteExit N x y) : z = y := by
  obtain ⟨q,i,v,u⟩ := a
  obtain ⟨r,j,w,t⟩ := b
  have e := le_antisymm (dormette_first v r t) (dormette_first w q u)
  rw [← u,e,t]

noncomputable def dormetteLabel (N x : ℕ) :=
  if h : ∃ z, DormetteExit N x z then Nat.find h else 0

lemma DormetteExit.label (a : DormetteExit N x z) : dormetteLabel N x = z := by
  have h : ∃ z, DormetteExit N x z := ⟨_,a⟩
  rw [dormetteLabel,dite_eq_left h]
  exact (show DormetteExit N x (Nat.find h) from Nat.find_spec h).unique a

lemma DormetteExit.paid (a : DormetteExit N x z) : velvetAt N x z = 1 := by
  obtain ⟨q,i,v,u⟩ := a
  have r : incoming (path N x) z = {collatzStep^[i] x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_path.mpr ⟨_,rfl,v⟩,u⟩,?_⟩
    intro y h
    obtain ⟨p,g⟩ := mem_filter.mp h
    obtain ⟨j,rfl,w⟩ := mem_path.mp p
    have e := le_antisymm (dormette_first w q u) (dormette_first v q g)
    rw [e]
  rw [velvetAt,max_eq_left (velvet_high q x),velvet_read,r,
    Frontier.unmarked (fun e => q.not_ge (inside_end (mem_path.mp e)))]
  simp

lemma dormette_suffix (a : Visible i N x) (q : N < z)
    (u : collatzStep (collatzStep^[i] x) = z) (h : j ≤ i) :
    DormetteExit N (collatzStep^[j] x) z := by
  obtain ⟨k,e,b⟩ := suffix_inside h a
  exact ⟨q,k,b,by rw [e,u]⟩

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

/-- Compress an ordinary prefix ending at an odd input. This
retains every shortcut date, including its initial and final sites. -/
lemma dormette_clock (u : ¬ Even (collatzStep^[i] x)) :
    ∃ t, T^[t] x = collatzStep^[i] x ∧ shortcutOddCount t x = chambrayOdd i x ∧
      ∀ j ≤ t, ∃ k ≤ i, T^[j] x = collatzStep^[k] x := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    cases i with
    | zero =>
      exact ⟨0,rfl,rfl,fun j g => ⟨j,g,by have : j = 0 := by omega
                                          rw [this];rfl⟩⟩
    | succ i =>
      by_cases h : Even x
      · have d : shortcutStep x = collatzStep x := by simp [shortcutStep,collatzStep,h]
        rw [Function.iterate_succ_apply] at u
        obtain ⟨t,a,b,f⟩ := ih i (by omega) u
        refine ⟨t+1,?_,?_,?_⟩
        · rw [Function.iterate_succ_apply,Function.iterate_succ_apply,show T x=shortcutStep x from rfl,d,a]
        · rw [shortcutOddCount,chambrayOdd,d,b]
        rintro (_|j) e
        · exact ⟨0,Nat.zero_le _,rfl⟩
        obtain ⟨k,g,v⟩ := f j (by omega)
        exact ⟨k+1,by omega,by
          rw [Function.iterate_succ_apply,Function.iterate_succ_apply,show T x=shortcutStep x from rfl,d,v]⟩
      have r : Even (collatzStep x) := by
        rw [collatzStep,ite_eq_right h]
        rw [Nat.even_iff] at h ⊢
        omega
      have d : shortcutStep x = collatzStep (collatzStep x) := by
        have l : collatzStep (collatzStep x) = collatzStep x/2 := by
          rw [collatzStep,ite_eq_left r]
        rw [l,shortcutStep,ite_eq_right h,collatzStep,ite_eq_right h]
      cases i with
      | zero => exact (u r).elim
      | succ i =>
        rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at u
        obtain ⟨t,a,b,f⟩ := ih i (by omega) u
        refine ⟨t+1,?_,?_,?_⟩
        · rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
            Function.iterate_succ_apply,show T x=shortcutStep x from rfl,d,a]
        · rw [shortcutOddCount,chambrayOdd,chambrayOdd,d,b,ite_eq_left r,add_zero]
        rintro (_|j) e
        · exact ⟨0,Nat.zero_le _,rfl⟩
        obtain ⟨k,g,v⟩ := f j (by omega)
        exact ⟨k+2,by omega,by
          rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
            Function.iterate_succ_apply,show T x=shortcutStep x from rfl,d,v]⟩

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_exit (q : N < z) (v : ChambrayLate N k x z) : DormetteExit N x z := by
  obtain ⟨i,u,r,_⟩ := v.resolve_left q.not_ge
  exact ⟨q,i,u,r⟩

lemma dormette_bridge (a : 0 < x) (q : N < z) (h : ginghamBill H N z = 0)
    (v : ChambrayLate N (Nat.log 3 N) x z) : CassinetRun N H (dormetteLabel N) x := by
  have l := (dormette_exit q v).label
  obtain ⟨i,u,r,d⟩ := v.resolve_left q.not_ge
  have b : ¬ Even (collatzStep^[i] x) := by
    intro w
    rw [collatzStep,ite_eq_left w] at r
    have := u i le_rfl
    omega
  obtain ⟨t,e,f,k⟩ := dormette_clock b
  refine ⟨t,?_,d.trans_eq f.symm,?_⟩
  · rw [e]
    rw [collatzStep,ite_eq_right b] at r
    omega
  intro j w
  obtain ⟨m,g,p⟩ := k j w
  rw [p]
  have s := dormette_suffix u q r g
  refine ⟨?_,u m g,s.label.trans l.symm⟩
  by_contra! y
  have z₀ := velvet_low (mem_Icc.mpr ⟨iterate_collatzStep_pos a m,y⟩) h
  exact zero_ne_one (z₀.symm.trans s.paid)

/-- All starts in a subsample paying at the selected exterior labels, with
the late test taken at the common ceiling N. -/
noncomputable def dormettePayers (R N : ℕ) (I : Finset ℕ) :=
  (Icc 1 R).filter fun x => ∃ z ∈ I, ChambrayLate N (Nat.log 3 N) x z

lemma dormette_rate (q : N < z) (u : z ∈ S) (R : ℕ) :
    chambrayD R N z / N ≤ dormetteRate N (dormettePayers R N S) (dormetteLabel N) z := by
  let A := (Icc 1 R).filter (fun x => ChambrayLate N (Nat.log 3 N) x z)
  have f : chambrayD R N z = (A.card:ℝ) := by
    rw [chambrayD]
    refine (sum_congr rfl (g:=fun _ => (1:ℝ)) ?_).trans ?_
    · exact fun x p => (dormette_exit q (mem_filter.mp p).2).paid
    simp [A]
  rw [f,dormetteRate]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x e
  obtain ⟨m,k⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨m,z,u,k⟩,(dormette_exit q k).label⟩

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

/-- Exterior part of (3) in n-8956b394bf at a finite ceiling. The
test using H includes early payments, and the sample R can be smaller
than the ceiling. The same constant works for arbitrary label sets. -/
theorem dormette_exterior :
    ∃ B : ℝ, 0 < B ∧ ∀ {H N R : ℕ}, 0 < N → 0 < H → R ≤ N →
      ∀ S : Finset ℕ, (∀ z ∈ S, N < z ∧ ginghamBill H N z = 0) →
      (∑ z ∈ S, (chambrayD R N z/N) ^ (193/200:ℝ)) ≤
        B*((H:ℝ)^(-(3:ℝ)/200)+(N:ℝ)^(-(19:ℝ)/100000)) := by
  obtain ⟨B,p,v⟩ := dormette_selected
  refine ⟨B,p,?_⟩
  intro H N R a d b S h
  have t : dormettePayers R N S ⊆ Icc 1 N :=
    (filter_subset ..).trans (Icc_subset_Icc le_rfl b)
  have f : ∀ x ∈ dormettePayers R N S, CassinetRun N H (dormetteLabel N) x := by
    intro x e
    obtain ⟨m,z,u,k⟩ := mem_filter.mp e
    exact dormette_bridge (mem_Icc.mp m).1 (h z u).1 (h z u).2 k
  exact v a d t f S (fun z => chambrayD R N z/N) fun z u =>
    ⟨div_nonneg (chambray_D_nonneg ..) (by positivity),dormette_rate (h z u).1 u R⟩

lemma dormette_unseen (t : ∀ x ∈ Icc 1 H, Stays N x)
    (q : N < z) : ginghamBill H N z = 0 := by
  rw [velvet_column]
  refine sum_eq_zero fun x e => le_antisymm ?_ (velvet_nonneg ..)
  exact le_of_not_gt fun p => q.not_ge (taffeta_exit p (t x e))

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_namer (q : N < z) (v : ginghamBill H N z ≠ 0) :
    z ∈ (Icc 1 H).image (dormetteLabel N) := by
  by_contra g
  apply v
  rw [velvet_column]
  refine sum_eq_zero fun x e => le_antisymm ?_ (velvet_nonneg ..)
  apply le_of_not_gt
  intro u
  have t : 0 ≤ mark (path N x) z := by unfold mark flag;split <;>norm_num
  have l := t.trans_lt (velvet_live u)
  obtain ⟨y,h⟩ := card_pos.mp (Nat.cast_pos.mp l)
  obtain ⟨c,k⟩ := mem_filter.mp h
  obtain ⟨i,rfl,r⟩ := mem_path.mp c
  have b : DormetteExit N x z := ⟨q,i,r,k⟩
  exact g (mem_image.mpr ⟨x,e,b.label⟩)

lemma dormette_list (S : Finset ℕ) (H N : ℕ) (h : ∀ z ∈ S, N < z) :
    (S.filter fun z => ginghamBill H N z ≠ 0).card ≤ H := by
  have r : S.filter (fun z => ginghamBill H N z ≠ 0) ⊆
      (Icc 1 H).image (dormetteLabel N) := by
    intro z e
    obtain ⟨p,v⟩ := mem_filter.mp e
    exact dormette_namer (h z p) v
  exact (card_le_card r).trans (card_image_le.trans (by simp))

/-- Uniform clipping, even if the labels and clipping level change together. -/
theorem dormette_clip :
    ∃ B : ℝ, 0 < B ∧ ∀ {H N R : ℕ}, 0 < N → 0 < H → R ≤ N →
      ∀ S : Finset ℕ, (∀ z ∈ S, N < z) → ∀ δ : ℝ, 0 ≤ δ →
      (∑ z ∈ S, min δ ((chambrayD R N z/N) ^ (193/200:ℝ))) ≤
        H*δ+B*((H:ℝ)^(-(3:ℝ)/200)+(N:ℝ)^(-(19:ℝ)/100000)) := by
  obtain ⟨B,p,v⟩ := dormette_exterior
  refine ⟨B,p,?_⟩
  intro H N R a d b S h δ u
  rw [← sum_filter_add_sum_filter_not S (fun z => ginghamBill H N z ≠ 0)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (fun z _ => min_le_left _ _)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dormette_list S H N h)) u
  refine (sum_le_sum (fun z _ => min_le_right _ _)).trans (v a d b _ ?_)
  intro z e
  obtain ⟨m,r⟩ := mem_filter.mp e
  exact ⟨h z m,not_not.mp r⟩

end CollatzConjecture.Ceiling.LateExitPowerTail

namespace CollatzConjecture.Ceiling.LateExitPowerTail
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock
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

lemma dormette_small (h : R ≤ H) (u : ∀ z ∈ S, N < z) (v : 0 ≤ δ) :
    (∑ z ∈ S, min δ ((chambrayD R N z/N) ^ (193/200:ℝ))) ≤ H*δ := by
  let I := S.filter fun z => ginghamBill H N z ≠ 0
  let f (z : ℕ) := min δ ((chambrayD R N z/N) ^ (193/200:ℝ))
  have g : (∑ z ∈ I, f z) = ∑ z ∈ S, f z := by
    refine sum_subset (filter_subset ..) fun z e b => ?_
    have w : ginghamBill H N z = 0 := by
      by_contra l
      exact b (mem_filter.mpr ⟨e,l⟩)
    have r : chambrayD R N z = 0 := by
      refine sum_eq_zero fun x m => velvet_low ?_ w
      exact Icc_subset_Icc le_rfl h (mem_filter.mp m).1
    simp [f,r,Real.zero_rpow (by norm_num : (193/200:ℝ) ≠ 0),min_eq_right v]
  rw [← g]
  refine (sum_le_sum (fun z _ => show f z ≤ δ from min_le_left ..)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dormette_list S H N u)) v

/-- Uniform integrability of the clipped late powers over all ceilings,
subsamples, and finite selections of exterior rows. -/
theorem dormette_uniform (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {N R : ℕ}, R ≤ N → ∀ S : Finset ℕ, (∀ z ∈ S, N < z) →
      (∑ z ∈ S, min δ ((chambrayD R N z/N) ^ (193/200:ℝ))) < ε := by
  obtain ⟨B,q,v⟩ := dormette_clip
  have t : Tendsto (fun H : ℕ => B*((H:ℝ)^(-(3:ℝ)/200)+(H:ℝ)^(-(19:ℝ)/100000)))
      atTop (𝓝 0) := by
    have d := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/200)).comp
      tendsto_natCast_atTop_atTop).add ((tendsto_rpow_neg_atTop
      (by norm_num : (0:ℝ) < 19/100000)).comp tendsto_natCast_atTop_atTop)).const_mul B
    simpa only [Function.comp_def,neg_div,add_zero,mul_zero] using d
  obtain ⟨H,m,d⟩ := ((t.eventually (gt_mem_nhds (half_pos p))).and (eventually_gt_atTop 0)).exists
  let δ := ε/2/H
  have l : 0 < δ := by unfold δ; positivity
  have f : (H:ℝ)*δ = ε/2 := by unfold δ;field_simp
  refine ⟨δ,l,?_⟩
  intro N R g S a
  rcases le_or_gt N H with e|e
  · exact (dormette_small (g.trans e) a l.le).trans_lt (f.trans_lt (half_lt_self p))
  refine (v (d.trans e) d g S a δ l.le).trans_lt ?_
  rw [f]
  have k := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (H:ℝ))
    (by exact_mod_cast e.le : (H:ℝ) ≤ N) (by norm_num : -(19:ℝ)/100000 ≤ 0)
  linarith only [m,mul_le_mul_of_nonneg_left k q.le]

end CollatzConjecture.Ceiling.LateExitPowerTail
