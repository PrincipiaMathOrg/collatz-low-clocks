import Collatz.Community.Ledger.LateExitPowerTail
import Collatz.Community.Ledger.TritLayerBounds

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
# Early versus late powers on an arbitrary list of payments

Use a positive ordinary box at N >= 64, any sample R <= N and
normalization by N. The sample is restricted only in the numerator.

* viyella_square bounds the second moment of actual early payments.
  Compress to the last odd site, preserving all earlier odd departures,
  then apply the project's unrestricted TritLayerBounds.loden_square.
* viyella_mix separates labels listed by starts through H at this
  ceiling from labels controlled by LateExitPowerTail.dormette_exterior.
* viyella_comparison checks that the difference of the full and early
  row moments at s = 193/200 recovers the actual late row moment to
  one-sided error O(N^(-19/100000)). This holds even on changing lists.

The finite analytic split is checked here. The calibration to an infinite
rational tree law and the limiting class identification are separate.
-/

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

/-- The actual complementary part. It is zero at all interior labels. -/
noncomputable def viyellaA (R N z : ℕ) :=
  ginghamBill R N z - chambrayD R N z

noncomputable def viyellaStarts (R N z : ℕ) :=
  (Icc 1 R).filter fun x => DormetteExit N x z ∧ ¬ ChambrayLate N (Nat.log 3 N) x z

lemma viyella_paid (q : N < z) (u : 0 < velvetAt N x z) : DormetteExit N x z := by
  have t : 0 ≤ mark (path N x) z := by unfold mark flag;split <;>norm_num
  have l := t.trans_lt (velvet_live u)
  obtain ⟨y,h⟩ := card_pos.mp (Nat.cast_pos.mp l)
  obtain ⟨c,k⟩ := mem_filter.mp h
  obtain ⟨i,rfl,r⟩ := mem_path.mp c
  exact ⟨q,i,r,k⟩

lemma viyella_card (R N z : ℕ) : viyellaA R N z = ((viyellaStarts R N z).card:ℝ) := by
  let P := fun x => ChambrayLate N (Nat.log 3 N) x z
  have a : viyellaA R N z = ∑ x ∈ (Icc 1 R).filter (fun x => ¬ P x), velvetAt N x z := by
    rw [viyellaA,velvet_column,← sum_filter_add_sum_filter_not (Icc 1 R) P,chambrayD]
    exact add_sub_cancel_left ..
  rw [a,viyellaStarts,← sum_boole,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases v : P x
  · rw [ite_eq_right (not_not.mpr v),ite_eq_right (fun k => k.2 v)]
  rw [ite_eq_left v]
  have q : N < z := lt_of_not_ge fun d => v (Or.inl d)
  by_cases e : DormetteExit N x z
  · rw [e.paid,ite_eq_left ⟨e,v⟩]
  rw [ite_eq_right (fun k => e k.1)]
  exact le_antisymm (le_of_not_gt fun p => e (viyella_paid q p)) (velvet_nonneg ..)

lemma viyella_nn (R N z : ℕ) : 0 ≤ viyellaA R N z := by rw [viyella_card]; positivity

end CollatzConjecture.Ceiling.EarlyLatePowerComparison

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

def viyellaParent (z : ℕ) := (z-1)/3

lemma viyella_image (a : R ≤ N) (u : x ∈ viyellaStarts R N z) :
    z = 3*viyellaParent z+1 ∧ viyellaParent z ∈ lodenHigh N ∧
      x ∈ lodenEarly N (Nat.log 3 N) (viyellaParent z) := by
  obtain ⟨k,⟨q,i,v,r⟩,w⟩ := mem_filter.mp u
  have b : ¬ Even (collatzStep^[i] x) := by
    intro g
    rw [collatzStep,ite_eq_left g] at r
    have := v i le_rfl
    omega
  have p := r
  rw [collatzStep,ite_eq_right b] at p
  have s : viyellaParent z = collatzStep^[i] x := by unfold viyellaParent;omega
  rw [s]
  refine ⟨p.symm,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (v _ le_rfl)),
    by omega⟩,?_⟩
  obtain ⟨t,e,f,_⟩ := dormette_clock b
  rw [loden_early_mem]
  refine ⟨Icc_subset_Icc le_rfl a k,t,e,?_⟩
  rw [f]
  exact le_of_not_gt fun h => w (Or.inr ⟨i,v,r,h⟩)

lemma viyella_live (a : R ≤ N) (u : 0 < viyellaA R N z) :
    z = 3*viyellaParent z+1 ∧ viyellaParent z ∈ lodenHigh N := by
  rw [viyella_card] at u
  obtain ⟨x,h⟩ := card_pos.mp (Nat.cast_pos.mp u)
  exact ⟨(viyella_image a h).1,(viyella_image a h).2.1⟩

lemma viyella_layer (a : R ≤ N) (z : ℕ) :
    viyellaA R N z ≤ ((lodenEarly N (Nat.log 3 N) (viyellaParent z)).card:ℝ) := by
  rw [viyella_card]
  exact Nat.cast_le.mpr (card_le_card fun _ h => (viyella_image a h).2.2)

theorem viyella_square (h : 64 ≤ N) (a : R ≤ N) (S : Finset ℕ) :
    ∑ z ∈ S, viyellaA R N z ^ 2 ≤ 1000*((Nat.log 3 N:ℝ)+1)^2*N := by
  let I := S.filter fun z => 0 < viyellaA R N z
  have g : (∑ z ∈ I, viyellaA R N z ^ 2) = ∑ z ∈ S, viyellaA R N z ^ 2 := by
    refine sum_subset (filter_subset ..) fun z e b => ?_
    have f : viyellaA R N z = 0 := le_antisymm
      (le_of_not_gt fun t => b (mem_filter.mpr ⟨e,t⟩)) (viyella_nn ..)
    rw [f];norm_num
  have k (z) (e : z ∈ I) := viyella_live a (mem_filter.mp e).2
  have u : Set.InjOn viyellaParent I := by
    intro x e y p d
    exact (k x e).1.trans ((congrArg (fun m => 3*m+1) d).trans (k y p).1.symm)
  rw [← g]
  refine le_trans ?_ (loden_square h (Nat.pow_log_le_self 3 (by omega)))
  refine verel_inject (f:=viyellaParent) (fun _ => sq_nonneg _) (fun z e => (k z e).2)
    u fun z _ => ?_
  exact pow_le_pow_left₀ (viyella_nn ..) (viyella_layer a z) 2

end CollatzConjecture.Ceiling.EarlyLatePowerComparison

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

lemma viyella_normalized (h : 64 ≤ N) (a : R ≤ N) (S : Finset ℕ) :
    ∑ z ∈ S, (viyellaA R N z/N)^2 ≤ 1000*((Nat.log 3 N:ℝ)+1)^2/N := by
  have p : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  simp_rw [div_pow]
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (viyella_square h a S) (by positivity)).trans_eq ?_
  field_simp

lemma viyella_selected (h : 64 ≤ N) (a : R ≤ N) (c : S.card ≤ H) :
    (∑ z ∈ S, (viyellaA R N z/N) ^ (193/200:ℝ)) ≤
      (H:ℝ)^(207/400:ℝ) * (1000*((Nat.log 3 N:ℝ)+1)^2/N)^(193/400:ℝ) := by
  let f (z : ℕ) := (viyellaA R N z/N)^2
  have q (z : ℕ) : f z ^ (193/400:ℝ) = (viyellaA R N z/N) ^ (193/200:ℝ) := by
    have r := viyella_nn R N z
    unfold f
    rw [← Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(193/400)=193/200 by norm_num]
  have d := dormette_holder (w:=f) (by norm_num : (0:ℝ) < 193/400) (by norm_num)
    (fun z => sq_nonneg _) S
  simp only [q,show (1:ℝ)-193/400=207/400 by norm_num] at d
  have v : 0 ≤ ∑ z ∈ S, f z := sum_nonneg fun _ _ => sq_nonneg _
  exact d.trans (mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr c) (by norm_num))
    (Real.rpow_le_rpow v (viyella_normalized h a S) (by norm_num))
    (Real.rpow_nonneg v _) (by positivity))

/-- The nonnegative loss caused by grouping early and late payments. -/
noncomputable def viyellaLoss (R N z : ℕ) :=
  (viyellaA R N z/N) ^ (193/200:ℝ) + (chambrayD R N z/N) ^ (193/200:ℝ) -
    (ginghamBill R N z/N) ^ (193/200:ℝ)

lemma viyella_loss (R N z : ℕ) :
    0 ≤ viyellaLoss R N z ∧ viyellaLoss R N z ≤ (viyellaA R N z/N) ^ (193/200:ℝ) ∧
      viyellaLoss R N z ≤ (chambrayD R N z/N) ^ (193/200:ℝ) := by
  have a : 0 ≤ viyellaA R N z/N := div_nonneg (viyella_nn ..) (by positivity)
  have b : 0 ≤ chambrayD R N z/N := div_nonneg (chambray_D_nonneg ..) (by positivity)
  have g : ginghamBill R N z/N = viyellaA R N z/N + chambrayD R N z/N := by
    rw [← add_div,viyellaA,sub_add_cancel]
  have u := Real.rpow_le_rpow a (le_add_of_nonneg_right b) (by norm_num : (0:ℝ) ≤ 193/200)
  have v := Real.rpow_le_rpow b (le_add_of_nonneg_left a) (by norm_num : (0:ℝ) ≤ 193/200)
  rw [viyellaLoss,g]
  exact ⟨sub_nonneg.mpr (Real.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)),
    by linarith only [v],by linarith only [u]⟩

end CollatzConjecture.Ceiling.EarlyLatePowerComparison

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

lemma viyella_inside (h : z ≤ N) (R : ℕ) : viyellaLoss R N z = 0 := by
  rw [viyellaLoss,viyellaA,chambray_D_inside h,sub_self,zero_div,
    Real.zero_rpow (by norm_num : (193/200:ℝ) ≠ 0),zero_add,sub_self]

theorem viyella_mix :
    ∃ B : ℝ, 0 < B ∧ ∀ {N R H : ℕ}, 64 ≤ N → R ≤ N → 0 < H →
      ∀ S : Finset ℕ, (∑ z ∈ S, viyellaLoss R N z) ≤
        (H:ℝ)^(207/400:ℝ) * (1000*((Nat.log 3 N:ℝ)+1)^2/N)^(193/400:ℝ) +
          B*((H:ℝ)^(-(3:ℝ)/200)+(N:ℝ)^(-(19:ℝ)/100000)) := by
  obtain ⟨B,p,v⟩ := dormette_exterior
  refine ⟨B,p,?_⟩
  intro N R H h a d S
  let I := S.filter fun z => N < z
  have g : (∑ z ∈ I, viyellaLoss R N z) = ∑ z ∈ S, viyellaLoss R N z := by
    refine sum_subset (filter_subset ..) fun z e b => ?_
    exact viyella_inside (le_of_not_gt fun t => b (mem_filter.mpr ⟨e,t⟩)) _
  have f := dormette_list I H N fun z e => (mem_filter.mp e).2
  rw [← g,← sum_filter_add_sum_filter_not I (fun z => ginghamBill H N z ≠ 0)]
  refine add_le_add ?_ ?_
  · exact (sum_le_sum fun z _ => (viyella_loss ..).2.1).trans (viyella_selected h a f)
  refine (sum_le_sum fun z _ => (viyella_loss ..).2.2).trans (v (by omega) d a _ ?_)
  intro z e
  obtain ⟨m,r⟩ := mem_filter.mp e
  exact ⟨(mem_filter.mp m).2,not_not.mp r⟩

lemma viyella_log (a : 0 < N) : (Nat.log 3 N:ℝ)+1 ≤ 32*(N:ℝ)^(1/16:ℝ) := by
  let n := Nat.log 3 N
  have b : (1:ℝ)+1/32 ≤ 3^(1/16:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/16*(16:ℕ) = 1 by norm_num,Real.rpow_one]
    norm_num
  have s := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/32 by norm_num) n
  have t := s.trans (pow_le_pow_left₀ (by norm_num) b _)
  rw [Real.rpow_pow_comm (by positivity)] at t
  have u := t.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 3 a.ne' : (3:ℝ)^n ≤ N) (by norm_num))
  change (n:ℝ)+1 ≤ _
  linarith only [u]

end CollatzConjecture.Ceiling.EarlyLatePowerComparison

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

noncomputable def viyellaB : ℝ := (2:ℝ)^(207/400:ℝ) * (1000*32^2:ℝ)^(193/400:ℝ)

lemma viyella_price (a : 0 < N) (h : (H:ℝ) ≤ 2*(N:ℝ)^(4/5:ℝ)) :
    (H:ℝ)^(207/400:ℝ) * (1000*((Nat.log 3 N:ℝ)+1)^2/N)^(193/400:ℝ) ≤
      viyellaB*(N:ℝ)^(-(19:ℝ)/100000) := by
  have p : 0 < (N:ℝ) := by positivity
  have e : (1:ℝ) ≤ N := by exact_mod_cast a
  have t : 1000*((Nat.log 3 N:ℝ)+1)^2/N ≤ (1000*32^2:ℝ)*(N:ℝ)^(-(7:ℝ)/8) := by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (viyella_log a) 2) (by norm_num)) p.le) ?_
    rw [mul_pow,← Real.rpow_mul_natCast p.le,← mul_assoc,mul_div_assoc,
      ← Real.rpow_sub_one p.ne',show (1:ℝ)/16*(2:ℕ)-1= -(7:ℝ)/8 by norm_num]
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 207/400))
    (Real.rpow_le_rpow (by positivity) t (by norm_num : (0:ℝ) ≤ 193/400))
    (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow (by norm_num) (by positivity),
    mul_mul_mul_comm,← Real.rpow_mul p.le,← Real.rpow_mul p.le,← Real.rpow_add p]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le e (by norm_num))
    (by positivity)

lemma viyella_tail (a : 0 < N) (h : (N:ℝ)^(4/5:ℝ) ≤ H) :
    (H:ℝ)^(-(3:ℝ)/200) ≤ (N:ℝ)^(-(19:ℝ)/100000) := by
  have p : 0 < (N:ℝ) := by positivity
  have e : (1:ℝ) ≤ N := by exact_mod_cast a
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h
    (by norm_num : -(3:ℝ)/200 ≤ 0)).trans ?_
  rw [← Real.rpow_mul p.le]
  exact Real.rpow_le_rpow_of_exponent_le e (by norm_num)

end CollatzConjecture.Ceiling.EarlyLatePowerComparison

namespace CollatzConjecture.Ceiling.EarlyLatePowerComparison
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail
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

/-- The mixing error is uniformly small on every selected list and
after restricting the numerator sample to R. -/
theorem viyella_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {N R : ℕ}, 64 ≤ N → R ≤ N →
      ∀ S : Finset ℕ, (∑ z ∈ S, viyellaLoss R N z) ≤ B*(N:ℝ)^(-(19:ℝ)/100000) := by
  obtain ⟨G,p,v⟩ := viyella_mix
  have b : 0 < viyellaB := by unfold viyellaB;positivity
  refine ⟨viyellaB+2*G,by positivity,?_⟩
  intro N R h a S
  let X := (N:ℝ)^(4/5:ℝ)
  let H := ⌈X⌉₊
  have g : 0 < N := by omega
  have t : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast g) (by norm_num)
  have f : X ≤ (H:ℝ) := Nat.le_ceil _
  have d : 0 < H := by exact_mod_cast (show (0:ℝ) < H by linarith only [t,f])
  have u : (H:ℝ) ≤ 2*X := by
    have e : (H:ℝ) < X+1 := Nat.ceil_lt_add_one (by linarith only [t])
    linarith only [t,e]
  have z := viyella_tail g f
  refine (v h a d S).trans ?_
  linarith only [viyella_price g u,mul_le_mul_of_nonneg_left z p.le]

noncomputable def viyellaMoment (S : Finset ℕ) (N : ℕ) (f : ℕ → ℝ) :=
  ∑ z ∈ S, (f z/N) ^ (193/200:ℝ)

/-- Actual row powers and the early correction bracket the late
moment. This does not substitute a limiting law for any part. -/
theorem viyella_comparison :
    ∃ B : ℝ, 0 < B ∧ ∀ {N R : ℕ}, 64 ≤ N → R ≤ N →
      ∀ S : Finset ℕ,
      let L := viyellaMoment S N (ginghamBill R N)
      let A := viyellaMoment S N (viyellaA R N)
      let D := viyellaMoment S N (chambrayD R N)
      L-A ≤ D ∧ D ≤ L-A+B*(N:ℝ)^(-(19:ℝ)/100000) := by
  obtain ⟨B,p,v⟩ := viyella_bound
  refine ⟨B,p,?_⟩
  intro N R h a S
  have g := sum_nonneg (s:=S) fun z _ => (viyella_loss R N z).1
  have b := v h a S
  simp only [viyellaLoss,sum_sub_distrib,sum_add_distrib] at g b
  simp only [viyellaMoment]
  constructor <;> linarith only [g,b]

end CollatzConjecture.Ceiling.EarlyLatePowerComparison
