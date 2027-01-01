import Collatz.Community.Ledger.EarlyLatePowerComparison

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
Unit branching with a specified arrival clock

Fix y not divisible by three. If t ≥ 6d and 3·2^t y ≤ 3^d N, then at
least 2^d distinct positive units reach y after exactly t+d ordinary
arrows inside N with exactly d odd departures. Undoing k halvings and
an odd step gives two unit choices with k in [1,6]. All leaves of a
positive generation are odd. Prepending halvings therefore aligns the
dates without merging any leaves.

If y already leads to an ordinary exit z after at most floor(log₃ N)−d
previous odd departures, those starts actually contribute on the early
side of z. The proof does not prescribe an entire parity history.
-/

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


/-- Odd, unit predecessors reached by first undoing between one and
six halvings and then undoing one odd step. -/
def RibandEdge (x y k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ 6 ∧ 3*x+1 = 2^k*y ∧ x%3 ≠ 0

def RibandPair (y k l : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ 4 ∧ k < l ∧ l ≤ 6 ∧
  (2^k*y%9 = 4 ∨ 2^k*y%9 = 7) ∧ (2^l*y%9 = 4 ∨ 2^l*y%9 = 7)

lemma riband_mod (h : y%3 ≠ 0) : ∃ k l, RibandPair y k l := by
  have t : y%9 = 1 ∨ y%9 = 2 ∨ y%9 = 4 ∨ y%9 = 5 ∨ y%9 = 7 ∨ y%9 = 8 := by omega
  rcases t with t|t|t|t|t|t
  · exact ⟨2,4,by norm_num [RibandPair]; omega⟩
  · exact ⟨1,3,by norm_num [RibandPair]; omega⟩
  · exact ⟨2,6,by norm_num [RibandPair]; omega⟩
  · exact ⟨3,5,by norm_num [RibandPair]; omega⟩
  · exact ⟨4,6,by norm_num [RibandPair]; omega⟩
  · exact ⟨1,5,by norm_num [RibandPair]; omega⟩

lemma riband_make (a : 1 ≤ k) (b : k ≤ 6) (e : 2^k*y%9 = 4 ∨ 2^k*y%9 = 7) :
    ∃ x, RibandEdge x y k := by
  exact ⟨(2^k*y-1)/3,a,b,by omega,by omega⟩

lemma RibandEdge.odd (h : RibandEdge x y k) : ¬ Even x := by
  obtain ⟨a,_,t,_⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [pow_add,pow_one,mul_assoc] at t
  rw [Nat.even_iff]
  omega

lemma riband_pair (h : y%3 ≠ 0) :
    ∃ x u k l, RibandEdge x y k ∧ RibandEdge u y l ∧ k ≤ 4 ∧ k < l ∧ x ≠ u := by
  obtain ⟨k,l,a,b,c,d,e,f⟩ := riband_mod h
  obtain ⟨x,g⟩ := riband_make a (by omega) e
  obtain ⟨u,i⟩ := riband_make (by omega) d f
  refine ⟨x,u,k,l,g,i,b,c,?_⟩
  have s := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) c)
    (show 0 < y by omega)
  rw [← g.2.2.1,← i.2.2.1] at s
  omega

end CollatzConjecture.Ceiling.UnitForestGrowth

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


noncomputable def ribandChildren (y : ℕ) :=
  (Icc 1 (64*y)).filter fun x => ∃ k, RibandEdge x y k

lemma RibandEdge.peak (h : RibandEdge x y k) : 2^k*y ≤ 64*y := by
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) h.2.1)

lemma RibandEdge.mem (h : RibandEdge x y k) : x ∈ ribandChildren y := by
  have g := h.peak
  rw [← h.2.2.1] at g
  have r := h.2.2.2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,k,h⟩

lemma riband_two (h : y%3 ≠ 0) : 2 ≤ (ribandChildren y).card := by
  obtain ⟨x,u,_,_,a,b,_,_,c⟩ := riband_pair h
  have v : ({x,u} : Finset ℕ) ⊆ ribandChildren y := by
    exact insert_subset a.mem (singleton_subset_iff.mpr b.mem)
  simpa [c] using card_le_card v

lemma riband_lt (a : RibandEdge x y k) (b : RibandEdge x u l) (v : k < l) : Even y := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt v)
  have f := a.2.2.1.symm.trans b.2.2.1
  rw [pow_add,pow_succ,mul_assoc,mul_assoc] at f
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) f
  exact ⟨2^t*u,by omega⟩

lemma riband_single (a : RibandEdge x y k) (b : RibandEdge x u l)
    (v : ¬ Even y) (w : ¬ Even u) : y = u := by
  have e : k = l := le_antisymm (le_of_not_gt fun t => w (riband_lt b a t))
    (le_of_not_gt fun t => v (riband_lt a b t))
  subst l
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) (a.2.2.1.symm.trans b.2.2.1)

lemma riband_double (a : ∀ y ∈ S, y%3 ≠ 0)
    (b : ∀ y ∈ S, ∀ u ∈ S, y ≠ u → ¬ Even y) :
    S.card*2 ≤ (S.biUnion ribandChildren).card := by
  have f : (↑S : Set ℕ).PairwiseDisjoint ribandChildren := by
    intro y h u i e
    refine disjoint_left.mpr fun x g v => ?_
    obtain ⟨k,w⟩ := (mem_filter.mp g).2
    obtain ⟨l,r⟩ := (mem_filter.mp v).2
    exact e (riband_single w r (b _ h _ i e) (b _ i _ h e.symm))
  rw [card_biUnion f]
  simpa using sum_le_sum (s:=S) (fun y h => riband_two (a y h))

end CollatzConjecture.Ceiling.UnitForestGrowth

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


/-- t ordinary arrows inside the box with d odd departures,
including the source and stopping before a departure from y. -/
def RibandTrace (N t d x y : ℕ) :=
  Visible t N x ∧ collatzStep^[t] x = y ∧ chambrayOdd t x = d

lemma riband_zero (a : y ≤ N) : RibandTrace N 0 0 y y := by
  refine ⟨?_,rfl,rfl⟩
  intro i h
  have : i = 0 := by omega
  simpa [this] using a

lemma RibandTrace.front (h : RibandTrace N t d (collatzStep x) y) (a : x ≤ N) :
    RibandTrace N (t+1) (d+if Even x then 0 else 1) x y := by
  refine ⟨?_,by rw [Function.iterate_succ_apply,h.2.1],by rw [chambrayOdd,h.2.2]⟩
  intro i u
  cases i with
  | zero => exact a
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact h.1 i (by omega)

lemma RibandTrace.halves (h : RibandTrace N t d u y) (a : 2^k*u ≤ N) :
    RibandTrace N (t+k) d (2^k*u) y := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc] at a ⊢
    have e : collatzStep (2*(2^k*u)) = 2^k*u := by simp [collatzStep]
    have v := ih (by omega)
    rw [← e] at v
    simpa [Nat.add_assoc] using v.front a

lemma RibandTrace.lift (h : RibandTrace N t d u y) (a : 2^k*u ≤ N)
    (e : RibandEdge x u k) : RibandTrace N (t+k+1) (d+1) x y := by
  have f : collatzStep x = 2^k*u := by rw [collatzStep,ite_eq_right e.odd,e.2.2.1]
  have v := h.halves a
  rw [← f] at v
  have g : x ≤ N := by rw [← e.2.2.1] at a; omega
  simpa [e.odd] using v.front g

lemma RibandTrace.join (h : RibandTrace N t d x y) (a : RibandTrace N j r y z) :
    RibandTrace N (j+t) (r+d) x z := by
  induction t generalizing x d with
  | zero =>
    obtain ⟨_,rfl,rfl⟩ := h
    exact a
  | succ t ih =>
    obtain ⟨u,v,rfl⟩ := h
    rw [Function.iterate_succ_apply] at v
    have g : RibandTrace N t (chambrayOdd t (collatzStep x)) (collatzStep x) y := by
      refine ⟨?_,v,rfl⟩
      intro i l
      rw [← Function.iterate_succ_apply]
      exact u _ (by omega)
    rw [chambrayOdd,← Nat.add_assoc,← Nat.add_assoc]
    exact (ih g).front (u 0 (by omega))

end CollatzConjecture.Ceiling.UnitForestGrowth

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


/-- The box condition includes the unshortened peaks between
consecutive odd sites. -/
def RibandRoom (N t d y : ℕ) := 3 * 2^t * y ≤ 3^d * N

lemma RibandRoom.smaller (a : RibandRoom N t d y) (b : j ≤ t) :
    RibandRoom N j d y := by
  exact le_trans (Nat.mul_le_mul_right y (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by decide : 0 < 2) b))) a

lemma riband_peak (h : RibandRoom N (6*(d+1)) (d+1) y) :
    64 * (2^(6*d)*y) ≤ 3^d*N := by
  unfold RibandRoom at h
  rw [Nat.mul_succ,pow_add,pow_succ'] at h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
  convert h using 1 <;> ring

lemma riband_prev (h : RibandRoom N (6*(d+1)) (d+1) y) :
    RibandRoom N (6*d) d y := by
  unfold RibandRoom
  rw [mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 64)) (riband_peak h)

noncomputable def ribandLevel (y : ℕ) : ℕ → Finset ℕ
  | 0 => {y}
  | d+1 => (ribandLevel y d).biUnion ribandChildren

lemma riband_node (a : y%3 ≠ 0) (v : x ∈ ribandLevel y d) :
    x%3 ≠ 0 ∧ (0 < d → ¬ Even x) := by
  cases d with
  | zero =>
    have e : x = y := by simpa [ribandLevel] using v
    exact ⟨e.symm ▸ a,by simp⟩
  | succ d =>
    obtain ⟨_,_,p⟩ := mem_biUnion.mp v
    obtain ⟨_,h⟩ := (mem_filter.mp p).2
    exact ⟨h.2.2.2,fun _ => h.odd⟩

lemma riband_growth (a : y%3 ≠ 0) (d : ℕ) : 2^d ≤ (ribandLevel y d).card := by
  induction d with
  | zero => simp [ribandLevel]
  | succ d ih =>
    rw [pow_succ,ribandLevel]
    refine le_trans (Nat.mul_le_mul_right 2 ih) (riband_double (fun _ v => (riband_node a v).1) ?_)
    intro x h u v e
    apply (riband_node a h).2
    by_contra! p
    have r : d = 0 := by omega
    simp [r,ribandLevel] at h v
    exact e (h.trans v.symm)

lemma riband_trace (h : RibandRoom N (6*d) d y) (v : x ∈ ribandLevel y d) :
    ∃ t, d ≤ t ∧ t ≤ 6*d ∧ 3^d*x ≤ 2^t*y ∧ RibandTrace N (t+d) d x y := by
  induction d generalizing x with
  | zero =>
    have e : x = y := by simpa [ribandLevel] using v
    subst x
    have r : y ≤ N := by
      simp [RibandRoom] at h
      omega
    exact ⟨0,by simp,by simp,by simp,riband_zero r⟩
  | succ d ih =>
    obtain ⟨u,g,p⟩ := mem_biUnion.mp v
    obtain ⟨k,e⟩ := (mem_filter.mp p).2
    obtain ⟨t,j,l,f,r⟩ := ih (riband_prev h) g
    have b : 2^k*u ≤ N := by
      refine e.peak.trans ?_
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^d)
      rw [mul_left_comm]
      refine le_trans (Nat.mul_le_mul_left 64 (f.trans ?_)) (riband_peak h)
      exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) l)
    have c := e.1
    have w := e.2.1
    refine ⟨t+k,by omega,by omega,?_,?_⟩
    · rw [pow_succ,pow_add,mul_assoc,mul_comm (2^t),mul_assoc]
      have m : 3*x ≤ 2^k*u := by rw [← e.2.2.1];omega
      refine (Nat.mul_le_mul_left _ m).trans ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ f
    · rw [show t+k+(d+1) = t+d+k+1 by omega]
      exact r.lift b e

end CollatzConjecture.Ceiling.UnitForestGrowth

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


lemma riband_core_lt (e : 2^k*x = 2^l*u) (v : k < l) : Even x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt v)
  rw [pow_add,pow_succ,mul_assoc,mul_assoc] at e
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) e
  exact ⟨2^t*u,by omega⟩

lemma riband_core (a : y%3 ≠ 0) (v : x ∈ ribandLevel y d)
    (w : u ∈ ribandLevel y d) (e : 2^k*x = 2^l*u) : x = u := by
  by_cases p : d = 0
  · simp [p,ribandLevel] at v w
    exact v.trans w.symm
  have h : 0 < d := by omega
  have b : k = l := le_antisymm
    (le_of_not_gt fun t => (riband_node a w).2 h (riband_core_lt e.symm t))
    (le_of_not_gt fun t => (riband_node a v).2 h (riband_core_lt e t))
  subst l
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) e

lemma riband_pad (h : RibandRoom N t d y) (b : 6*d ≤ t)
    (w : x ∈ ribandLevel y d) :
    ∃ k, RibandTrace N (t+d) d (2^k*x) y ∧ 3^d*(2^k*x) ≤ 2^t*y := by
  obtain ⟨j,_,l,f,r⟩ := riband_trace (h.smaller b) w
  refine ⟨t-j,?_⟩
  have v : 3^d*(2^(t-j)*x) ≤ 2^t*y := by
    rw [mul_left_comm]
    refine le_trans (Nat.mul_le_mul_left _ f) ?_
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : j ≤ t)]
  have g : 2^(t-j)*x ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^d)
    refine v.trans (le_trans ?_ h)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  rw [show t+d = j+d+(t-j) by omega]
  exact ⟨r.halves g,v⟩

lemma riband_unit (a : x%3 ≠ 0) (k : ℕ) : 2^k*x%3 ≠ 0 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    omega

/-- All starts hit the prescribed unit at an identical ordinary
date with exactly d odd departures. No first-hit assertion. -/
theorem riband_fixed (h : RibandRoom N t d y) (b : 6*d ≤ t) (a : y%3 ≠ 0) :
    ∃ S : Finset ℕ, 2^d ≤ S.card ∧ ∀ x ∈ S, x%3 ≠ 0 ∧
      RibandTrace N (t+d) d x y ∧ 3^d*x ≤ 2^t*y := by
  have f : ∀ x ∈ ribandLevel y d, ∃ k, RibandTrace N (t+d) d (2^k*x) y ∧
      3^d*(2^k*x) ≤ 2^t*y := fun _ p => riband_pad h b p
  choose! g hg using f
  let F := fun x => 2^(g x)*x
  have i : Set.InjOn F (ribandLevel y d) := fun _ v _ w e => riband_core a v w e
  refine ⟨(ribandLevel y d).image F,?_,?_⟩
  · rw [card_image_of_injOn i]
    exact riband_growth a d
  intro x v
  obtain ⟨u,p,rfl⟩ := mem_image.mp v
  exact ⟨riband_unit (riband_node a p).1 _,hg u p⟩

end CollatzConjecture.Ceiling.UnitForestGrowth

namespace CollatzConjecture.Ceiling.UnitForestGrowth
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier PassageCount GeometricRecordClock RetainedRecordBounds GeometricSurvivalTail SimultaneousRecordTail TiltedRecordUpper InwardBalance BulkComponentLaw ClippedComponentMass MaximalClassFrequencies JointGridLaw TritCollision TritLayerBounds BinaryGainOccupation BareCycleBalance CertifiedTargetMargin ComponentContrast DiagonalVisibility LinearEntranceBalance SmallEntranceCoverage SmallEntranceSquares LinearSelectorLaw LinearEntranceLimits UpperTargetMaximal EntrancePeakBounds LeastFailurePeak ShellPassagePowers ShellAgreementPowers LateEntranceTail FiniteTiltedExitCut SquareRootClock LateExitPowerTail EarlyLatePowerComparison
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


/-- An exterior payment with a visible date and at most the cutoff
many previous odd departures belongs to the actual early set. -/
lemma riband_early (a : R ≤ N) (u : x ≤ R) (p : x%3 ≠ 0) (v : N < z)
    (w : RibandTrace N i j x m) (e : collatzStep m = z) (b : j ≤ Nat.log 3 N) :
    x ∈ viyellaStarts R N z := by
  have g : collatzStep (collatzStep^[i] x) = z := by rw [w.2.1,e]
  have s : 1 ≤ x ∧ x ≤ min N R := by omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨s.1,u⟩,⟨v,i,w.1,g⟩,?_⟩
  rintro (f|⟨l,h,t,q⟩)
  · exact v.not_ge f
  have r := le_antisymm (dormette_first h v g) (dormette_first w.1 v t)
  rw [r,w.2.2] at q
  exact b.not_gt q

/-- All the displayed early starts exit at the same ordinary date,
after the same number of odd departures. R may be below the ceiling. -/
theorem riband_paid (a : y%3 ≠ 0) (v : N < z) (w : Visible i N y)
    (e : collatzStep (collatzStep^[i] y) = z)
    (h : RibandRoom N t d y) (b : 6*d ≤ t)
    (l : chambrayOdd i y + d ≤ Nat.log 3 N) (g : 2^t*y ≤ 3^d*R) (c : R ≤ N) :
    ∃ S : Finset ℕ, 2^d ≤ S.card ∧ S ⊆ viyellaStarts R N z ∧
      ∀ x ∈ S, RibandTrace N (t+d) d x y ∧
        RibandTrace N (i+(t+d)) (chambrayOdd i y + d) x (collatzStep^[i] y) := by
  obtain ⟨S,u,f⟩ := riband_fixed h b a
  have r : RibandTrace N i (chambrayOdd i y) y (collatzStep^[i] y) := ⟨w,rfl,rfl⟩
  refine ⟨S,u,?_,fun x p => ⟨(f x p).2.1,(f x p).2.1.join r⟩⟩
  intro x p
  obtain ⟨j,k,q⟩ := f x p
  exact riband_early c (Nat.le_of_mul_le_mul_left (q.trans g) (by positivity)) j v (k.join r) e l

/-- Pointwise lower bound for early row size. The same row can
also have late payers. No averaging over endpoints. -/
theorem riband_price (a : y%3 ≠ 0) (v : N < z) (w : Visible i N y)
    (e : collatzStep (collatzStep^[i] y) = z)
    (h : RibandRoom N (6*d) d y) (l : chambrayOdd i y + d ≤ Nat.log 3 N) :
    (2:ℝ)^d ≤ viyellaA N N z := by
  have g : 2^(6*d)*y ≤ 3^d*N := by
    refine le_trans ?_ h
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨_,u,f,_⟩ := riband_paid a v w e h le_rfl l g le_rfl
  rw [viyella_card]
  exact_mod_cast u.trans (card_le_card f)

end CollatzConjecture.Ceiling.UnitForestGrowth
