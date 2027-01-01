import Collatz.Community.Ledger.TiltedMeasureComparison
import Collatz.Community.Ledger.UniformPairApproximation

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
# Reciprocal class squares for the two terms in the parent identity

Formalizes the last two comparisons in n-d6b5035b58 on top of
TiltedMeasureComparison and UniformPairApproximation.

Use the nonperiodic destination rule in both arms. Stops preserve
agreement at a nonperiodic ordinary site, including a meeting at a
skipped ordinary iterate. For each of the two tail labels, first
take the finite table on the retained units, then group it into
squares of sums of reciprocals. The factor 2 is applied only to
bounded paths missing 1 that share a nonperiodic site.

* tilt_infinite and tilt_foreign compare the two terms separately.
* tilt_magnet and tilt_head give the limiting comparison and the
  bound on every finite parent excess from index 4 onwards.
* tilt_squares and tilt_stage give exact finite class decompositions.
* tilt_criterion removes the law witnesses from the equivalence.
  The class tests use whole orbits. No vanishing proof is claimed.
-/

namespace CollatzConjecture.Ceiling.ReciprocalParentComparison
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount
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

def tiltOpen (x : ℕ) := ¬Cyclic x

lemma tabby_track (v : CamletFirst C tiltOpen camletLog t x y) :
    reachesTarget y x := by
  rw [← v.endpt]
  exact burlap_track x t

lemma tabby_keep (v : CamletFirst C tiltOpen camletLog t x y) (l : ¬Cyclic x) :
    ¬Cyclic y := by
  intro u
  rcases t.eq_zero_or_pos with e|e
  · have w := v.endpt
    rw [e,Function.iterate_zero_apply] at w
    exact l (w.symm ▸ u)
  obtain ⟨i,p,_,_,a⟩ := not_not.mp (v.before (t-1) (Nat.sub_lt e (by decide)))
  apply a
  rw [← Function.iterate_add_apply,show i+(t-1)=i-1+t by omega,Function.iterate_add_apply,
    v.endpt]
  exact burlap_cyclic u _

lemma tabby_open (a : DenimJoint x y) : ¬Cyclic x := by
  obtain ⟨z,l,v,_⟩ := a
  exact fun c => l (c.forward v)

lemma tabby_joint (p : CamletFirst C tiltOpen camletLog t x u) :
    DenimJoint x y ↔ DenimJoint u y := by
  have b := tabby_track p
  constructor
  · intro a
    have g := tabby_keep p (tabby_open a)
    obtain ⟨z,l,v,h⟩ := a
    rcases ordered_hits b v with d|d
    · exact ⟨z,l,d,h⟩
    exact ⟨u,g,⟨0,rfl⟩,follows h d⟩
  rintro ⟨z,l,m,n⟩
  exact ⟨z,l,follows b m,n⟩

lemma tabby_joint_right (p : CamletFirst C tiltOpen camletLog t y v) :
    DenimJoint x y ↔ DenimJoint x v :=
  ⟨fun h => lawn_flip ((tabby_joint p).mp (lawn_flip h)),
    fun h => lawn_flip ((tabby_joint p).mpr (lawn_flip h))⟩

end CollatzConjecture.Ceiling.ReciprocalParentComparison

namespace CollatzConjecture.Ceiling.ReciprocalParentComparison
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}
variable {F : ℕ → ℕ → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

noncomputable def tiltMatch (P : ℕ → Prop) (x y : ℕ) :=
  flag (DenimJoint x y ∧ P x)

lemma tabby_range (P : ℕ → Prop) (x y : ℕ) :
    0 ≤ tiltMatch P x y ∧ tiltMatch P x y ≤ 1 := by
  unfold tiltMatch flag
  split <;> norm_num

lemma tabby_pair (h : ∀ x y, reachesTarget y x → (P x ↔ P y)) (C : ℝ) :
    TiltPair C tiltOpen (tiltMatch P) := by
  constructor
  · intro y
    refine ⟨fun x => tabby_range P x y,?_,?_⟩
    · intro t x u v
      rw [tiltMatch,tiltMatch,tabby_joint v,h x u (tabby_track v)]
    intro x n
    exact ite_eq_right (fun k => n (tabby_open k.1))
  intro x
  refine ⟨fun y => tabby_range P x y,?_,?_⟩
  · intro t y v e
    rw [tiltMatch,tiltMatch,tabby_joint_right e]
  intro y n
  exact ite_eq_right (fun k => n (tabby_open (lawn_flip k.1)))

lemma tabby_event (h : CommonLaw μ) (k : ∀ x y, Q (Common x y) ↔ DenimJoint x y ∧ P x) :
    Tendsto (fun N : ℕ => (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, tiltMatch P x y)/((N:ℝ)*N))
      atTop (𝓝 (μ Q)) := by
  refine (event_limit h Q).congr fun N => ?_
  simp only [mean,square,sum_product,sq,tiltMatch,k]

noncomputable def tiltClassMass (C : ℝ) (P : ℕ → Prop) :=
  tiltSquare C tiltOpen (tiltMatch P)

theorem tabby_compare (g : TiltSlope C) (v : DescentPrices C X Y) (h : CommonLaw μ)
    (l : ∀ x y, reachesTarget y x → (P x ↔ P y))
    (k : ∀ x y, Q (Common x y) ↔ DenimJoint x y ∧ P x) :
    Tendsto (fun N => tiltTable C tiltOpen N N (tiltMatch P)) atTop (𝓝 (tiltClassMass C P)) ∧
    X^2*tiltClassMass C P ≤ μ Q ∧ μ Q ≤ Y^2*tiltClassMass C P :=
  tilt_square g tilt_transient (tabby_pair l C) v (tabby_event h k)

end CollatzConjecture.Ceiling.ReciprocalParentComparison

namespace CollatzConjecture.Ceiling.ReciprocalParentComparison
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}
variable {F : ℕ → ℕ → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

def tiltEscape (x : ℕ) := ¬Bounded x

theorem tilt_infinite (g : TiltSlope C) (v : DescentPrices C X Y) (h : CommonLaw μ) :
    Tendsto (fun N => tiltTable C tiltOpen N N (tiltMatch tiltEscape)) atTop
      (𝓝 (tiltClassMass C tiltEscape)) ∧
    X^2*tiltClassMass C tiltEscape ≤ μ Set.Infinite ∧
    μ Set.Infinite ≤ Y^2*tiltClassMass C tiltEscape :=
  tabby_compare g v h (fun _ _ l => not_congr (ancestor_bounded l)) (fun _ _ => lawn_infinite)

theorem tilt_foreign (g : TiltSlope C) (v : DescentPrices C X Y) (h : CommonLaw μ) :
    Tendsto (fun N => tiltTable C tiltOpen N N (tiltMatch Other)) atTop
      (𝓝 (tiltClassMass C Other)) ∧
    X^2*tiltClassMass C Other ≤ μ OtherFork ∧
    μ OtherFork ≤ Y^2*tiltClassMass C Other :=
  tabby_compare g v h (fun _ _ l => denim_stable other_stable l) (fun _ _ => lawn_fork)

noncomputable def tiltMagnet (C : ℝ) :=
  tiltClassMass C tiltEscape + 2*tiltClassMass C Other

noncomputable def tiltStage (C : ℝ) (N : ℕ) :=
  tiltTable C tiltOpen N N (tiltMatch tiltEscape) + 2*tiltTable C tiltOpen N N (tiltMatch Other)

theorem tilt_magnet (g : TiltSlope C) (v : DescentPrices C X Y) (h : CommonLaw μ) :
    Tendsto (tiltStage C) atTop (𝓝 (tiltMagnet C)) ∧
    X^2*tiltMagnet C ≤ obstruction μ ∧ obstruction μ ≤ Y^2*tiltMagnet C := by
  obtain ⟨p,a,b⟩ := tilt_infinite g v h
  obtain ⟨q,d,e⟩ := tilt_foreign g v h
  refine ⟨p.add (q.const_mul 2),?_⟩
  rw [obstruction,tiltMagnet]
  constructor <;> linarith only [a,b,d,e]

theorem tilt_head {b : ℕ → ℝ} (g : TiltSlope C) (v : DescentPrices C X Y)
    (p : DensityList b) (h : CommonLaw μ) (k : 4 ≤ K) :
    targetExcess K b ≤ Y^2*tiltMagnet C :=
  (head_le_obstruction p h k).trans (tilt_magnet g v h).2.2

theorem tilt_zero (s : Real.sqrt 3/2 < C) (p : C < 1) (h : CommonLaw μ) :
    tiltMagnet C = 0 ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨X,Y,v⟩ := descent_prices s p
  obtain ⟨_,u,l⟩ := tilt_magnet (tilt_slope s p) v h
  have x := v.lower
  have y := v.upper
  rw [← obstruction_zero_iff h]
  constructor
  · intro b
    rw [b,mul_zero] at u l
    exact le_antisymm l u
  intro b
  rw [b] at u l
  exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact u)
    (by positivity : 0 < X^2)) (le_of_mul_le_mul_left (by rw [mul_zero]; exact l)
      (by positivity : 0 < Y^2))

end CollatzConjecture.Ceiling.ReciprocalParentComparison

namespace CollatzConjecture.Ceiling.ReciprocalParentComparison
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}
variable {F : ℕ → ℕ → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

lemma tabby_trans (h : DenimJoint x y) (l : DenimJoint y z) : DenimJoint x z := by
  obtain ⟨a,p,u,v⟩ := h
  obtain ⟨b,q,w,e⟩ := l
  rcases ordered_hits v w with d|d
  · exact ⟨b,q,follows u d,e⟩
  exact ⟨a,p,u,follows e d⟩

noncomputable def tiltGroup (C : ℝ) (N x : ℕ) :=
  (tiltList C tiltOpen N).filter (DenimJoint x)

noncomputable def tiltBlocks (C : ℝ) (N : ℕ) (P : ℕ → Prop) :=
  ((tiltList C tiltOpen N).filter P).image (tiltGroup C N)

lemma tabby_self (v : y ∈ tiltList C tiltOpen N) : y ∈ tiltGroup C N y :=
  mem_filter.mpr ⟨v,y,(tilt_list.mp v).2.2.2.1,⟨0,rfl⟩,⟨0,rfl⟩⟩

lemma tabby_eq (v : y ∈ tiltList C tiltOpen N) :
    tiltGroup C N y = tiltGroup C N x ↔ DenimJoint x y := by
  constructor
  · intro l
    have w := tabby_self v
    rw [l] at w
    exact (mem_filter.mp w).2
  intro l
  ext z
  simp only [tiltGroup,mem_filter]
  exact and_congr_right (fun _ => ⟨tabby_trans l,tabby_trans (lawn_flip l)⟩)

lemma tabby_fiber (h : ∀ x y, reachesTarget y x → (P x ↔ P y)) (u : P x) :
    (((tiltList C tiltOpen N).filter P).filter fun y =>
      tiltGroup C N y = tiltGroup C N x) = tiltGroup C N x := by
  ext y
  constructor
  · intro e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨(mem_filter.mp a).1,(tabby_eq (mem_filter.mp a).1).mp b⟩
  intro e
  obtain ⟨a,b⟩ := mem_filter.mp e
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨a,?_⟩,(tabby_eq a).mpr b⟩
  obtain ⟨z,_,p,q⟩ := b
  exact (h y z q).mpr ((h x z p).mp u)

end CollatzConjecture.Ceiling.ReciprocalParentComparison

namespace CollatzConjecture.Ceiling.ReciprocalParentComparison
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds GeometricRecordClock TiltedBranchBalance LocalDescentLower TiltedMeasureComparison UniformPairApproximation PassageCount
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

variable {μ : (Set ℕ → Prop) → ℝ} {Q : Set ℕ → Prop}
variable {F : ℕ → ℕ → ℝ}
variable {W₀ : ℕ → ℕ → Prop}

lemma tabby_row (C : ℝ) (P : ℕ → Prop) (N : ℕ) :
    tiltTable C tiltOpen N N (tiltMatch P) =
      ∑ y ∈ (tiltList C tiltOpen N).filter P, (1/(y:ℝ))*targetFee (tiltGroup C N y) := by
  rw [tiltTable,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases u : P y
  · rw [ite_eq_left u,targetFee,tiltGroup,sum_filter,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases v : DenimJoint y z
    · simp [tiltMatch,flag,u,v,div_eq_mul_inv,mul_comm]
    simp [tiltMatch,flag,v]
  simp [tiltMatch,flag,u]

noncomputable def tiltSquares (C : ℝ) (N : ℕ) (P : ℕ → Prop) :=
  ∑ G ∈ tiltBlocks C N P, (targetFee G)^2

theorem tilt_squares (C : ℝ) (N : ℕ)
    (h : ∀ x y, reachesTarget y x → (P x ↔ P y)) :
    tiltTable C tiltOpen N N (tiltMatch P) = tiltSquares C N P := by
  rw [tabby_row,tiltSquares,tiltBlocks]
  symm
  apply sum_image'
  intro x v
  have u := (mem_filter.mp v).2
  rw [tabby_fiber h u,sq]
  conv_lhs => lhs; rw [targetFee]
  rw [sum_mul]
  refine sum_congr rfl fun y e => ?_
  obtain ⟨b,a⟩ := mem_filter.mp e
  rw [(tabby_eq b).mpr a]

theorem tilt_stage (C : ℝ) (N : ℕ) :
    tiltStage C N = tiltSquares C N tiltEscape + 2*tiltSquares C N Other := by
  rw [tiltStage,tilt_squares C N (P:=tiltEscape)
    (fun _ _ l => not_congr (ancestor_bounded l)),
    tilt_squares C N (P:=Other) (fun _ _ l => denim_stable other_stable l)]

theorem tilt_criterion (s : Real.sqrt 3/2 < C) (p : C < 1) :
    (Tendsto (fun N => tiltSquares C N tiltEscape + 2*tiltSquares C N Other) atTop (𝓝 0)) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨μ,h⟩ := common_law
  obtain ⟨X,Y,v⟩ := descent_prices s p
  have l := (tilt_magnet (tilt_slope s p) v h).1
  simp_rw [← tilt_stage]
  rw [← tilt_zero s p h]
  exact ⟨fun q => tendsto_nhds_unique l q,fun u => u ▸ l⟩

end CollatzConjecture.Ceiling.ReciprocalParentComparison
