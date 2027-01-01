import Collatz.Community.Ledger.UniformRecordApproximation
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
# Finite recovery of the common-set obstruction, uniformly in both input lengths

The pair argument in n-94453df37c, extending UniformRecordApproximation.
The ordinary graph is used for testing a meeting, a hit of 1, and
repetition. The first transient minimum uses shortcut dates.

* lawn_restart and lawn_shift. Restart each path at its own first
  transient minimum. This preserves the existence of a common
  transient vertex, and hence the value of 1 for an infinite common
  set, 2 for OtherFork and 0 otherwise. No equality of clocks is used.
* lawn_uniform. Compute each site with finite lookahead and a finite
  return test. Run the finite pair test on the sites. For any positive
  epsilon there is ONE exceptional set E, of fraction at most epsilon
  in every initial interval. Off E in each input this gives the exact
  common-set score for all sufficiently large precisions independently
  in the two site computations and in the meeting test.
* lawn_rectangle and lawn_limit. The finite means approximate the full
  means uniformly in both lengths. Even choosing the common precision
  after seeing each pair gives convergence on squares to obstruction
  under CommonLaw, provided the precision floor goes to infinity.

This proves no effective onset or vanishing of the limiting score.
Uses CommonOrbitTests, SharedOrbitTails, CommonOrbitPower,
InverseSquareAgreement, InwardBalance and LocalBalanceSupport.
-/

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

lemma lawn_track (p : PiqueTrue t x u) : reachesTarget u x := by
  rw [← p.minimum.1.1]
  exact burlap_track x t

lemma lawn_keep (p : PiqueTrue t x u) (l : ¬ Cyclic x) : ¬ Cyclic u := by
  rcases p.minimum.2.1 with h|h
  · have e := p.minimum.1.1
    rw [h,Function.iterate_zero_apply] at e
    exact e ▸ l
  exact h

lemma lawn_flip (a : DenimJoint x y) : DenimJoint y x := by
  obtain ⟨z,l,v,h⟩ := a
  exact ⟨z,l,h,v⟩

lemma lawn_forward (p : PiqueTrue t x u) (a : DenimJoint x y) : DenimJoint u y := by
  obtain ⟨z,l,v,h⟩ := a
  have g : ¬Cyclic u := lawn_keep p (fun c => l (c.forward v))
  rcases ordered_hits (lawn_track p) v with b|b
  · exact ⟨z,l,b,h⟩
  exact ⟨u,g,⟨0,rfl⟩,follows h b⟩

/-- Existence of a shared transient point is unchanged when each
input moves to its own first transient minimum, at unrelated dates. -/
theorem lawn_restart (p : PiqueTrue t x u) (r : PiqueTrue s y v) :
    DenimJoint x y ↔ DenimJoint u v := by
  refine ⟨fun a => lawn_flip (lawn_forward r (lawn_flip (lawn_forward p a))),?_⟩
  rintro ⟨z,l,b,d⟩
  exact ⟨z,l,follows (lawn_track p) b,follows (lawn_track r) d⟩

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

def LawnRepeat (k x : ℕ) :=
  ∃ i j : ℕ, i < j ∧ j ≤ k ∧ collatzStep^[i] x = collatzStep^[j] x

lemma lawn_loop (h : Bounded x) : ∃ k, LawnRepeat k x := by
  obtain ⟨B,h⟩ := h
  have b : (range (B+1)).card < (range (B+2)).card := by simp
  obtain ⟨i,a,j,d,u,f⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => collatzStep^[i] x) b (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (h i)))
  rcases u.lt_or_gt with t|t
  · exact ⟨j,i,j,t,le_rfl,f⟩
  exact ⟨i,j,i,t,le_rfl,f.symm⟩

lemma lawn_repeat (x : ℕ) : ∀ᶠ k : ℕ in atTop, LawnRepeat k x ↔ Bounded x := by
  by_cases a : Bounded x
  · obtain ⟨k,i,j,u,h,e⟩ := lawn_loop a
    filter_upwards [eventually_ge_atTop j] with t b
    exact iff_of_true ⟨i,j,u,b,e⟩ a
  filter_upwards with k
  refine ⟨?_,fun h => (a h).elim⟩
  rintro ⟨i,j,u,_,e⟩
  exact orbit_bounded_of_repeat (f:=collatzStep) (i:=i) (j:=j) (a:=x) u e

lemma lawn_door (u : ¬Cyclic x) (h : Bounded x) :
    ∃ a, reachesTarget a x ∧ Door a := by
  obtain ⟨_,i,j,g,_,v⟩ := lawn_loop h
  have w : ∃ t, Cyclic (collatzStep^[t] x) :=
    ⟨i,j-i,by omega,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel g.le,v]⟩
  have p := Nat.find_spec w
  have q : 0 < Nat.find w :=
    Nat.pos_of_ne_zero fun f => u (by rwa [f,Function.iterate_zero_apply] at p)
  refine ⟨_,⟨Nat.find w-1,rfl⟩,Nat.find_min w (by omega),?_⟩
  rwa [← Function.iterate_succ_apply' collatzStep,show (Nat.find w-1).succ=Nat.find w by omega]

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

lemma lawn_same (p : DenimJoint x y) : Same x y := by
  obtain ⟨z,_,u,v⟩ := p
  exact common_nonempty.mp ⟨z,u,v⟩

lemma lawn_bound (p : DenimJoint x y) : Bounded x ↔ Bounded y := by
  obtain ⟨z,_,u,v⟩ := p
  exact (ancestor_bounded u).trans (ancestor_bounded v).symm

lemma lawn_infinite :
    (Common x y).Infinite ↔ DenimJoint x y ∧ ¬ Bounded x := by
  refine ⟨fun h => ?_,fun h => common_infinite.mpr ⟨lawn_same h.1,h.2⟩⟩
  obtain ⟨z,u,v⟩ := h.nonempty
  have b := (common_infinite.mp h).2
  exact ⟨⟨z,fun c => b ((ancestor_bounded u).mpr c.bounded),u,v⟩,b⟩

lemma lawn_fork :
    OtherFork (Common x y) ↔ DenimJoint x y ∧ Other x := by
  constructor
  · intro p
    obtain ⟨a,w,d,_⟩ := other_door.mp p
    exact ⟨⟨a,d.1,w.1,w.2⟩,canvas_door p⟩
  rintro ⟨⟨z,n,u,v⟩,b,l⟩
  obtain ⟨a,w,d⟩ := lawn_door n ((ancestor_bounded u).mp b)
  refine other_door.mpr ⟨a,⟨follows u w,follows v w⟩,d,?_⟩
  rintro rfl
  exact l (follows (follows u w) (show reachesTarget 1 8 from ⟨3,by decide⟩))

noncomputable def lawnValue (s : Set ℕ) := flag s.Infinite + 2*flag (OtherFork s)

theorem lawn_shift (p : PiqueTrue t x u) (r : PiqueTrue s y v) :
    lawnValue (Common x y) = lawnValue (Common u v) := by
  simp only [lawnValue,lawn_infinite,lawn_fork,lawn_restart p r,ancestor_bounded (lawn_track p),
    denim_stable other_stable (lawn_track p)]

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

def LawnHit (k x : ℕ) := ∃ i ≤ k, collatzStep^[i] x = 1

def LawnJoint (k x y : ℕ) :=
  ∃ i ≤ k, ∃ j ≤ k, collatzStep^[i] x = collatzStep^[j] y ∧
    PiqueShort k (collatzStep^[i] x)

lemma lawn_hit (x : ℕ) : ∀ᶠ k : ℕ in atTop, LawnHit k x ↔ One x := by
  by_cases a : One x
  · obtain ⟨i,e⟩ := a
    filter_upwards [eventually_ge_atTop i] with k b
    exact iff_of_true ⟨i,b,e⟩ ⟨i,e⟩
  filter_upwards with k
  exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun h => (a h).elim⟩

lemma lawn_joint (x y : ℕ) :
    ∀ᶠ k : ℕ in atTop, LawnJoint k x y ↔ DenimJoint x y := by
  by_cases a : DenimJoint x y
  · obtain ⟨z,l,⟨i,u⟩,j,v⟩ := a
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with k b c
    exact iff_of_true ⟨i,b,j,c,u.trans v.symm,
      by rw [u]; exact pique_allowed (pique_screen k).1 z l⟩ ⟨z,l,⟨i,u⟩,j,v⟩
  filter_upwards [pique_orbit x] with k b
  refine ⟨?_,fun h => (a h).elim⟩
  rintro ⟨i,_,j,_,e,l⟩
  exact ⟨_,(b (pique_screen k) ⟨i,rfl⟩).mp l,⟨i,rfl⟩,⟨j,e.symm⟩⟩

noncomputable def lawnTest (k x y : ℕ) : ℝ :=
  if LawnJoint k x y ∧ ¬ LawnHit k x ∧ ¬ LawnHit k y then
    if LawnRepeat k x ∧ LawnRepeat k y then 2 else 1
  else 0

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

theorem lawn_fixed (x y : ℕ) :
    ∀ᶠ k : ℕ in atTop, lawnTest k x y = lawnValue (Common x y) := by
  filter_upwards [lawn_joint x y,lawn_hit x,lawn_hit y,lawn_repeat x,lawn_repeat y]
    with k a b c d e
  simp only [lawnTest,lawnValue,a,b,c,d,e,lawn_infinite,lawn_fork,Other]
  by_cases v : DenimJoint x y
  · have u := same_one (lawn_same v)
    have w := lawn_bound v
    by_cases h : One x
    · simp [v,← u,h,canvas_bounded h,flag]
    by_cases g : Bounded x
    · norm_num [v,← u,← w,h,g,flag]
    norm_num [v,← u,← w,h,g,flag]
  simp [v,flag]

lemma lawn_range (k x y : ℕ) : 0 ≤ lawnTest k x y ∧ lawnTest k x y ≤ 2 := by
  unfold lawnTest
  split_ifs <;> norm_num

lemma lawn_bound_value (x y : ℕ) :
    0 ≤ lawnValue (Common x y) ∧ lawnValue (Common x y) ≤ 2 := by
  obtain ⟨k,w⟩ := (lawn_fixed x y).exists
  rw [← w]
  exact lawn_range ..

/-- All input intervals, three independently chosen precisions,
including choices depending on the pair of inputs. -/
theorem lawn_uniform (e : 0 < ε) :
    ∃ E : ℕ → Prop, (∀ N : ℕ, ((population E N).card:ℝ) ≤ ε*N) ∧
    ∃ K : ℕ, ∀ {k m n x y t s u v}, K ≤ k → K ≤ m → K ≤ n → ¬ E x → ¬ E y → 0 < x → 0 < y →
      PiqueFinite k t x u → PiqueFinite m s y v →
      lawnTest n u v = lawnValue (Common x y) := by
  obtain ⟨E,H,w,a⟩ := pique_finite_rule e
  have b := (eventually_all_finset (range H)).mpr (fun u _ =>
    (eventually_all_finset (range H)).mpr (fun v _ => lawn_fixed u v))
  obtain ⟨K,d⟩ := eventually_atTop.1 (a.and b)
  refine ⟨E,w,K,?_⟩
  intro k m n x y t s u v k₀ m₀ n₀ f g l h i j
  obtain ⟨p,m₁,_⟩ := (d k k₀).1 f l i
  obtain ⟨q,n₁,_⟩ := (d m m₀).1 g h j
  rw [lawn_shift p q]
  exact (d n n₀).2 _ (mem_range.mpr m₁) _ (mem_range.mpr n₁)

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

/-- The selected site is uniquely determined by the finite test when
k >= 10000. Smaller precisions default to the input itself. -/
noncomputable def lawnSite (k x : ℕ) :=
  if h : 10000 ≤ k then (pique_computable h x).choose_spec.choose else x

lemma lawn_site (h : 10000 ≤ k) (x : ℕ) : ∃ t, PiqueFinite k t x (lawnSite k x) := by
  rw [lawnSite,dite_eq_left h]
  exact ⟨_,(pique_computable h x).choose_spec.choose_spec⟩

noncomputable def lawnScore (k x y : ℕ) :=
  lawnTest k (lawnSite k x) (lawnSite k y)

lemma lawn_error (e : 0 < ε) :
    ∃ (E : ℕ → Prop) (K : ℕ), (∀ N : ℕ, ((population E N).card:ℝ) ≤ ε*N) ∧
    ∀ k ≥ K, ∀ {x y}, 0 < x → 0 < y →
      |lawnScore k x y - lawnValue (Common x y)| ≤ 2*flag (E x) + 2*flag (E y) := by
  obtain ⟨E,w,K,a⟩ := lawn_uniform e
  refine ⟨E,max 10000 K,w,?_⟩
  intro k d x y h l
  obtain ⟨m,n⟩ := max_le_iff.mp d
  have b := lawn_bound_value x y
  have v : 0 ≤ lawnScore k x y ∧ lawnScore k x y ≤ 2 := lawn_range ..
  by_cases u : E x
  · rw [flag_yes u,abs_le]
    constructor <;> linarith only [v.1,v.2,b.1,b.2,(flag_bounds (E y)).1]
  by_cases r : E y
  · rw [flag_yes r,abs_le]
    constructor <;> linarith only [v.1,v.2,b.1,b.2,(flag_bounds (E x)).1]
  obtain ⟨_,p⟩ := lawn_site m x
  obtain ⟨_,q⟩ := lawn_site m y
  rw [lawnScore,a n n n u r h l p q,flag_no u,flag_no r]
  norm_num

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

noncomputable def lawnMean (N M : ℕ) (g : ℕ → ℕ → ℝ) :=
  (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, g x y)/((N:ℝ)*M)

lemma lawn_price (P : ℕ → Prop) (N M : ℕ) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, (2*flag (P x)+2*flag (P y))) =
      2*M*((population P N).card:ℝ)+2*N*((population P M).card:ℝ) := by
  simp only [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum,
    flag,sum_boole,population]
  ring

theorem lawn_rectangle (e : 0 < ε) :
    ∃ K : ℕ, ∀ N M : ℕ, ∀ g : ℕ → ℕ → ℕ, (∀ x y, K ≤ g x y) →
    |lawnMean N M (fun x y => lawnScore (g x y) x y) -
      lawnMean N M (fun x y => lawnValue (Common x y))| ≤ ε := by
  obtain ⟨E,K,w,a⟩ := lawn_error (show 0 < ε/4 by positivity)
  refine ⟨K,?_⟩
  intro N M g h
  rcases N.eq_zero_or_pos with rfl|u
  · simpa [lawnMean] using e.le
  rcases M.eq_zero_or_pos with rfl|v
  · simpa [lawnMean] using e.le
  rw [lawnMean,lawnMean,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)*M),
    div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b:=∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 M, (2*flag (E x)+2*flag (E y))) ?_ ?_
  · refine sum_le_sum fun x d => ?_
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y p => ?_)
    exact a _ (h x y) (mem_Icc.mp d).1 (mem_Icc.mp p).1
  rw [lawn_price]
  refine (add_le_add (mul_le_mul_of_nonneg_left (w N) (by positivity : 0 ≤ 2*(M:ℝ)))
    (mul_le_mul_of_nonneg_left (w M) (by positivity : 0 ≤ 2*(N:ℝ)))).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.UniformPairApproximation

namespace CollatzConjecture.Ceiling.UniformPairApproximation
open Finset Filter Topology InvariantDensity TaoDensity Fork FirstExitPredecessors Frontier CommonOrbitPower InwardBalance InverseSquareAgreement LocalBalanceSupport ComponentContrast RetainedRecordBounds UniformRecordApproximation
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

lemma lawn_reference (h : CommonLaw μ) :
    Tendsto (fun N => lawnMean N N (fun x y => lawnValue (Common x y))) atTop
      (𝓝 (obstruction μ)) := by
  refine ((event_limit h Set.Infinite).add ((event_limit h OtherFork).const_mul 2)).congr ?_
  intro N
  rw [← mean_scale,← mean_add,mean,square,sum_product,lawnMean,sq]
  rfl

/-- Finite scores recover the entire obstruction along any uniformly
diverging precision schedule. The precision may depend on the pair. -/
theorem lawn_limit (h : CommonLaw μ) (g : ℕ → ℕ → ℕ → ℕ)
    (u : ∀ K, ∀ᶠ N in atTop, ∀ x y, K ≤ g N x y) :
    Tendsto (fun N => lawnMean N N (fun x y => lawnScore (g N x y) x y)) atTop
      (𝓝 (obstruction μ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  obtain ⟨K,w⟩ := lawn_rectangle (show 0 < ε/2 by positivity)
  have a := (Metric.tendsto_nhds.mp (lawn_reference h)) (ε/2) (half_pos e)
  filter_upwards [u K,a] with N p d
  rw [Real.dist_eq] at d ⊢
  have v := w N N (g N) p
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add_of_le_of_lt v d).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.UniformPairApproximation
