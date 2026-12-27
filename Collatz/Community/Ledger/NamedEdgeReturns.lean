
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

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
# Integral routing in the comparison graph

Use natural numbers to name vertices and edges. Parallel edges
are allowed. A path keeps its set of edge names, with an inductive
witness for the ordering and for distinct visited vertices.

* redwood_exact. For distinct s,t there is a packing of edge-disjoint
  paths from s to t and a cut of the same size. This is the maximum
  packing and minimum cut by redwood_limit.
* redwood_shorten. Keeping only paths of length <= L loses at most
  |E|/(L+1). Deleting edges costs at most their number by redwood_delete.
* sequoia_deficit. For any graph, remove loops and split 1 into
  source and sink. The deficit in routing the edges leaving 1 back
  to 1 is at most the absolute imbalance of ONE cut in the original
  graph. There is no factor for the number of labels.

* mesquite_discard. If all but a set R of edges have their target
  in a fixed list U, discarding paths of length above |U|+D costs
  at most |R|/D for D>0. Distinct targets on each path are crucial.

The motivating graph has an edge for each distinct original input x,
joining the labels of x and 3*x+2. Its cycles are comparison cycles.
The results here do not assume any particular dynamics.
-/

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


/-- The edges are named by natural numbers. Vertex names need not be
distinct from edge names. Every step appends a previously unseen vertex. -/
inductive RedwoodPath (a b : ℕ → ℕ) (s : ℕ) : ℕ → Finset ℕ → Prop
  | start : RedwoodPath a b s s ∅
  | step {i : ℕ} {T : Finset ℕ} (h : RedwoodPath a b s (a i) T)
      (x : b i ≠ s) (y : ∀ j ∈ T, b j ≠ b i) :
      RedwoodPath a b s (b i) (insert i T)

def RedwoodReach (a b : ℕ → ℕ) (s : ℕ) (E : Finset ℕ) (t : ℕ) :=
  ∃ T ⊆ E, RedwoodPath a b s t T

lemma redwood_start (a b : ℕ → ℕ) (s : ℕ) (E : Finset ℕ) :
    RedwoodReach a b s E s :=
  ⟨∅,empty_subset _,.start⟩

lemma redwood_prefix (v : RedwoodPath a b s t T) (u : T ⊆ E)
    (e : i ∈ T) : RedwoodReach a b s E (b i) := by
  induction v with
  | start => simp at e
  | @step j T h x y ih =>
    rcases mem_insert.mp e with d|d
    · subst i
      exact ⟨_,u,.step h x y⟩
    exact ih ((subset_insert j T).trans u) d

lemma redwood_follow (e : i ∈ E) (w : RedwoodReach a b s E (a i)) :
    RedwoodReach a b s E (b i) := by
  obtain ⟨T,u,h⟩ := w
  by_cases z : b i = s
  · rw [z]
    exact redwood_start .. 
  by_cases f : ∀ j ∈ T, b j ≠ b i
  · exact ⟨insert i T,insert_subset e u,.step h z f⟩
  push Not at f
  obtain ⟨j,d,q⟩ := f
  rw [← q]
  exact redwood_prefix h u d

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


noncomputable def redwoodFlux (a b : ℕ → ℕ) (T : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ T, (f (a i)-f (b i))

def RedwoodFlow (a b : ℕ → ℕ) (s t : ℕ) (T : Finset ℕ) (X : ℝ) :=
  ∀ f : ℕ → ℝ, redwoodFlux a b T f = X*(f s-f t)

lemma redwood_unit (v : RedwoodPath a b s t T) (f : ℕ → ℝ) :
    redwoodFlux a b T f = f s-f t := by
  induction v with
  | start => simp [redwoodFlux]
  | @step i T h x y ih =>
    have u : i ∉ T := fun e => y _ e rfl
    unfold redwoodFlux at *
    rw [sum_insert u,ih]
    ring

lemma redwood_empty (a b : ℕ → ℕ) (s t : ℕ) :
    RedwoodFlow a b s t ∅ 0 :=
  fun _ => by simp [redwoodFlux]

lemma redwood_remove (v : RedwoodFlow a b s t E X)
    (w : RedwoodPath a b s t T) (u : T ⊆ E) :
    RedwoodFlow a b s t (E \ T) (X-1) := by
  intro f
  have g : redwoodFlux a b (E \ T) f + redwoodFlux a b T f =
      redwoodFlux a b E f := sum_sdiff u
  rw [redwood_unit w,v f] at g
  linarith

noncomputable def redwoodBit (P : ℕ → Prop) (j : ℕ) : ℝ := if P j then 1 else 0

noncomputable def redwoodCut (a b : ℕ → ℕ) (E : Finset ℕ) (P : ℕ → Prop) :=
  E.filter fun i => P (a i) ∧ ¬P (b i)

lemma redwood_cut (a b : ℕ → ℕ) (E : Finset ℕ) (P : ℕ → Prop) :
    redwoodFlux a b E (redwoodBit P) =
      ((redwoodCut a b E P).card:ℝ) - (redwoodCut b a E P).card := by
  simp only [redwoodFlux,redwoodBit,redwoodCut,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases u : P (a i) <;> by_cases v : P (b i) <;> simp [u,v]

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


def redwoodEnd (a b : ℕ → ℕ) (R : Finset ℕ) (i : ℕ) := if i ∈ R then b i else a i

def redwoodFlip (R T : Finset ℕ) := (R \ T) ∪ (T \ R)

lemma redwood_sub (v : R ⊆ E) (w : T ⊆ E) : redwoodFlip R T ⊆ E :=
  union_subset (sdiff_subset.trans v) (sdiff_subset.trans w)

lemma redwood_on (u : R ⊆ E) (a b : ℕ → ℕ) (f : ℕ → ℝ) :
    redwoodFlux a b R f = ∑ i ∈ E, if i ∈ R then f (a i)-f (b i) else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr u]
  rfl

lemma redwood_flip (v : R ⊆ E) (w : T ⊆ E) (a b : ℕ → ℕ) (f : ℕ → ℝ) :
    redwoodFlux a b (redwoodFlip R T) f = redwoodFlux a b R f +
      redwoodFlux (redwoodEnd a b R) (redwoodEnd b a R) T f := by
  rw [redwood_on (redwood_sub v w),redwood_on v,redwood_on w,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases p : i ∈ R <;> by_cases q : i ∈ T <;>
    simp [redwoodEnd,redwoodFlip,p,q]

lemma redwood_augment (v : R ⊆ E) (w : RedwoodFlow a b s t R X)
    (u : RedwoodReach (redwoodEnd a b R) (redwoodEnd b a R) s E t) :
    ∃ U ⊆ E, RedwoodFlow a b s t U (X+1) := by
  obtain ⟨T,l,h⟩ := u
  refine ⟨redwoodFlip R T,redwood_sub v l,fun f => ?_⟩
  rw [redwood_flip v l,w f,redwood_unit h]
  ring

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_residual (v : R ⊆ E) (a b : ℕ → ℕ) (s : ℕ) :
    let P := RedwoodReach (redwoodEnd a b R) (redwoodEnd b a R) s E
    redwoodFlux a b R (redwoodBit P) = (redwoodCut a b E P).card := by
  intro P
  have t {i : ℕ} (e : i ∈ E) : P (redwoodEnd a b R i) → P (redwoodEnd b a R i) :=
    redwood_follow e
  have u : redwoodCut b a R P = ∅ := by
    refine filter_eq_empty_iff.mpr fun i h w => w.2 ?_
    have f := t (v h)
    simp only [redwoodEnd,ite_eq_left h] at f
    exact f w.1
  have l : redwoodCut a b R P = redwoodCut a b E P := by
    refine Subset.antisymm (filter_subset_filter _ v) ?_
    intro i h
    obtain ⟨e,x,y⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨?_,x,y⟩
    by_contra z
    have f := t e
    simp only [redwoodEnd,ite_eq_right z] at f
    exact y (f x)
  rw [redwood_cut,u,l,card_empty,Nat.cast_zero,sub_zero]

lemma redwood_min (r : RedwoodFlow a b s t R X) (v : R ⊆ E) (p : P s) (q : ¬P t) :
    X ≤ ((redwoodCut a b E P).card:ℝ) := by
  have l := r (redwoodBit P)
  rw [redwood_cut] at l
  simp only [redwoodBit,p,q,ite_true,ite_false,sub_zero,mul_one] at l
  rw [← l]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ v)))

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_value (w : RedwoodFlow a b s t R X) (p : P s) (q : ¬P t) :
    redwoodFlux a b R (redwoodBit P) = X := by
  rw [w (redwoodBit P)]
  simp [redwoodBit,p,q]

/-- Integral max flow on a finite set of named directed edges. There is
a cut and a subset carrying exactly its capacity, with unit edge costs. -/
theorem redwood_max (a b : ℕ → ℕ) (E : Finset ℕ) (h : s ≠ t) :
    ∃ (R : Finset ℕ) (P : ℕ → Prop), R ⊆ E ∧ P s ∧ ¬P t ∧
      RedwoodFlow a b s t R ((redwoodCut a b E P).card:ℝ) := by
  let V := E.powerset.filter fun R => ∃ X : ℝ, RedwoodFlow a b s t R X
  have n : V.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),0,redwood_empty a b s t⟩⟩
  let p := fun i : ℕ => i = s
  have d : ¬ p t := Ne.symm h
  obtain ⟨R,e,l⟩ := V.exists_max_image (fun R => redwoodFlux a b R (redwoodBit p)) n
  obtain ⟨w,X,v⟩ := mem_filter.mp e
  have u := mem_powerset.mp w
  let P := RedwoodReach (redwoodEnd a b R) (redwoodEnd b a R) s E
  have z : P s := redwood_start ..
  have q : ¬P t := by
    intro m
    obtain ⟨U,c,g⟩ := redwood_augment u v m
    have r := l U (mem_filter.mpr ⟨mem_powerset.mpr c,X+1,g⟩)
    rw [redwood_value g (show p s from rfl) d,redwood_value v (show p s from rfl) d] at r
    linarith
  refine ⟨R,P,u,z,q,?_⟩
  have i : X = ((redwoodCut a b E P).card:ℝ) :=
    (redwood_value v z q).symm.trans (redwood_residual u a b s)
  rwa [← i]

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_positive (w : RedwoodFlow a b s t E X) (p : 0 < X) :
    RedwoodReach a b s E t := by
  by_contra v
  have t₀ : redwoodCut a b E (RedwoodReach a b s E) = ∅ :=
    filter_eq_empty_iff.mpr fun _ e q => q.2 (redwood_follow e q.1)
  have f := redwood_min w (Subset.refl _) (redwood_start ..) v
  rw [t₀,card_empty,Nat.cast_zero] at f
  exact p.not_ge f

def RedwoodPack (a b : ℕ → ℕ) (s t : ℕ) (E : Finset ℕ) (A : Finset (Finset ℕ)) :=
  (∀ T ∈ A, T ⊆ E ∧ RedwoodPath a b s t T) ∧
  ∀ T ∈ A, ∀ U ∈ A, T ≠ U → Disjoint T U

lemma redwood_used (h : s ≠ t) (v : RedwoodPath a b s t T) : T.Nonempty := by
  cases v with
  | start => exact False.elim (h rfl)
  | step => exact insert_nonempty ..

lemma redwood_add {A : Finset (Finset ℕ)} (h : s ≠ t)
    (u : T ⊆ E) (p : RedwoodPath a b s t T) (v : RedwoodPack a b s t (E \ T) A) :
    T ∉ A ∧ RedwoodPack a b s t E (insert T A) := by
  have z {U : Finset ℕ} (e : U ∈ A) : Disjoint T U := by
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp ((v.1 U e).1 y)).2 x
  have q : T ∉ A := by
    obtain ⟨i,f⟩ := redwood_used h p
    exact fun e => disjoint_left.mp (z e) f f
  refine ⟨q,?_,?_⟩
  · intro U e
    rcases mem_insert.mp e with d|d
    · exact d.symm ▸ (show T ⊆ E ∧ RedwoodPath a b s t T from ⟨u,p⟩)
    exact ⟨(v.1 _ d).1.trans sdiff_subset,(v.1 _ d).2⟩
  intro U e V j d
  rcases mem_insert.mp e with f|e₀ <;> rcases mem_insert.mp j with l|j₀
  · exact False.elim (d (f.trans l.symm))
  · rw [f];exact z j₀
  · rw [l];exact (z e₀).symm
  exact v.2 _ e₀ _ j₀ d

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_paths (h : s ≠ t) (v : RedwoodFlow a b s t E (n:ℝ)) :
    ∃ A : Finset (Finset ℕ), RedwoodPack a b s t E A ∧ A.card = n := by
  induction n generalizing E with
  | zero => exact ⟨∅,by simp [RedwoodPack]⟩
  | succ n ih =>
    obtain ⟨T,u,p⟩ := redwood_positive v (by positivity)
    have w := redwood_remove v p u
    rw [Nat.cast_succ,add_sub_cancel_right] at w
    obtain ⟨A,r,l⟩ := ih w
    obtain ⟨q,b⟩ := redwood_add h u p r
    exact ⟨insert T A,b,by rw [card_insert_of_notMem q,l]⟩

theorem redwood_packing (a b : ℕ → ℕ) (E : Finset ℕ) (h : s ≠ t) :
    ∃ (A : Finset (Finset ℕ)) (P : ℕ → Prop),
      RedwoodPack a b s t E A ∧ P s ∧ ¬P t ∧
        A.card = (redwoodCut a b E P).card := by
  obtain ⟨R,P,u,p,q,w⟩ := redwood_max a b E h
  obtain ⟨A,v,l⟩ := redwood_paths h w
  exact ⟨A,P,⟨fun T e => ⟨(v.1 T e).1.trans u,(v.1 T e).2⟩,v.2⟩,p,q,l⟩

lemma redwood_size {A : Finset (Finset ℕ)} (v : RedwoodPack a b s t E A) :
    ∑ T ∈ A, T.card ≤ E.card := by
  have p : (A : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun T e U f d => v.2 T e U f d
  change ∑ T ∈ A, (id T).card ≤ E.card
  rw [← card_biUnion p]
  exact card_le_card (biUnion_subset.mpr fun T e => (v.1 T e).1)

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_limit {A : Finset (Finset ℕ)} (v : RedwoodPack a b s t E A)
    (p : P s) (q : ¬P t) : A.card ≤ (redwoodCut a b E P).card := by
  let c (T : Finset ℕ) := redwoodCut a b T P
  have sub (T : Finset ℕ) : c T ⊆ T := filter_subset ..
  have r : (A : Set (Finset ℕ)).PairwiseDisjoint c :=
    fun T e U f d => Disjoint.mono (sub T) (sub U) (v.2 T e U f d)
  have l (T : Finset ℕ) (e : T ∈ A) : 1 ≤ (c T).card := by
    have y : RedwoodFlow a b s t T 1 := fun f => by rw [redwood_unit (v.1 T e).2,one_mul]
    exact_mod_cast redwood_min y (Subset.refl T) p q
  calc A.card
    _ = ∑ _T ∈ A, (1:ℕ) := by simp
    _ ≤ ∑ T ∈ A, (c T).card := sum_le_sum l
    _ = (A.biUnion c).card := (card_biUnion r).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun T e =>
      filter_subset_filter _ (v.1 T e).1)

/-- The capacity counts paths, not distinct endpoint pairs.
Parallel edges can be used as long as their names differ. -/
noncomputable def redwoodCapacity (a b : ℕ → ℕ) (s t : ℕ) (E : Finset ℕ) :=
  sSup {n : ℕ | ∃ A : Finset (Finset ℕ), RedwoodPack a b s t E A ∧ A.card = n}

theorem redwood_exact (a b : ℕ → ℕ) (E : Finset ℕ) (h : s ≠ t) :
    ∃ (A : Finset (Finset ℕ)) (P : ℕ → Prop),
      RedwoodPack a b s t E A ∧ P s ∧ ¬P t ∧
        A.card = redwoodCapacity a b s t E ∧
        redwoodCapacity a b s t E = (redwoodCut a b E P).card := by
  obtain ⟨A,P,v,p,q,w⟩ := redwood_packing a b E h
  have g : redwoodCapacity a b s t E = A.card := by
    refine IsGreatest.csSup_eq ⟨⟨A,v,rfl⟩,?_⟩
    rintro n ⟨U,r,rfl⟩
    exact (redwood_limit r p q).trans w.ge
  exact ⟨A,P,v,p,q,g.symm,g.trans w⟩

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma redwood_shorten {A : Finset (Finset ℕ)} (v : RedwoodPack a b s t E A)
    (L : ℕ) :
    ∃ B : Finset (Finset ℕ), RedwoodPack a b s t E B ∧
      (∀ T ∈ B, T.card ≤ L) ∧ (L+1)*A.card ≤ (L+1)*B.card+E.card := by
  let B := A.filter fun T => T.card ≤ L
  have u : B ⊆ A := filter_subset ..
  refine ⟨B,⟨fun T e => v.1 T (u e),fun T e U f => v.2 T (u e) U (u f)⟩,
    fun T e => (mem_filter.mp e).2,?_⟩
  have z : (L+1)*(A \ B).card ≤ E.card := by
    calc (L+1)*(A \ B).card
      _ = ∑ _T ∈ A \ B, (L+1) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ T ∈ A \ B, T.card := by
        refine sum_le_sum fun T e => ?_
        obtain ⟨h,n⟩ := mem_sdiff.mp e
        exact lt_of_not_ge fun p => n (mem_filter.mpr ⟨h,p⟩)
      _ ≤ ∑ T ∈ A, T.card := sum_le_sum_of_subset sdiff_subset
      _ ≤ E.card := redwood_size v
  have d := card_sdiff_add_card_eq_card u
  rw [← d,mul_add,add_comm]
  exact Nat.add_le_add_left z _

lemma redwood_monotone (h : s ≠ t) (u : E ⊆ R) (a b : ℕ → ℕ) :
    redwoodCapacity a b s t E ≤ redwoodCapacity a b s t R := by
  obtain ⟨A,_,v,_,_,l,_⟩ := redwood_exact a b E h
  obtain ⟨_,P,_,p,q,_,w⟩ := redwood_exact a b R h
  rw [← l,w]
  exact redwood_limit (E:=R) ⟨fun T e => ⟨(v.1 T e).1.trans u,(v.1 T e).2⟩,v.2⟩ p q

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


/-- Loss is charged by the number of omitted edges. The sets need
not be nested and parallel edges keep their distinct names. -/
lemma redwood_delete (h : s ≠ t) (u : E ⊆ R ∪ T) (a b : ℕ → ℕ) :
    redwoodCapacity a b s t E ≤ redwoodCapacity a b s t R + T.card := by
  obtain ⟨A,_,v,_,_,l,_⟩ := redwood_exact a b E h
  obtain ⟨_,P,_,p,q,_,w⟩ := redwood_exact a b R h
  rw [← l,w]
  have z : redwoodCut a b E P ⊆ redwoodCut a b R P ∪ T := by
    intro i e
    obtain ⟨d,f⟩ := mem_filter.mp e
    rcases mem_union.mp (u d) with r|r
    · exact mem_union_left _ (mem_filter.mpr ⟨r,f⟩)
    exact mem_union_right _ r
  exact (redwood_limit v p q).trans ((card_le_card z).trans (card_union_le ..))

lemma redwood_bound (h : s ≠ t) (E : Finset ℕ) (a b : ℕ → ℕ) :
    redwoodCapacity a b s t E ≤ E.card := by
  obtain ⟨_,P,_,_,_,_,w⟩ := redwood_exact a b E h
  rw [w]
  exact card_filter_le ..

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


/-- Split label 1 into source 1 and sink 0. All other labels, including
a possible original 0, are renamed by adding two. -/
def sequoiaSource (a : ℕ → ℕ) (i : ℕ) := if a i = 1 then 1 else a i + 2
def sequoiaSink (b : ℕ → ℕ) (i : ℕ) := if b i = 1 then 0 else b i + 2

def sequoiaEdges (a b : ℕ → ℕ) (E : Finset ℕ) := E.filter fun i => a i ≠ b i

def sequoiaOut (a b : ℕ → ℕ) (E : Finset ℕ) :=
  E.filter fun i => a i = 1 ∧ b i ≠ 1

noncomputable def sequoiaReturns (a b : ℕ → ℕ) (E : Finset ℕ) :=
  redwoodCapacity (sequoiaSource a) (sequoiaSink b) 1 0 (sequoiaEdges a b E)

lemma sequoia_member (a b : ℕ → ℕ) (E : Finset ℕ) (P : ℕ → Prop) (i : ℕ) :
    i ∈ redwoodCut (sequoiaSource a) (sequoiaSink b) (sequoiaEdges a b E) P ↔
      i ∈ E ∧ a i ≠ b i ∧ P (sequoiaSource a i) ∧ ¬P (sequoiaSink b i) := by
  simp only [redwoodCut,sequoiaEdges,mem_filter,and_assoc]

lemma sequoia_leave (a b : ℕ → ℕ) (E : Finset ℕ) :
    redwoodCut (sequoiaSource a) (sequoiaSink b) (sequoiaEdges a b E)
      (fun z => z = 1) = sequoiaOut a b E := by
  ext i
  rw [sequoia_member,sequoiaOut,mem_filter]
  unfold sequoiaSource sequoiaSink
  grind

theorem sequoia_upper (a b : ℕ → ℕ) (E : Finset ℕ) :
    sequoiaReturns a b E ≤ (sequoiaOut a b E).card := by
  obtain ⟨A,_,v,_,_,l,_⟩ := redwood_exact (sequoiaSource a) (sequoiaSink b)
    (sequoiaEdges a b E) (show 1 ≠ (0:ℕ) by decide)
  rw [sequoiaReturns,← l,← sequoia_leave]
  exact redwood_limit v (show (1:ℕ) = 1 from rfl) (by decide)

def SequoiaHigh (P : ℕ → Prop) (z : ℕ) := z ≠ 1 ∧ P (z+2)

lemma sequoia_one (u : P 1) (v : ¬P 0) (a b : ℕ → ℕ) (i : ℕ) :
    (if a i = 1 ∧ b i ≠ 1 then (1:ℝ) else 0) +
      (redwoodBit (SequoiaHigh P) (a i) - redwoodBit (SequoiaHigh P) (b i)) ≤
    if a i ≠ b i ∧ P (sequoiaSource a i) ∧ ¬P (sequoiaSink b i) then (1:ℝ) else 0 := by
  by_cases z : a i = b i
  · simp [z]
  unfold redwoodBit SequoiaHigh sequoiaSource sequoiaSink
  grind

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma sequoia_lift (a b : ℕ → ℕ) (E : Finset ℕ) (u : P 1) (v : ¬P 0) :
    ((sequoiaOut a b E).card:ℝ) + redwoodFlux a b E (redwoodBit (SequoiaHigh P)) ≤
      (redwoodCut (sequoiaSource a) (sequoiaSink b) (sequoiaEdges a b E) P).card := by
  have t := sum_le_sum (s:=E) (fun i _ => sequoia_one u v a b i)
  have f : redwoodCut (sequoiaSource a) (sequoiaSink b) (sequoiaEdges a b E) P =
      E.filter (fun i => a i ≠ b i ∧ P (sequoiaSource a i) ∧ ¬P (sequoiaSink b i)) := by
    ext i
    rw [sequoia_member,mem_filter]
  rw [f]
  rw [sum_add_distrib,sum_boole,sum_boole] at t
  exact t

/-- Some cut among the other labels witnesses the entire unmatched
outflow. No sum over their number occurs. -/
theorem sequoia_deficit (a b : ℕ → ℕ) (E : Finset ℕ) :
    ∃ Q : ℕ → Prop, ¬Q 1 ∧
      ((sequoiaOut a b E).card:ℝ) - sequoiaReturns a b E ≤
        |redwoodFlux a b E (redwoodBit Q)| := by
  obtain ⟨_,P,_,p,q,_,w⟩ := redwood_exact (sequoiaSource a) (sequoiaSink b)
    (sequoiaEdges a b E) (show 1 ≠ (0:ℕ) by decide)
  refine ⟨SequoiaHigh P,fun e => e.1 rfl,?_⟩
  rw [sequoiaReturns,w]
  exact le_trans (b:= -redwoodFlux a b E (redwoodBit (SequoiaHigh P)))
    (by linarith only [sequoia_lift a b E p q]) (neg_le_abs _)

lemma sequoia_delete (u : E ⊆ R ∪ T) (a b : ℕ → ℕ) :
    sequoiaReturns a b E ≤ sequoiaReturns a b R + T.card := by
  refine redwood_delete (by decide : (1:ℕ) ≠ 0) ?_ _ _
  intro i e
  obtain ⟨d,f⟩ := mem_filter.mp e
  rcases mem_union.mp (u d) with r|r
  · exact mem_union_left _ (mem_filter.mpr ⟨r,f⟩)
  exact mem_union_right _ r

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma mesquite_distinct (v : RedwoodPath a b s t T) :
    Set.InjOn b (T : Set ℕ) := by
  induction v with
  | start => simp
  | @step i T h x y ih =>
    intro j e k u d
    rcases mem_insert.mp e with l|l <;> rcases mem_insert.mp u with m|m
    · exact l.trans m.symm
    · subst j
      exact False.elim (y _ m d.symm)
    · subst k
      exact False.elim (y _ l d)
    exact ih l m d

/-- All but a bounded list of targets are paid from one set of expensive
edge names. A simple path can visit each of the cheap targets only once. -/
lemma mesquite_one (v : RedwoodPath a b s t T)
    (u : ∀ i ∈ T, i ∉ R → b i ∈ U) :
    T.card ≤ U.card + (T ∩ R).card := by
  have d : Set.InjOn b ((↑(T \ R)) : Set ℕ) :=
    (mesquite_distinct v).mono (by exact_mod_cast (sdiff_subset : T \ R ⊆ T))
  have z : (T \ R).image b ⊆ U := by
    intro x h
    obtain ⟨i,e,rfl⟩ := mem_image.mp h
    exact u i (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
  have l := card_le_card z
  rw [card_image_of_injOn d] at l
  exact (card_sdiff_add_card_inter T R).symm.le.trans (Nat.add_le_add_right l _)

noncomputable def mesquiteCap (a b : ℕ → ℕ) (s t : ℕ) (E : Finset ℕ) (L : ℕ) :=
  sSup {n : ℕ | ∃ A : Finset (Finset ℕ), RedwoodPack a b s t E A ∧
    (∀ T ∈ A, T.card ≤ L) ∧ A.card = n}

lemma mesquite_le {A : Finset (Finset ℕ)} (h : s ≠ t)
    (v : RedwoodPack a b s t E A) (p : ∀ T ∈ A, T.card ≤ L) :
    A.card ≤ mesquiteCap a b s t E L := by
  apply le_csSup _ (show ∃ G : Finset (Finset ℕ), RedwoodPack a b s t E G ∧
    (∀ T ∈ G, T.card ≤ L) ∧ G.card = A.card from ⟨A,v,p,rfl⟩)
  obtain ⟨_,P,_,x,y,_,_⟩ := redwood_exact a b E h
  refine ⟨(redwoodCut a b E P).card,?_⟩
  rintro n ⟨G,u,_,rfl⟩
  exact redwood_limit u x y

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


lemma mesquite_expense {A : Finset (Finset ℕ)}
    (v : RedwoodPack a b s t E A) (R : Finset ℕ) :
    ∑ T ∈ A, (T ∩ R).card ≤ R.card := by
  let f (T : Finset ℕ) := T ∩ R
  have p : (A : Set (Finset ℕ)).PairwiseDisjoint f :=
    fun T e U w d => Disjoint.mono inter_subset_left inter_subset_left (v.2 T e U w d)
  change ∑ T ∈ A, (f T).card ≤ R.card
  rw [← card_biUnion p]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

theorem mesquite_discard (h : s ≠ t)
    (u : ∀ i ∈ E, i ∉ R → b i ∈ U) (l : U.card+D ≤ L) :
    D*redwoodCapacity a b s t E ≤ D*mesquiteCap a b s t E L + R.card := by
  obtain ⟨A,_,v,_,_,w,_⟩ := redwood_exact a b E h
  let G := A.filter fun T => T.card ≤ L
  have y : G ⊆ A := filter_subset ..
  have g : RedwoodPack a b s t E G :=
    ⟨fun T e => v.1 T (y e),fun T e V j => v.2 T (y e) V (y j)⟩
  have d := mesquite_le h g (L:=L) (fun _ e => (mem_filter.mp e).2)
  have f : D*(A \ G).card ≤ R.card := by
    calc D*(A \ G).card
      _ = ∑ _T ∈ A \ G, D := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ T ∈ A \ G, (T ∩ R).card := by
        refine sum_le_sum fun T e => ?_
        obtain ⟨r,z⟩ := mem_sdiff.mp e
        have b₀ : L < T.card := lt_of_not_ge fun p => z (mem_filter.mpr ⟨r,p⟩)
        have t₀ := mesquite_one (R:=R) (U:=U) (v.1 T r).2
          (fun i j => u i ((v.1 T r).1 j))
        omega
      _ ≤ ∑ T ∈ A, (T ∩ R).card := sum_le_sum_of_subset sdiff_subset
      _ ≤ R.card := mesquite_expense v R
  rw [← w,← card_sdiff_add_card_eq_card y,mul_add,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ d) f

end CollatzConjecture.Ceiling.NamedEdgeReturns

namespace CollatzConjecture.Ceiling.NamedEdgeReturns
open Finset Filter Topology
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

variable {E R T U : Finset ℕ} {a b : ℕ → ℕ} {s t : ℕ}


theorem mesquite_attain (h : s ≠ t) (a b : ℕ → ℕ) (E : Finset ℕ) (L : ℕ) :
    ∃ A : Finset (Finset ℕ), RedwoodPack a b s t E A ∧
      (∀ T ∈ A, T.card ≤ L) ∧ A.card = mesquiteCap a b s t E L := by
  let S := {n : ℕ | ∃ A : Finset (Finset ℕ), RedwoodPack a b s t E A ∧
    (∀ T ∈ A, T.card ≤ L) ∧ A.card = n}
  have z : S.Nonempty := ⟨0,∅,by simp [RedwoodPack]⟩
  have b₀ : BddAbove S := by
    obtain ⟨_,P,_,x,y,_,_⟩ := redwood_exact a b E h
    refine ⟨(redwoodCut a b E P).card,?_⟩
    rintro n ⟨A,u,_,rfl⟩
    exact redwood_limit u x y
  exact Nat.sSup_mem z b₀

lemma mesquite_upper (h : s ≠ t) (a b : ℕ → ℕ) (E : Finset ℕ) (L : ℕ) :
    mesquiteCap a b s t E L ≤ redwoodCapacity a b s t E := by
  obtain ⟨A,v,_,l⟩ := mesquite_attain h a b E L
  obtain ⟨_,P,_,x,y,_,w⟩ := redwood_exact a b E h
  rw [← l,w]
  exact redwood_limit v x y

lemma mesquite_increase (h : s ≠ t) (a b : ℕ → ℕ) (E : Finset ℕ) (l : L ≤ M) :
    mesquiteCap a b s t E L ≤ mesquiteCap a b s t E M := by
  obtain ⟨A,v,p,w⟩ := mesquite_attain h a b E L
  rw [← w]
  exact mesquite_le h v fun T e => (p T e).trans l

end CollatzConjecture.Ceiling.NamedEdgeReturns
