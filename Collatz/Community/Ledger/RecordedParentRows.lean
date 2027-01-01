import Collatz.Community.Ledger.SharedArrowComplete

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
# Exact parent rows of a finite table of shared arrows

Count starts in [N,2*N) whose recorded walk visits z, including
the last vertex. Square this count once per vertex (wickBase).

* Omit the last off-cycle arrow into each recorded cycle from the
  parent sum. The remaining parent contributions are disjoint at
  the level of starts, so every difference is nonnegative.
* Summing these differences gives exactly the terminal and gate
  square basaltSquare plus the square of the number marked at 8.
* Restore the omitted arrows and put the missing 8 contribution at
  vertex 4. The resulting signed row uses only the original table
  and ordinary parent sets, without any cycle detection (wick_sign).

This result holds at every depth. It uses no estimate on the
size or position of the unmarked set.
-/

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- Two ordered recorded parents of one vertex force a recorded
cycle. Every step through the later parent is available. -/
lemma wick_repeat (h : i < j) (q : ∀ t ≤ j, collatzStep^[t] x ∈ S)
    (e : collatzStep (collatzStep^[i] x) = collatzStep (collatzStep^[j] x)) :
    BasaltClosed S x := by
  have e' : collatzStep^[i+1] x = collatzStep^[j+1] x := by
    simpa only [Function.iterate_succ_apply'] using e
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt t j with b|b
    · exact q _ b
    rw [← Nat.sub_add_cancel b,Function.iterate_add_apply,← e',← Function.iterate_add_apply]
    exact ih _ (by omega)

lemma wick_closed (d : u ≠ v) (a : u ∈ S) (b : v ∈ S)
    (p : RubyWalk S x u) (q : RubyWalk S x v)
    (e : collatzStep u = collatzStep v) : BasaltClosed S x := by
  obtain ⟨i,rfl,h⟩ := p
  obtain ⟨j,rfl,t⟩ := q
  rcases lt_trichotomy i j with l|l|l
  · exact wick_repeat l (fun w g => g.eq_or_lt.elim (fun f => f.symm ▸ b) (t w)) e
  · exact (d (congrArg (fun k => collatzStep^[k] x) l)).elim
  exact wick_repeat l (fun w g => g.eq_or_lt.elim (fun f => f.symm ▸ a) (h w)) e.symm

def wickEdges (S : Finset ℕ) := S \ basaltDoors S

lemma wick_only (h : 8 ∉ S) (a : u ∈ wickEdges S) (b : v ∈ wickEdges S)
    (p : RubyWalk S x u) (q : RubyWalk S x v)
    (e : collatzStep u = collatzStep v) : u = v := by
  by_contra d
  obtain ⟨i,g⟩ := mem_sdiff.mp a
  obtain ⟨j,f⟩ := mem_sdiff.mp b
  have t := wick_closed d i j p q e
  have y : Cyclic (collatzStep u) := common_fork_period (x:=x) (y:=x)
    ⟨p.reach,p.reach⟩ ⟨q.reach,q.reach⟩ d rfl e.symm
  have m : Cyclic u := by
    by_contra w
    exact g (basalt_mem (fun l => h (l ▸ i)) (basalt_forward t p.reach) ⟨w,y⟩)
  have l : Cyclic v := by
    by_contra w
    exact f (basalt_mem (fun r => h (r ▸ j)) (basalt_forward t q.reach) ⟨w,e ▸ y⟩)
  exact d (m.injective l e)

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- V_z counts each start once even if it runs around a cycle. -/
def wickVisits (N n z : ℕ) :=
  (Ico N (2*N)).filter (fun x => garnetHit (onyxSources N n) z x = z)

lemma wick_visits : x ∈ wickVisits N n z ↔ x ∈ Ico N (2*N) ∧ RubyWalk (onyxSources N n) x z := by
  rw [wickVisits,mem_filter,garnet_visit]

def wickParents (A : Finset ℕ) (z : ℕ) := A.filter (fun u => collatzStep u = z)

lemma wick_parent : u ∈ wickParents A z ↔ u ∈ A ∧ collatzStep u = z := mem_filter

lemma wick_push (p : u ∈ wickParents (wickEdges (onyxSources N n)) z) :
    wickVisits N n u ⊆ wickVisits N n z := by
  obtain ⟨i,rfl⟩ := wick_parent.mp p
  intro x r
  obtain ⟨b,h⟩ := wick_visits.mp r
  refine wick_visits.mpr ⟨b,h.follow ⟨1,rfl,?_⟩⟩
  intro j f
  rw [show j=0 by omega]
  exact (mem_sdiff.mp i).1

lemma wick_many (N n z : ℕ) :
    ∑ a ∈ wickParents (wickEdges (onyxSources N n)) z, (wickVisits N n a).card ≤
      (wickVisits N n z).card := by
  let A := wickParents (wickEdges (onyxSources N n)) z
  have v : Set.PairwiseDisjoint (↑A : Set ℕ) (wickVisits N n) := by
    intro a u b q h
    obtain ⟨i,t⟩ := wick_parent.mp u
    obtain ⟨j,l⟩ := wick_parent.mp q
    exact disjoint_left.mpr fun _ w r => h (wick_only (basalt_eight N n) i j
      (wick_visits.mp w).2 (wick_visits.mp r).2 (t.trans l.symm))
  rw [← card_biUnion v]
  exact card_le_card (biUnion_subset.mpr fun _ p => wick_push p)

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

def wickBase (N n z : ℕ) := basaltCount N n z ^ 2
def wickPush (N n : ℕ) (A : Finset ℕ) (z : ℕ) :=
  ∑ a ∈ wickParents A z, wickBase N n a

/-- Cancel the parents whose arrow continues inside a column.
Keep the last off-cycle arrow out of the parent sum. -/
def wickPlus (N n z : ℕ) :=
  wickBase N n z - wickPush N n (wickEdges (onyxSources N n)) z

/-- Restore the held-out arrows and the marked contribution at 4. -/
def wickMinus (N n z : ℕ) :=
  wickPush N n (basaltDoors (onyxSources N n)) z + if z = 4 then onyxScan N n ^ 2 else 0

lemma wick_base (N n z : ℕ) : wickBase N n z = (wickVisits N n z).card ^ 2 := rfl

lemma wick_nonneg (N n z : ℕ) :
    wickPush N n (wickEdges (onyxSources N n)) z ≤ wickBase N n z := by
  simp only [wickPush,wick_base]
  exact (sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _).trans
    (Nat.pow_le_pow_left (wick_many N n z) 2)

lemma wick_split (N n z : ℕ) :
    wickPlus N n z + wickPush N n (wickEdges (onyxSources N n)) z = wickBase N n z :=
  Nat.sub_add_cancel (wick_nonneg ..)

lemma wick_total (L A : Finset ℕ) (v : ∀ a ∈ A, collatzStep a ∈ L) (N n : ℕ) :
    ∑ z ∈ L, wickPush N n A z = ∑ a ∈ A, wickBase N n a := by
  simp only [wickPush,wickParents,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a p => by simp [v a p]

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma wick_missing (u : a ∉ onyxSources N n) :
    basaltCount N n a = rubyCount N n a := by
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter,garnet_visit]
  have g : RubyWalk (onyxSources N n) x a ↔ rubyEnd N n x = a :=
    ⟨fun h => ((ruby_stop ..).mp ⟨u,h⟩).1,fun v => ((ruby_stop ..).mpr ⟨v,u⟩).2⟩
  rw [g]

lemma wick_mark (N n : ℕ) : basaltCount N n 8 = onyxScan N n := by
  rw [onyx_scan,onyxCount]
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_filter,garnet_visit]
  exact and_congr_right fun _ => ⟨fun h => basalt_mark ⟨basalt_eight N n,h⟩,
    fun v => (garnet_stop v).2⟩

lemma wick_stop (p : z ∉ onyxSources N n) (h : z ≠ 8) (v : z ∉ basaltBins N n) :
    wickBase N n z = 0 := by
  rw [wickBase,wick_missing p,rubyCount]
  have g : (Ico N (2*N)).filter (fun x => rubyEnd N n x = z) = ∅ := by
    refine eq_empty_of_forall_notMem fun x b => ?_
    obtain ⟨t,f⟩ := mem_filter.mp b
    exact v (mem_filter.mpr ⟨mem_image.mpr ⟨x,t,f⟩,h,p⟩)
  rw [g,card_empty]
  decide

def wickWindow (N n : ℕ) :=
  insert 4 (insert 8 (onyxSources N n ∪ basaltBins N n ∪ (onyxSources N n).image collatzStep))

lemma wick_blank (t : z ∉ wickWindow N n) : wickBase N n z = 0 := by
  simp only [wickWindow,mem_insert,mem_union] at t
  exact wick_stop (by tauto) (by tauto) (by tauto)

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma wick_image (b : a ∈ onyxSources N n) : collatzStep a ∈ wickWindow N n :=
  mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ b)))

lemma wick_empty (v : z ∉ wickWindow N n) (p : A ⊆ onyxSources N n) :
    wickPush N n A z = 0 := by
  refine sum_eq_zero fun a h => ?_
  obtain ⟨b,rfl⟩ := wick_parent.mp h
  exact (v (wick_image (p b))).elim

lemma wick_doors (S : Finset ℕ) : basaltDoors S ⊆ S := filter_subset ..

lemma wick_support (v : z ∉ wickWindow N n) :
    wickPlus N n z = 0 ∧ wickMinus N n z = 0 := by
  constructor
  · rw [wickPlus,wick_blank v,Nat.zero_sub]
  have h : z ≠ 4 := fun e => v (e ▸ mem_insert_self ..)
  rw [wickMinus,wick_empty v (wick_doors _),ite_eq_right h,zero_add]

lemma wick_without (N n : ℕ) :
    (∑ a ∈ wickEdges (onyxSources N n), wickBase N n a) +
    (∑ a ∈ basaltDoors (onyxSources N n), wickBase N n a) =
      ∑ a ∈ onyxSources N n, wickBase N n a :=
  sum_sdiff (wick_doors _)

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma wick_whole (N n : ℕ) :
    (∑ z ∈ wickWindow N n, wickBase N n z) =
      onyxScan N n ^ 2 + ((∑ z ∈ onyxSources N n, wickBase N n z)
        + ∑ z ∈ basaltBins N n, rubyCount N n z ^ 2) := by
  let T := onyxSources N n ∪ basaltBins N n
  have d : Disjoint (onyxSources N n) (basaltBins N n) :=
    disjoint_left.mpr fun _ h b => (mem_filter.mp b).2.2 h
  have f : 8 ∉ T := by
    intro h
    rcases mem_union.mp h with u|u
    · exact basalt_eight N n u
    exact (mem_filter.mp u).2.1 rfl
  have t : insert 8 T ⊆ wickWindow N n := by
    intro z b
    refine mem_insert_of_mem ?_
    rcases mem_insert.mp b with rfl|b
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_union_left _ b)
  have e : (∑ z ∈ insert 8 T, wickBase N n z) = ∑ z ∈ wickWindow N n, wickBase N n z := by
    refine sum_subset t ?_
    intro z _ h
    simp only [T,mem_insert,mem_union] at h
    exact wick_stop (by tauto) (by tauto) (by tauto)
  rw [← e,sum_insert f,show wickBase N n 8 = onyxScan N n ^ 2 by rw [wickBase,wick_mark]]
  unfold T
  rw [sum_union d]
  exact congrArg (fun w => onyxScan N n ^ 2 + ((∑ z ∈ onyxSources N n, wickBase N n z) + w))
    (sum_congr rfl fun z b => by rw [wickBase,wick_missing (mem_filter.mp b).2.2])

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

/-- The nonnegative rows sum to exactly the observed collision
count, including marked inputs and excluding bare-cycle singletons. -/
theorem wick_plus (N n : ℕ) :
    ∑ z ∈ wickWindow N n, wickPlus N n z = onyxScan N n ^ 2 + basaltSquare N n := by
  let S := onyxSources N n
  let L := wickWindow N n
  have t := sum_congr (s₁:=L) rfl fun z _ => wick_split N n z
  rw [sum_add_distrib,wick_total L (wickEdges S) (fun a h => wick_image (mem_sdiff.mp h).1) N n] at t
  have v := wick_without N n
  change (∑ z ∈ L, wickPlus N n z) + (∑ a ∈ wickEdges S, wickBase N n a) =
    ∑ z ∈ L, wickBase N n z at t
  have b := wick_whole N n
  change (∑ z ∈ L, wickPlus N n z) =
    onyxScan N n ^ 2 + ((∑ z ∈ basaltBins N n, rubyCount N n z ^ 2) +
      ∑ a ∈ basaltDoors S, wickBase N n a)
  dsimp only [L,S] at *
  omega

theorem wick_minus (N n : ℕ) :
    ∑ z ∈ wickWindow N n, wickMinus N n z =
      (∑ a ∈ basaltDoors (onyxSources N n), basaltCount N n a ^ 2) + onyxScan N n ^ 2 := by
  simp only [wickMinus,sum_add_distrib]
  rw [wick_total _ _ (fun _ h => wick_image (wick_doors _ h))]
  have e : 4 ∈ wickWindow N n := mem_insert_self ..
  simp [wickBase,e]

end CollatzConjecture.Ceiling.RecordedParentRows

namespace CollatzConjecture.Ceiling.RecordedParentRows
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ}

lemma wick_push_split (S : Finset ℕ) (N n z : ℕ) :
    wickPush N n (wickEdges S) z + wickPush N n (basaltDoors S) z = wickPush N n S z := by
  simp only [wickPush,wickParents,sum_filter]
  exact sum_sdiff (wick_doors _)

/-- The signed difference uses the original table without any tests
of periodicity. The correction at 4 restores the outgoing edge of 8. -/
theorem wick_sign (N n z : ℕ) :
    wickPlus N n z + (wickPush N n (onyxSources N n) z +
      if z = 4 then onyxScan N n ^ 2 else 0) = wickBase N n z + wickMinus N n z := by
  rw [← wick_push_split,wickMinus,← wick_split N n z]
  omega

lemma wick_points (N n z : ℕ) :
    wickPush N n (onyxSources N n) z =
      ∑ a ∈ parents (2*z) z, if a ∈ onyxSources N n then wickBase N n a else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  rw [wick_parent,mem_filter]
  exact ⟨fun h => ⟨parent_mem h.2,h.1⟩,fun h => ⟨h.2,(mem_filter.mp h.1).2⟩⟩

end CollatzConjecture.Ceiling.RecordedParentRows
