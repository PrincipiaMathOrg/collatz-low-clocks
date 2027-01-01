import Collatz.Community.Ledger.RecordedParentLimit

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
# A count of meetings pays for accumulated changes of signed rows

Use the finite table and the integer torchRow of RecordedParentLimit.
Let B count ordered pairs with any common vertex in the table
(including pairs entering a shared cycle via different gates).
Let E count pairs ending at one missing source other than 8.

The potential 2*B-E is monotone. For any increasing sequence of
depths, the sum of absolute changes of all the integer rows across
all comparisons is at most the rise of this potential (cairn_chain).

The key point is CairnFirst.persist. If an already met pair has a
first common vertex in the enlarged table, it already had exactly
that first vertex in the smaller table. Thus gains require newly
met pairs, even when adding arrows has closed a cycle. Every
negative charge is monotone. This proof works in integers at every
recording depth; it has no asymptotic or period assumptions.
-/

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

/-- First common vertex in a partial map. -/
def CairnFirst (S : Finset ℕ) (x y z : ℕ) : Prop :=
  RubyWalk S x z ∧ RubyWalk S y z ∧
  ∀ a ∈ S, collatzStep a = z → RubyWalk S x a → RubyWalk S y a → False

def CairnMeet (S : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ z, RubyWalk S x z ∧ RubyWalk S y z

lemma RubyWalk.enlarge (v : RubyWalk A x z) (u : A ⊆ S) : RubyWalk S x z := by
  obtain ⟨i,r,b⟩ := v
  exact ⟨i,r,fun j g => u (b j g)⟩

lemma CairnFirst.swap (q : CairnFirst S x y z) : CairnFirst S y x z :=
  ⟨q.2.1,q.1,fun a b e u v => q.2.2 a b e v u⟩

/-- If w is already common then every recorded first meeting
has to occur no later than w on either walk. -/
lemma CairnFirst.before (q : CairnFirst S x y z) (h : RubyWalk S y a)
    (r : collatzStep^[i] x = a) (t : collatzStep^[j] x = z)
    (v : ∀ k < j, collatzStep^[k] x ∈ S) : j ≤ i := by
  by_contra! p
  let k := j-1
  have b : k.succ=j := by unfold k;omega
  have d : i ≤ k := by unfold k;omega
  have g : k < j := by omega
  have u : RubyWalk S a (collatzStep^[k] x) := by
    refine ⟨k-i,?_,?_⟩
    · rw [← r,← Function.iterate_add_apply,Nat.sub_add_cancel d]
    intro l m
    rw [← r,← Function.iterate_add_apply]
    exact v _ (by omega)
  exact q.2.2 _ (v k g) (by rw [← Function.iterate_succ_apply' collatzStep k x,b,t])
    ⟨k,rfl,fun _ e => v _ (e.trans g)⟩ (h.follow u)

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma CairnFirst.unique (p : CairnFirst S x y z) (q : CairnFirst S x y a) : z = a := by
  obtain ⟨i,r,b⟩ := p.1
  obtain ⟨j,t,v⟩ := q.1
  have g : i=j := le_antisymm (p.before q.2.1 t r b) (q.before p.2.1 r t v)
  rw [← r,← t,g]

lemma CairnFirst.earlier (p : CairnFirst S x y z) (u : A ⊆ S)
    (a₁ : RubyWalk A x a) (a₂ : RubyWalk A y a) : RubyWalk A x z := by
  obtain ⟨i,r,b⟩ := a₁
  obtain ⟨j,t,v⟩ := p.1
  have g := p.before (RubyWalk.enlarge a₂ u) r t v
  exact ⟨j,t,fun _ e => b _ (e.trans_le g)⟩

/-- Adding arrows cannot give an already met pair a new first
common vertex. It can remove one when a cycle closes. -/
theorem CairnFirst.persist (p : CairnFirst S x y z) (u : A ⊆ S)
    (q : CairnMeet A x y) : CairnFirst A x y z := by
  obtain ⟨a,t,v⟩ := q
  exact ⟨p.earlier u t v,p.swap.earlier u v t,
    fun _ b e r s => p.2.2 _ (u b) e (RubyWalk.enlarge r u) (RubyWalk.enlarge s u)⟩

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

def cairnPairs (N n z : ℕ) := wickVisits N n z ×ˢ wickVisits N n z

def cairnRoots (N n z : ℕ) := cairnPairs N n z \
  (wickParents (wickEdges (onyxSources N n)) z).biUnion (cairnPairs N n)

lemma cairn_pairs : (x,y) ∈ cairnPairs N n z ↔ x ∈ Ico N (2*N) ∧ y ∈ Ico N (2*N) ∧
    RubyWalk (onyxSources N n) x z ∧ RubyWalk (onyxSources N n) y z := by
  rw [cairnPairs,mem_product,wick_visits,wick_visits]
  tauto

lemma cairn_size (N n z : ℕ) : (cairnPairs N n z).card = wickBase N n z := by
  rw [cairnPairs,card_product,wick_base,pow_two]

theorem cairn_price (N n z : ℕ) : (cairnRoots N n z).card = wickPlus N n z := by
  let A := wickParents (wickEdges (onyxSources N n)) z
  have v : Set.PairwiseDisjoint (↑A : Set ℕ) (cairnPairs N n) := by
    intro a u b q h
    obtain ⟨i,t⟩ := wick_parent.mp u
    obtain ⟨j,l⟩ := wick_parent.mp q
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ w r
    exact h (wick_only (basalt_eight N n) i j (cairn_pairs.mp w).2.2.1
      (cairn_pairs.mp r).2.2.1 (t.trans l.symm))
  have b : A.biUnion (cairnPairs N n) ⊆ cairnPairs N n z := by
    refine biUnion_subset.mpr fun a u p m => ?_
    obtain ⟨g,f⟩ := mem_product.mp m
    exact mem_product.mpr ⟨wick_push u g,wick_push u f⟩
  rw [cairnRoots,card_sdiff_of_subset b,cairn_size,card_biUnion v]
  simp only [cairn_size,wickPlus,wickPush,A]

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma cairn_roots : (x,y) ∈ cairnRoots N n z ↔ x ∈ Ico N (2*N) ∧ y ∈ Ico N (2*N) ∧
    CairnFirst (onyxSources N n) x y z := by
  constructor
  · intro h
    obtain ⟨v,q⟩ := mem_sdiff.mp h
    obtain ⟨u,i,t,b⟩ := cairn_pairs.mp v
    refine ⟨u,i,t,b,?_⟩
    intro a w e r s
    by_cases g : a ∈ basaltDoors (onyxSources N n)
    · have l := (basalt_door g).1.2
      have p : wickPlus N n (collatzStep a) = 0 := torch_cycle (basalt_forward (garnet_inside (basalt_known g)) ⟨1,rfl⟩) l
      rw [e,← cairn_price] at p
      exact (card_pos.mpr ⟨_,h⟩).ne' p
    exact q (mem_biUnion.mpr ⟨a,wick_parent.mpr ⟨mem_sdiff.mpr ⟨w,g⟩,e⟩,
      cairn_pairs.mpr ⟨u,i,r,s⟩⟩)
  rintro ⟨u,i,t,b,h⟩
  refine mem_sdiff.mpr ⟨cairn_pairs.mpr ⟨u,i,t,b⟩,?_⟩
  intro p
  obtain ⟨a,w,q⟩ := mem_biUnion.mp p
  obtain ⟨g,e⟩ := wick_parent.mp w
  exact h a (mem_sdiff.mp g).1 e (cairn_pairs.mp q).2.2.1 (cairn_pairs.mp q).2.2.2

lemma cairn_disjoint (N n : ℕ) {u v : ℕ} (h : u ≠ v) :
    Disjoint (cairnRoots N n u) (cairnRoots N n v) := by
  refine disjoint_left.mpr ?_
  rintro ⟨x,y⟩ p q
  exact h ((cairn_roots.mp p).2.2.unique (cairn_roots.mp q).2.2)

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

/-- Count a pair just once even if two distinct entrances
lead to a shared cycle. -/
def cairnAll (N n : ℕ) := (wickWindow N n).biUnion (cairnPairs N n)

lemma cairn_all : (x,y) ∈ cairnAll N n ↔ x ∈ Ico N (2*N) ∧ y ∈ Ico N (2*N) ∧
    CairnMeet (onyxSources N n) x y := by
  constructor
  · intro p
    obtain ⟨z,_,v⟩ := mem_biUnion.mp p
    obtain ⟨a,b,t⟩ := cairn_pairs.mp v
    exact ⟨a,b,z,t⟩
  rintro ⟨a,b,z,t⟩
  have v : (x,y) ∈ cairnPairs N n z := cairn_pairs.mpr ⟨a,b,t⟩
  refine mem_biUnion.mpr ⟨z,?_,v⟩
  by_contra h
  have l := card_pos.mpr ⟨_,v⟩
  rw [cairn_size,wick_blank h] at l
  exact lt_irrefl _ l

lemma cairn_source (N : ℕ) (g : n ≤ m) : onyxSources N n ⊆ onyxSources N m := by
  intro z h
  obtain ⟨x,a,i,b,c,d⟩ := (onyx_sources N n z).mp h
  exact (onyx_sources N m z).mpr ⟨x,a,i,b.trans_le g,c,d⟩

lemma cairn_more (N : ℕ) (g : n ≤ m) : cairnAll N n ⊆ cairnAll N m := by
  rintro ⟨x,y⟩ h
  obtain ⟨a,b,z,u,v⟩ := cairn_all.mp h
  exact cairn_all.mpr ⟨a,b,z,RubyWalk.enlarge u (cairn_source N g),RubyWalk.enlarge v (cairn_source N g)⟩

lemma cairn_new (N z : ℕ) (g : n ≤ m) :
    cairnRoots N m z \ cairnRoots N n z ⊆ cairnAll N m \ cairnAll N n := by
  rintro ⟨x,y⟩ h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨i,j,v⟩ := cairn_roots.mp a
  exact mem_sdiff.mpr ⟨cairn_all.mpr ⟨i,j,z,v.1,v.2.1⟩,fun w => b
    (cairn_roots.mpr ⟨i,j,v.persist (cairn_source N g) (cairn_all.mp w).2.2⟩)⟩

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma cairn_diff (B A : Finset (ℕ × ℕ)) : B.card - A.card ≤ (B \ A).card := by
  have t := card_sdiff_add_card_inter B A
  have p := card_le_card (inter_subset_right (s₁:=B) (s₂:=A))
  omega

/-- Only newly meeting pairs can increase a positive row. The
bound is simultaneous over all vertices, with no factor for height. -/
theorem cairn_gain (N : ℕ) (g : n ≤ m) (A : Finset ℕ) :
    (∑ z ∈ A, (wickPlus N m z - wickPlus N n z)) ≤
      (cairnAll N m).card - (cairnAll N n).card := by
  let L := fun z => cairnRoots N m z \ cairnRoots N n z
  have h : Set.PairwiseDisjoint (↑A : Set ℕ) L := by
    intro a _ b _ d
    exact (cairn_disjoint N m d).mono sdiff_subset sdiff_subset
  have v : A.biUnion L ⊆ cairnAll N m \ cairnAll N n :=
    biUnion_subset.mpr fun z _ => cairn_new N z g
  rw [← card_sdiff_of_subset (cairn_more N g)]
  refine le_trans ?_ (card_le_card v)
  rw [card_biUnion h]
  refine sum_le_sum fun z _ => ?_
  rw [← cairn_price,← cairn_price]
  exact cairn_diff _ _

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

lemma cairn_visit (N z : ℕ) (g : n ≤ m) : wickVisits N n z ⊆ wickVisits N m z := by
  intro x u
  obtain ⟨i,t⟩ := wick_visits.mp u
  exact wick_visits.mpr ⟨i,RubyWalk.enlarge t (cairn_source N g)⟩

lemma cairn_base (N z : ℕ) (g : n ≤ m) : wickBase N n z ≤ wickBase N m z := by
  rw [wick_base,wick_base]
  exact Nat.pow_le_pow_left (card_le_card (cairn_visit N z g)) _

lemma cairn_mark (N : ℕ) (g : n ≤ m) : onyxScan N n ^ 2 ≤ onyxScan N m ^ 2 := by
  simpa only [wickBase,wick_mark] using cairn_base N 8 g

lemma cairn_door (u : A ⊆ S) : basaltDoors A ⊆ basaltDoors S := by
  intro a v
  obtain ⟨p,h⟩ := basalt_door v
  exact basalt_mem h (fun i => u (garnet_inside (basalt_known v) i)) p

/-- Each negative row is monotone, including the credit at 4. -/
theorem cairn_minus (N z : ℕ) (g : n ≤ m) : wickMinus N n z ≤ wickMinus N m z := by
  rw [wickMinus,wickMinus,wickPush,wickPush]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (fun a _ => cairn_base N a g)).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro a v
    obtain ⟨u,b⟩ := wick_parent.mp v
    exact wick_parent.mpr ⟨cairn_door (cairn_source N g) u,b⟩
  split
  · exact cairn_mark N g
  exact le_rfl

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

def cairnFlux (N n : ℕ) := ∑ z ∈ basaltBins N n, rubyCount N n z ^ 2

def cairnCost (N n m : ℕ) (A : Finset ℕ) :=
  ∑ z ∈ A, (torchRow N m z - torchRow N n z).natAbs

lemma cairn_flux (v : wickWindow N n ⊆ A) :
    (∑ z ∈ A, wickPlus N n z) = (∑ z ∈ A, wickMinus N n z) + cairnFlux N n := by
  rw [← sum_subset v (fun _ _ h => (wick_support h).1),
    ← sum_subset v (fun _ _ h => (wick_support h).2), wick_plus,wick_minus,
    basaltSquare,cairnFlux]
  omega

lemma cairn_row (N z : ℕ) (g : n ≤ m) :
    (torchRow N m z - torchRow N n z).natAbs + wickPlus N m z + wickMinus N n z ≤
      wickPlus N n z + wickMinus N m z + 2*(wickPlus N m z - wickPlus N n z) := by
  rw [torch_row,torch_row]
  have v := cairn_minus N z g
  omega

theorem cairn_step (N : ℕ) (g : n ≤ m) (A : Finset ℕ) :
    cairnCost N n m A + cairnFlux N m + 2*(cairnAll N n).card ≤
      cairnFlux N n + 2*(cairnAll N m).card := by
  let L := A ∪ (wickWindow N n ∪ wickWindow N m)
  have f : wickWindow N n ⊆ L := subset_union_left.trans subset_union_right
  have b : wickWindow N m ⊆ L := subset_union_right.trans subset_union_right
  have t := sum_le_sum (s:=L) (fun z _ => cairn_row N z g)
  simp only [sum_add_distrib,← mul_sum,cairn_flux f,cairn_flux b] at t
  have k : cairnCost N n m A ≤ cairnCost N n m L :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
  have u := cairn_gain N g L
  have r := card_le_card (cairn_more N g)
  unfold cairnCost at *
  omega

end CollatzConjecture.Ceiling.RecordedParentMovement

namespace CollatzConjecture.Ceiling.RecordedParentMovement
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D : ℕ → ℕ}

/-- The potential is twice the number of ordered pairs meeting
anywhere minus the terminal square away from 8. Its rise pays for
the entire accumulated absolute change of all signed rows. -/
theorem cairn_chain (N : ℕ) (u : Monotone D) (L : ℕ) (U : ℕ → Finset ℕ) :
    (∑ i ∈ range L, cairnCost N (D i) (D (i+1)) (U i)) + cairnFlux N (D L) +
      2*(cairnAll N (D 0)).card ≤ cairnFlux N (D 0) + 2*(cairnAll N (D L)).card := by
  induction L with
  | zero => simp
  | succ i h =>
    rw [sum_range_succ]
    have v := cairn_step N (u (show i ≤ i+1 by omega)) (U i)
    omega

end CollatzConjecture.Ceiling.RecordedParentMovement
