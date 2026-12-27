import Collatz.Community.Ledger.RecordedParentWindow
import Collatz.Community.Ledger.RecordedParentVariation
import Collatz.Community.Ledger.BareCycleBalance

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
# Exact movement defect and the cycle question

Use the pooled paths of RecordedParentMovement, with N>4. A pair
has a first common vertex if some shared vertex has no shared
recorded parent. Its two positions in the paths need not coincide.

* mallow_exact and mallow_limit. The difference between the
  potential and the sum of absolute rows equals twice the number
  of agreeing pairs with no first common vertex. At any late depth
  this pair fraction tends to the bare-cycle probability.
* mallow_change. The defect in a comparison is twice the number of
  newly agreeing ordered pairs with no first vertex at the later
  depth. Old agreements that later lose a first vertex contribute
  no defect. The partition formula is mallow_chain.
* mallow_test_exact and mallow_every are closed equivalences to
  NoNontrivialCycle. It suffices to attain equality in the direct
  comparison from zero to floor(log2 N) for arbitrarily large N.
  A nontrivial cycle would give a quadratic defect eventually.

The proof uses the imported existence theorems common_law and
density_list. The vanishing of the defect remains open.
-/

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- Pairs with a first common vertex in the pooled graph. -/
def mallowFirst (N n : ℕ) := (wickWindow N n).biUnion (cairnRoots N n)

/-- Pairs that meet but have no first common vertex. -/
def mallowBare (N n : ℕ) := cairnAll N n \ mallowFirst N n

lemma mallow_first : (x,y) ∈ mallowFirst N n ↔ x ∈ Ico N (2*N) ∧ y ∈ Ico N (2*N) ∧
    ∃ z, CairnFirst (onyxSources N n) x y z := by
  constructor
  · intro p
    obtain ⟨z,_,v⟩ := mem_biUnion.mp p
    obtain ⟨a,b,t⟩ := cairn_roots.mp v
    exact ⟨a,b,z,t⟩
  rintro ⟨a,b,z,t⟩
  have v : (x,y) ∈ cairnRoots N n z := cairn_roots.mpr ⟨a,b,t⟩
  refine mem_biUnion.mpr ⟨z,?_,v⟩
  by_contra h
  have l := card_pos.mpr ⟨_,v⟩
  rw [cairn_price,(wick_support h).1] at l
  exact lt_irrefl _ l

lemma mallow_sub (N n : ℕ) : mallowFirst N n ⊆ cairnAll N n := by
  rintro ⟨x,y⟩ h
  obtain ⟨u,v,z,t⟩ := mallow_first.mp h
  exact cairn_all.mpr ⟨u,v,z,t.1,t.2.1⟩

lemma mallow_roots (N n : ℕ) :
    (mallowFirst N n).card = ∑ z ∈ wickWindow N n, wickPlus N n z := by
  rw [mallowFirst,card_biUnion (fun _ _ _ _ h => cairn_disjoint N n h)]
  simp only [cairn_price]

/-- Equality in the integer bound at a single date. -/
theorem mallow_exact (g : 4 < N) (n : ℕ) :
    (∑ z ∈ wickWindow N n, (torchRow N n z).natAbs) +
      cairnFlux N n + 2*(mallowBare N n).card = 2*(cairnAll N n).card := by
  have b := card_le_card (mallow_sub N n)
  rw [mallowBare,card_sdiff_of_subset (mallow_sub N n),mallow_roots]
  rw [mallow_roots] at b
  simp only [(torch_cut g n _).2.2,sum_add_distrib]
  have u := cairn_flux (N:=N) (n:=n) (Finset.Subset.refl _)
  omega

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

noncomputable def mallowRate (N n : ℕ) := ((mallowBare N n).card:ℝ)/(N:ℝ)^2

lemma mallow_norm (N n : ℕ) :
    spireNorm N n =
    ((∑ z ∈ wickWindow N n, (torchRow N n z).natAbs:ℕ):ℝ)/(N:ℝ)^2 := by
  simp only [spireNorm,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [← torch_real,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma mallow_rate (g : 4 < N) (n : ℕ) :
    mallowRate N n = (bastionValue N n - spireNorm N n)/2 := by
  have b := congrArg (fun i : ℕ => (i:ℝ)/(N:ℝ)^2) (mallow_exact g n)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_assoc] at b
  rw [mallowRate,bastionValue,mallow_norm]
  linarith only [b]

theorem mallow_limit (h : CommonLaw μ) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => mallowRate N (D N)) atTop (𝓝 (μ BareCycle)) := by
  obtain ⟨f,p⟩ := density_list
  have t : Tendsto (fun N => bastionValue N (D N)) atTop
      (𝓝 (2*μ Set.Nonempty - μ Set.Infinite)) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    filter_upwards [bastion_value h (half_pos e),b] with N u v
    rw [Real.dist_eq]
    exact (u _ v).trans_lt (half_lt_self e)
  have w := (t.sub (spire_limit p h b)).div_const 2
  rw [show (2*μ Set.Nonempty - μ Set.Infinite -
    (obstruction μ+2*f 8^2))/2 = μ BareCycle by
      rw [tarn_home h p,tarn_away h,obstruction];ring] at w
  exact w.congr' ((eventually_gt_atTop 4).mono fun _ g => (mallow_rate g _).symm)

theorem mallow_test (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => mallowRate N (D N)) atTop (𝓝 0) ↔ NoNontrivialCycle := by
  obtain ⟨μ,h⟩ := common_law
  rw [← h.bare_zero]
  have t := mallow_limit h b
  constructor
  · intro l
    exact tendsto_nhds_unique t l
  intro u
  rwa [u] at t

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- If there is any new-table first meeting at z, a recorded
parent of z on a walk that already visited z must be old.
Otherwise it would be reachable from z and so shared. -/
lemma mallow_parent (q : CairnFirst S u v z) (p : RubyWalk A x z)
    (w : a ∈ S) (e : collatzStep a = z) (h : RubyWalk S x a) :
    a ∈ A ∧ RubyWalk A x a := by
  obtain ⟨i,r,b⟩ := p
  obtain ⟨j,t,d⟩ := h
  rcases lt_or_ge j i with k|k
  · exact ⟨t ▸ b j k,j,t,fun _ l => b _ (l.trans k)⟩
  have f : RubyWalk S z a := by
    refine ⟨j-i,?_,?_⟩
    · rw [← r,← Function.iterate_add_apply,Nat.sub_add_cancel k,t]
    intro l y
    rw [← r,← Function.iterate_add_apply]
    exact d _ (by omega)
  exact (q.2.2 _ w e (q.1.follow f) (q.2.1.follow f)).elim

lemma mallow_keep (q : CairnFirst S u v z) (d : A ⊆ S) (p : CairnFirst A x y z) :
    CairnFirst S x y z := by
  refine ⟨RubyWalk.enlarge p.1 d,RubyWalk.enlarge p.2.1 d,?_⟩
  intro a w e f g
  obtain ⟨h,i⟩ := mallow_parent q p.1 w e f
  exact p.2.2 a h e i (mallow_parent q p.2.1 w e g).2

lemma mallow_more (g : n ≤ m) (q : (cairnRoots N m z).Nonempty) :
    cairnRoots N n z ⊆ cairnRoots N m z := by
  obtain ⟨⟨u,v⟩,r⟩ := q
  rintro ⟨x,y⟩ h
  obtain ⟨i,j,p⟩ := cairn_roots.mp h
  exact cairn_roots.mpr ⟨i,j,mallow_keep (cairn_roots.mp r).2.2 (cairn_source N g) p⟩

lemma mallow_price (N z : ℕ) (g : n ≤ m) :
    (cairnRoots N m z \ cairnRoots N n z).card =
      wickPlus N m z - wickPlus N n z := by
  rw [← cairn_price,← cairn_price]
  rcases (cairnRoots N m z).eq_empty_or_nonempty with h|h
  · simp [h]
  exact card_sdiff_of_subset (mallow_more g h)

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- The extra pairs that agree for the first time and have a
first common vertex at that observation. -/
lemma mallow_union (g : n ≤ m) (b : wickWindow N m ⊆ A) :
    A.biUnion (fun z => cairnRoots N m z \ cairnRoots N n z) =
      mallowFirst N m \ cairnAll N n := by
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro l
    obtain ⟨z,_,v⟩ := mem_biUnion.mp l
    obtain ⟨i,j,h⟩ := cairn_roots.mp (mem_sdiff.mp v).1
    exact mem_sdiff.mpr ⟨mallow_first.mpr ⟨i,j,z,h⟩,(mem_sdiff.mp (cairn_new N z g v)).2⟩
  intro l
  obtain ⟨q,h⟩ := mem_sdiff.mp l
  obtain ⟨z,i,t⟩ := mem_biUnion.mp q
  refine mem_biUnion.mpr ⟨z,b i,mem_sdiff.mpr ⟨t,fun v => h ?_⟩⟩
  obtain ⟨r,s,e⟩ := cairn_roots.mp v
  exact cairn_all.mpr ⟨r,s,z,e.1,e.2.1⟩

lemma mallow_gain (g : n ≤ m) (b : wickWindow N m ⊆ A) :
    (∑ z ∈ A, (wickPlus N m z - wickPlus N n z)) =
    (mallowFirst N m \ cairnAll N n).card := by
  have t : Set.PairwiseDisjoint (↑A : Set ℕ)
      (fun z => cairnRoots N m z \ cairnRoots N n z) := by
    intro a _ b _ d
    exact (cairn_disjoint N m d).mono sdiff_subset sdiff_subset
  rw [← mallow_union g b,card_biUnion t]
  exact sum_congr rfl fun z _ => (mallow_price N z g).symm

lemma mallow_split (N n m : ℕ) :
    (mallowFirst N m \ cairnAll N n).card + (mallowBare N m \ cairnAll N n).card =
      (cairnAll N m \ cairnAll N n).card := by
  have h : Disjoint (mallowFirst N m \ cairnAll N n) (mallowBare N m \ cairnAll N n) :=
    disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (mem_sdiff.mp b).1).2 (mem_sdiff.mp a).1
  rw [← card_union_of_disjoint h]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff,mallowBare]
  have v : x ∈ mallowFirst N m → x ∈ cairnAll N m := fun a => mallow_sub _ _ a
  constructor
  · rintro (⟨a,b⟩|⟨⟨a,_⟩,b⟩)
    · exact ⟨v a,b⟩
    exact ⟨a,b⟩
  rintro ⟨a,b⟩
  by_cases q : x ∈ mallowFirst N m
  · exact Or.inl ⟨q,b⟩
  exact Or.inr ⟨⟨a,q⟩,b⟩

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma mallow_row (a : 4 < N) (z : ℕ) (g : n ≤ m) :
    (torchRow N m z - torchRow N n z).natAbs + wickPlus N m z + wickMinus N n z =
      wickPlus N n z + wickMinus N m z + 2*(wickPlus N m z - wickPlus N n z) := by
  rw [torch_row,torch_row]
  have v := cairn_minus N z g
  rcases torch_disjoint a m z with h|h <;> omega

/-- Exact defect of the movement bound. Charge each newly met pair
twice if at the new depth it lacks a first common vertex. No count
is made for an old meeting whose first vertex has since disappeared. -/
theorem mallow_change (a : 4 < N) (g : n ≤ m)
    (u : wickWindow N n ⊆ A) (v : wickWindow N m ⊆ A) :
    cairnCost N n m A + cairnFlux N m + 2*(cairnAll N n).card +
      2*(mallowBare N m \ cairnAll N n).card =
      cairnFlux N n + 2*(cairnAll N m).card := by
  have t := sum_congr (s₁:=A) rfl (fun z _ => mallow_row a z g)
  simp only [sum_add_distrib,← mul_sum,cairn_flux u,cairn_flux v,mallow_gain g v] at t
  have w := mallow_split N n m
  rw [card_sdiff_of_subset (cairn_more N g)] at w
  have r := card_le_card (cairn_more N g)
  unfold cairnCost
  omega

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

def mallowMove (N n m : ℕ) :=
  cairnCost N n m (wickWindow N n ∪ wickWindow N m)

def mallowSkip (N n m : ℕ) :=
  (mallowBare N m \ cairnAll N n).card

theorem mallow_chain (a : 4 < N) (u : Monotone D) (L : ℕ) :
    (∑ i ∈ range L, mallowMove N (D i) (D (i+1))) + cairnFlux N (D L) +
      2*(cairnAll N (D 0)).card +
      2*(∑ i ∈ range L, mallowSkip N (D i) (D (i+1))) =
      cairnFlux N (D 0) + 2*(cairnAll N (D L)).card := by
  induction L with
  | zero => simp
  | succ i h =>
    rw [sum_range_succ,sum_range_succ]
    have v := mallow_change a (u (show i ≤ i+1 by omega)) subset_union_left subset_union_right
    unfold mallowMove mallowSkip at *
    omega

lemma mallow_persistent (N : ℕ) (g : n ≤ m) : mallowBare N n ⊆ mallowBare N m := by
  rintro ⟨x,y⟩ h
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
  refine mem_sdiff.mpr ⟨cairn_more N g a,?_⟩
  intro t
  obtain ⟨i,j,z,q⟩ := mallow_first.mp t
  exact b (mallow_first.mpr ⟨i,j,z,q.persist (cairn_source N g) (cairn_all.mp a).2.2⟩)

/-- The total number of missed first vertices cannot exceed the
final number of unrooted pairs, independently of the partition. -/
theorem mallow_charge (N : ℕ) (u : Monotone D) (L : ℕ) :
    (∑ i ∈ range L, mallowSkip N (D i) (D (i+1))) +
      (mallowBare N (D 0)).card ≤ (mallowBare N (D L)).card := by
  induction L with
  | zero => simp
  | succ i h =>
    rw [sum_range_succ]
    have b := mallow_persistent N (u (show i ≤ i+1 by omega))
    have s : mallowBare N (D i) ⊆ cairnAll N (D i) := sdiff_subset
    have d := card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl
      (mallowBare N (D (i+1)))) s)
    rw [card_sdiff_of_subset b] at d
    have q := card_le_card b
    unfold mallowSkip at *
    omega

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

lemma mallow_zero_path (h : RubyWalk (onyxSources N 0) x z) : x = z := by
  obtain ⟨i,u,v⟩ := h
  rcases Nat.eq_zero_or_pos i with rfl|a
  · exact u
  obtain ⟨_,_,_,t,_⟩ := (onyx_sources N 0 _).mp (v 0 a)
  omega

lemma mallow_open (N : ℕ) : (cairnAll N 0).card ≤ N := by
  have v : cairnAll N 0 ⊆ (Ico N (2*N)).image (fun x => (x,x)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,_,z,t,u⟩ := cairn_all.mp h
    have d := (mallow_zero_path t).trans (mallow_zero_path u).symm
    exact mem_image.mpr ⟨x,a,by rw [d]⟩
  have u := (card_le_card v).trans card_image_le
  rw [Nat.card_Ico] at u
  omega

lemma mallow_error (N n : ℕ) :
    mallowSkip N 0 n ≤ (mallowBare N n).card ∧
      (mallowBare N n).card ≤ mallowSkip N 0 n + N := by
  have b := cairn_diff (mallowBare N n) (cairnAll N 0)
  have f := mallow_open N
  refine ⟨card_le_card sdiff_subset,?_⟩
  unfold mallowSkip
  omega

theorem mallow_chord (h : CommonLaw μ) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => (mallowSkip N 0 (D N):ℝ)/(N:ℝ)^2) atTop (𝓝 (μ BareCycle)) := by
  have z : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (mallow_limit h b).sub z
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t (mallow_limit h b) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N u
    have a := (Nat.cast_le (α:=ℝ)).mpr (mallow_error N (D N)).2
    rw [Nat.cast_add] at a
    have p : 0 < (N:ℝ) := by positivity
    rw [mallowRate,show 1/(N:ℝ)=N/(N:ℝ)^2 by field_simp,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [a]) (sq_nonneg _)
  exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (mallow_error N (D N)).1) (sq_nonneg _)

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- This quantity uses the final and initial potentials and signed
row changes only. It needs no explicit entrance or cycle test. -/
def mallowDefect (N n : ℕ) :=
  cairnFlux N 0 + 2*(cairnAll N n).card -
    (mallowMove N 0 n + cairnFlux N n + 2*(cairnAll N 0).card)

lemma mallow_defect (g : 4 < N) (n : ℕ) :
    mallowDefect N n = 2*mallowSkip N 0 n := by
  have b := mallow_change g (Nat.zero_le n) subset_union_left subset_union_right
  unfold mallowDefect mallowMove mallowSkip
  omega

theorem mallow_movement (h : CommonLaw μ) (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => (mallowDefect N (D N):ℝ)/(N:ℝ)^2) atTop
      (𝓝 (2*μ BareCycle)) := by
  refine ((mallow_chord h b).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop 4] with N g
  rw [mallow_defect g,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]

/-- At every admissible final depth the direct movement from
depth zero spends the full potential asymptotically exactly if
there are no nontrivial cycles. -/
theorem mallow_equivalence (b : ∀ᶠ N in atTop, 2*N ≤ 5*2^(D N)) :
    Tendsto (fun N => (mallowDefect N (D N):ℝ)/(N:ℝ)^2) atTop (𝓝 0) ↔
      NoNontrivialCycle := by
  obtain ⟨μ,h⟩ := common_law
  rw [← h.bare_zero]
  have t := mallow_movement h b
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique t l)).resolve_left (by norm_num)
  intro u
  rwa [u,mul_zero] at t

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

/-- The first visit of x to the common set has no common recorded
parent unless that vertex is periodic. -/
lemma mallow_cycle (p : CairnMeet S x y)
    (q : ¬∃ z, CairnFirst S x y z) : ∃ z, RubyWalk S x z ∧ Cyclic z := by
  let P (i : ℕ) := (∀ j < i, collatzStep^[j] x ∈ S) ∧ RubyWalk S y (collatzStep^[i] x)
  have f : ∃ i, P i := by
    obtain ⟨_,⟨t,rfl,s⟩,v⟩ := p
    exact ⟨t,s,v⟩
  let i := Nat.find f
  obtain ⟨s,v⟩ := Nat.find_spec f
  let z := collatzStep^[i] x
  have b : RubyWalk S x z := ⟨i,rfl,s⟩
  refine ⟨z,b,?_⟩
  by_contra l
  refine q ⟨z,b,v,?_⟩
  intro a _ e t u
  obtain ⟨j,r,h⟩ := t
  have w : i ≤ j := Nat.find_min' f ⟨h,by rwa [r]⟩
  apply l
  refine ⟨j-i+1,by omega,?_⟩
  rw [Function.iterate_succ_apply']
  change collatzStep (collatzStep^[j-i] (collatzStep^[i] x)) = z
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel w,r,e]

theorem mallow_empty (g : NoNontrivialCycle) (a : 4 < N) (n : ℕ) :
    mallowBare N n = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨x,y⟩ h
  obtain ⟨r,s⟩ := Finset.mem_sdiff.mp h
  obtain ⟨i,j,p⟩ := cairn_all.mp r
  obtain ⟨z,t,k,l,r⟩ := mallow_cycle p (fun u => s (mallow_first.mpr ⟨i,j,u⟩))
  have b := a.trans_le (mem_Ico.mp i).1
  have u : 0 < z := by
    have w (v : ℕ) : 0 < collatzStep^[v] x := by
      induction v with
      | zero => exact (by omega : 0 < x)
      | succ v ih =>
        rw [Function.iterate_succ_apply']
        exact collatzStep_pos ih
    obtain ⟨d,rfl,_⟩ := t
    exact w d
  apply torch_walk (basalt_eight _ _) (by simp [torchHome];omega) t
  simpa only [torchHome,mem_insert,mem_singleton] using g z k u l r

end CollatzConjecture.Ceiling.RecordedParentDefect

namespace CollatzConjecture.Ceiling.RecordedParentDefect
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare SharedArrowThreshold SharedArrowGates SharedArrowComplete RecordedParentRows RecordedParentLimit RecordedParentMovement SharedArrowLimit RecordedParentWindow RecordedParentVariation BareCycleBalance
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

variable {F₁ : ℕ → Prop} {U₁ V₁ R₀ : ℝ} {D₃ : ℕ → ℝ} {h H₀ : ℕ} {μ : (Set ℕ → Prop) → ℝ} {D T₁ : ℕ → ℕ} {W₀ : ℕ → ℕ → Prop} {P₀ P₁ : ℕ → Prop} {A₀ : ℕ → ℕ → ℕ}

def MallowTight (N n m : ℕ) :=
  mallowMove N n m + cairnFlux N m + 2*(cairnAll N n).card =
    cairnFlux N n + 2*(cairnAll N m).card

theorem mallow_tight (g : NoNontrivialCycle) (a : 4 < N) (t : n ≤ m) :
    MallowTight N n m := by
  have b := mallow_change a t subset_union_left subset_union_right
  simpa only [MallowTight,mallowMove,mallow_empty g a,empty_sdiff,card_empty,mul_zero,
    add_zero] using b

def mallowDepth (N : ℕ) := Nat.log 2 N

lemma mallow_depth : ∀ᶠ N in atTop, 2*N ≤ 5*2^(mallowDepth N) := by
  refine Eventually.of_forall fun N => ?_
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ] at h
  unfold mallowDepth
  omega

theorem mallow_positive (g : ¬NoNontrivialCycle) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*(N:ℝ)^2 < (mallowDefect N (mallowDepth N):ℝ) := by
  obtain ⟨μ,h⟩ := common_law
  have p := mt h.bare_zero.mp g
  have u := lt_of_le_of_ne (CommonOrbitPower.event_nonneg h BareCycle) (Ne.symm p)
  refine ⟨μ BareCycle,u,?_⟩
  have r : μ BareCycle < 2*μ BareCycle := by linarith
  filter_upwards [eventually_gt_atTop 0,
    (mallow_movement h mallow_depth).eventually (lt_mem_nhds r)] with N l a
  exact (lt_div_iff₀ (by positivity)).mp a

/-- A single prescribed depth on arbitrarily large samples suffices.
At a failure of the cycle conjecture the gap is eventually quadratic. -/
theorem mallow_test_exact :
    (∀ M : ℕ, ∃ N ≥ M, MallowTight N 0 (mallowDepth N)) ↔ NoNontrivialCycle := by
  constructor
  · intro h
    by_contra g
    obtain ⟨c,l,t⟩ := mallow_positive g
    obtain ⟨B,r⟩ := eventually_atTop.mp t
    obtain ⟨N,u,w⟩ := h B
    have v := r N u
    rw [mallowDefect,← w,Nat.sub_self,Nat.cast_zero] at v
    exact (not_lt_of_ge (mul_nonneg l.le (sq_nonneg _))) v
  intro g M
  exact ⟨M+5,by omega,mallow_tight g (by omega) (Nat.zero_le _)⟩

theorem mallow_every :
    (∀ N : ℕ, 4 < N → ∀ n m, n ≤ m → MallowTight N n m) ↔ NoNontrivialCycle := by
  constructor
  · intro h
    apply mallow_test_exact.mp
    intro M
    exact ⟨M+5,by omega,h _ (by omega) _ _ (Nat.zero_le _)⟩
  exact fun g _ a _ _ t => mallow_tight g a t

end CollatzConjecture.Ceiling.RecordedParentDefect
