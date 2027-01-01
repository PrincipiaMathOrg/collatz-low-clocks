import Collatz.Community.Ledger.SparseNonperiodicCover
import Collatz.Community.Ledger.CommonOrbitTwentieth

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
# First contact with a union of reference paths

Continue CommonOrbitTwentieth and SparseNonperiodicCover. Prompted
by Eric Hou's question in general about changes at joins (4113cc67).
Reference sampling is on ordered pairs and allows repetitions.

* moss_loss. Any finite part of a union of a forward orbits loses
  at most a vertices under one ordinary step. Take a finite union of
  prefixes covering the part. Each vertex of this union is either
  an initial point or the image of another vertex in the union.
* moss_table. Fix j positive and up to 524272^j reference paths.
  One list of at most 72000*j^2*524272^j first contact vertices
  works up to O(2^(-j)) error in every prefix N >= 2^(20j). The
  landing precedes all contacts via crag_table. It reaches the
  sparse seed set within 40*j^2 steps via vale_drop. Count contacts
  before the seed by moss_loss, and after the seed by uniqueness.
* hazel_sample. On any nonempty finite population some k reference
  paths contain the entire common set on all but 1/(k+1) of pairs.
  For fixed x, among k+1 candidates, at most one shares a vertex
  with x outside all remaining paths. Average over insertions.
* hazel_finite and hazel_limit. Take k = 2^j. For both empirical
  and limiting laws, all but O(2^(-j)) of the nonempty intersection
  mass is carried by at most 144000*j^2*524272^j possible sets.
  The lists may depend on the law. This improves the earlier
  2*2^(20j) count. The sign of the retained balance remains open.
-/

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


lemma moss_prefix (p : reachesTarget y x) : ∃ V : Finset ℕ, y ∈ V ∧
    ∀ z ∈ V, z = x ∨ z ∈ V.image collatzStep := by
  obtain ⟨i,rfl⟩ := p
  refine ⟨(range (i+1)).image (fun t => collatzStep^[t] x),
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩,?_⟩
  intro z hz
  obtain ⟨d,l,rfl⟩ := mem_image.mp hz
  cases d with
  | zero => exact Or.inl rfl
  | succ d =>
    have := mem_range.mp l
    exact Or.inr (mem_image.mpr ⟨_,mem_image.mpr ⟨d,mem_range.mpr (by omega),rfl⟩,
      (Function.iterate_succ_apply' ..).symm⟩)

lemma moss_hull (p : ∀ y ∈ S, CragRows A y) :
    ∃ V : Finset ℕ, S ⊆ V ∧ V ⊆ A ∪ V.image collatzStep := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨V,l,g⟩ := ih (fun y h => p _ (mem_insert_of_mem h))
    obtain ⟨a,m,e⟩ := p x (mem_insert_self ..)
    obtain ⟨W,w,v⟩ := moss_prefix e
    refine ⟨V ∪ W, insert_subset (mem_union_right _ w)
      (l.trans subset_union_left),?_⟩
    rw [image_union]
    intro y h
    rcases mem_union.mp h with u|u
    · exact union_subset_union (Subset.refl _) subset_union_left (g u)
    rcases v y u with rfl|b
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_union_right _ b)

/-- A finite restriction of any union of forward paths loses at most
one vertex per initial path under the ordinary map, even with cycles. -/
theorem moss_loss (p : ∀ y ∈ S, CragRows A y) :
    S.card ≤ A.card + (S.image collatzStep).card := by
  obtain ⟨V,m,h⟩ := moss_hull p
  have f : V.image collatzStep ⊆ S.image collatzStep ∪ (V \ S).image collatzStep := by
    intro z b
    obtain ⟨y,v,rfl⟩ := mem_image.mp b
    by_cases q : y ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ q)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨v,q⟩))
  have a := (card_le_card h).trans (card_union_le ..)
  have b := (card_le_card f).trans (card_union_le ..)
  have c := card_image_le (s:=V \ S) (f:=collatzStep)
  have d := card_sdiff_add_card_eq_card m
  omega

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


def MossNear (B : Finset ℕ) (d x : ℕ) := ∃ i ≤ d, collatzStep^[i] x ∈ B

lemma moss_forward (h : CragRows A z) (r : reachesTarget y z) : CragRows A y := by
  obtain ⟨a,v,f⟩ := h
  exact ⟨a,v,follows f r⟩

theorem moss_early {B : Finset ℕ} (p : ∀ y ∈ S, CragRows A y) (q : ∀ y ∈ S, MossNear B d y) :
    S.card ≤ (d+1)*B.card + d*A.card := by
  induction d generalizing S with
  | zero =>
    simp only [zero_add,one_mul,zero_mul,add_zero]
    apply card_le_card
    intro x h
    obtain ⟨i,u,v⟩ := q _ h
    have e : i = 0 := by omega
    subst i
    exact v
  | succ d ih =>
    have e (x) (hx : x ∈ S \ B) := p x (mem_sdiff.mp hx).1
    have g := moss_loss e
    have h := ih (S:=(S \ B).image collatzStep) (by
      intro x hx
      obtain ⟨y,v,rfl⟩ := mem_image.mp hx
      exact moss_forward (e _ v) ⟨1,rfl⟩) (by
      intro x hx
      obtain ⟨y,v,rfl⟩ := mem_image.mp hx
      obtain ⟨u,w⟩ := mem_sdiff.mp v
      obtain ⟨i,l,a⟩ := q _ u
      cases i with
      | zero => exact (w a).elim
      | succ i => exact ⟨i,by omega,a⟩)
    have w : S ⊆ S \ B ∪ B := by intro x h; by_cases m : x ∈ B <;> simp [h,m]
    have := (card_le_card w).trans (card_union_le ..)
    rw [Nat.succ_mul, Nat.succ_mul d A.card]
    omega

lemma moss_seed (l : x < cragH j) :
    MossNear (valeSeeds j) (40*j^2) x := by
  induction j generalizing x with
  | zero =>
    have : x = 0 := by simp [cragH] at l;omega
    subst x
    exact ⟨0,Nat.zero_le _,mem_singleton_self _⟩
  | succ j ih =>
    rw [valeSeeds]
    by_cases h : JasperRare (j+1) x
    · exact ⟨0,Nat.zero_le _,mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr l,h⟩)⟩
    obtain ⟨d,k,u⟩ := vale_drop l h
    obtain ⟨i,r,m⟩ := ih u
    exact ⟨i+d,by nlinarith,by rw [Function.iterate_add_apply]; exact mem_union_left _ m⟩

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


def MossHit (A : Finset ℕ) (x z : ℕ) : Prop :=
  CragRows A z ∧ ∃ i : ℕ, collatzStep^[i] x = z ∧
    ∀ t < i, ¬ CragRows A (collatzStep^[t] x)

theorem moss_unique (p : MossHit A x y) (q : MossHit A x z) : y = z := by
  obtain ⟨a,i,v,b⟩ := p
  obtain ⟨c,j,w,f⟩ := q
  rcases lt_trichotomy i j with u|u|u
  · exact (f i u (v.symm ▸ a)).elim
  · subst j
    exact v.symm.trans w
  exact (b j u (w.symm ▸ c)).elim

lemma moss_first (g : CragRows A y) (r : reachesTarget y x) :
    ∃ z, MossHit A x z ∧ reachesTarget y z := by
  obtain ⟨i,rfl⟩ := r
  have t : ∃ j, CragRows A (collatzStep^[j] x) := ⟨i,g⟩
  refine ⟨_,⟨Nat.find_spec t,Nat.find t,rfl,fun _ e => Nat.find_min t e⟩,i-Nat.find t,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.find_min' t g)]

lemma moss_shift (q : CragRows A (collatzStep^[i] x))
    (p : ∀ t < i, ¬ CragRows A (collatzStep^[t] x)) (u : d ≤ i) :
    MossHit A (collatzStep^[d] x) (collatzStep^[i] x) := by
  refine ⟨q,i-d,?_,?_⟩
  · rw [← Function.iterate_add_apply,Nat.sub_add_cancel u]
  intro t h
  rw [← Function.iterate_add_apply]
  exact p _ (by omega)

noncomputable def mossEntry (A : Finset ℕ) (x : ℕ) : ℕ :=
  if f : ∃ z, MossHit A x z then f.choose else 0

lemma moss_entry (p : MossHit A x z) : mossEntry A x = z := by
  have h : ∃ z, MossHit A x z := ⟨z,p⟩
  rw [mossEntry,dite_eq_left h]
  exact moss_unique h.choose_spec p

theorem moss_universe (A B : Finset ℕ) (d : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (d+2)*B.card + d*A.card ∧
    ∀ x z, MossHit A x z →
      (MossNear B d z ∨ ∃ b ∈ B, MossHit A b z) → z ∈ S := by
  let T : Set ℕ := {z | CragRows A z ∧ MossNear B d z}
  have bound (S : Finset ℕ) (h : ↑S ⊆ T) : S.card ≤ (d+1)*B.card+d*A.card :=
    moss_early (fun _ q => (h q).1) (fun _ q => (h q).2)
  have f : T.Finite := by
    by_contra g
    obtain ⟨S,h,m⟩ := Set.Infinite.exists_subset_card_eq g ((d+1)*B.card+d*A.card+1)
    have := bound S h
    omega
  refine ⟨f.toFinset ∪ B.image (mossEntry A),(card_union_le ..).trans ?_,?_⟩
  · have := bound f.toFinset (by simp)
    rw [Nat.succ_mul]
    have := card_image_le (s:=B) (f:=mossEntry A)
    omega
  intro x z p q
  rcases q with u|⟨b,h,e⟩
  · exact mem_union_left _ (f.mem_toFinset.mpr ⟨p.1,u⟩)
  exact mem_union_right _ (mem_image.mpr ⟨b,h,moss_entry e⟩)

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


lemma moss_split (p : MossHit A x z) (r : ∀ a ∈ A, ∃ i,
    firstOddLanding (cragH j-1) x = some (collatzStep^[i] x) ∧
    ∀ s t : ℕ, collatzStep^[s] x = collatzStep^[t] a → i < s) :
    MossNear (valeSeeds j) (40*j^2) z ∨ ∃ b ∈ valeSeeds j, MossHit A b z := by
  obtain ⟨q,t,rfl,w⟩ := p
  obtain ⟨a,u,d,h⟩ := q
  obtain ⟨i,l,v⟩ := r a u
  have b := v t d h.symm
  have f := (firstOddLanding_some_spec l).1
  have := crag_pos j
  obtain ⟨m,e,g⟩ := moss_seed (x:=collatzStep^[i] x) (j:=j) (by omega)
  rw [← Function.iterate_add_apply] at g
  rcases le_total (m+i) t with c|c
  · exact Or.inr ⟨_,g,moss_shift ⟨a,u,d,h⟩ w c⟩
  refine Or.inl ⟨m+i-t,by omega,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel c]
  exact g

/-- A list independent of the sample size, simultaneously for
any family of at most 524272^j ordinary reference paths. Outside
one exceptional set, every first contact belongs to the list. -/
theorem moss_table :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ A : Finset ℕ, A.card ≤ 524272^j →
      ∃ S : Finset ℕ, S.card ≤ 72000*j^2*524272^j ∧
        ∀ N ≥ cragH j, ∃ U : Finset ℕ, (U.card:ℝ) ≤ B/2^j*N ∧
          ∀ x ∈ Icc 1 N, x ∉ U → ∀ z, MossHit A x z → z ∈ S := by
  obtain ⟨B,h,f⟩ := crag_table
  refine ⟨B,h,?_⟩
  intro j u A l
  obtain ⟨S,m,g⟩ := moss_universe A (valeSeeds j) (40*j^2)
  refine ⟨S,m.trans ?_,?_⟩
  · have c : 40*j^2+2 ≤ 42*j^2 := by nlinarith
    refine (Nat.add_le_add (Nat.mul_le_mul c (vale_seeds j)) (Nat.mul_le_mul_left _ l)).trans ?_
    rw [← mul_assoc,← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  intro N v
  obtain ⟨U,w,q⟩ := f j N u v A l
  exact ⟨U,w,fun x a b z p => g x z p (moss_split p (fun y e => q x a b y e _ le_rfl))⟩

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


/-- The two paths have at least one common vertex lying
outside all k reference paths. -/
def HazelMiss (v : Fin k → ℕ) (x y : ℕ) : Prop :=
  ∃ z ∈ Common x y, ∀ i, ¬ reachesTarget z (v i)

/-- Among k+1 candidates, at most one contributes a point of
the fixed path x which is absent from all the others. -/
lemma hazel_nested (v : Fin (k+1) → ℕ) (x : ℕ) :
    (∑ i : Fin (k+1), if HazelMiss (fun j => v (i.succAbove j)) x (v i)
      then (1:ℕ) else 0) ≤ 1 := by
  rw [sum_boole,Nat.cast_id]
  apply card_le_one.mpr
  intro i hi r hr
  by_contra e
  obtain ⟨y,h,g⟩ := (mem_filter.mp hi).2
  obtain ⟨z,l,t⟩ := (mem_filter.mp hr).2
  rcases ordered_hits h.1 l.1 with a|a
  · obtain ⟨j,w⟩ := Fin.exists_succAbove_eq e
    exact t j (by dsimp only; rw [w]; exact follows h.2 a)
  obtain ⟨j,w⟩ := Fin.exists_succAbove_eq (Ne.symm e)
  exact g j (by dsimp only; rw [w]; exact follows l.2 a)

noncomputable def hazelCost {ι : Type} [Fintype ι] (f : ι → ℕ) (v : Fin k → ι) :=
  ∑ x, ∑ y, if HazelMiss (f ∘ v) (f x) (f y) then (1:ℕ) else 0

noncomputable def hazelSlot {ι : Type} [Fintype ι] (f : ι → ℕ)
    (v : Fin (k+1) → ι) (i : Fin (k+1)) :=
  ∑ x, if HazelMiss (fun j => f (v (i.succAbove j))) (f x) (f (v i)) then (1:ℕ) else 0

lemma hazel_slots {ι : Type} [Fintype ι] (f : ι → ℕ) (v : Fin (k+1) → ι) :
    ∑ i, hazelSlot f v i ≤ Fintype.card ι := by
  unfold hazelSlot
  rw [sum_comm]
  exact (sum_le_sum (s:=univ) (fun x _ => hazel_nested (f ∘ v) (f x))).trans_eq (by simp)

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


lemma hazel_insert {ι : Type} [Fintype ι] (f : ι → ℕ) (i : Fin (k+1)) :
    ∑ v, hazelSlot f v i = ∑ u : Fin k → ι, hazelCost f u := by
  let e := Fin.insertNthEquiv (fun _ : Fin (k+1) => ι) i
  rw [← Equiv.sum_comp e (fun v => hazelSlot f v i),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro u _
  unfold hazelCost
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have g : e (y,u) i = y := Fin.insertNth_apply_same (α:=fun _ => ι) i y u
  have t : (fun j => f (e (y,u) (i.succAbove j))) = f ∘ u := by
    funext j
    exact congrArg f (Fin.insertNth_apply_succAbove (α:=fun _ => ι) i y u j)
  unfold hazelSlot
  rw [g,t]

lemma hazel_average {ι : Type} [Fintype ι] (f : ι → ℕ) (k : ℕ) :
    (∑ u : Fin k → ι, (k+1)*hazelCost f u) ≤
      ∑ _u : Fin k → ι, (Fintype.card ι)^2 := by
  have h := sum_le_sum (s:=univ) (fun v _ => hazel_slots (k:=k) f v)
  rw [sum_comm,sum_congr rfl (fun i _ => hazel_insert f i),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  rw [← mul_sum]
  refine h.trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,pow_succ,Nat.cast_id]
  ring

theorem hazel_pick {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℕ) (k : ℕ) :
    ∃ v : Fin k → ι, (k+1)*hazelCost f v ≤ (Fintype.card ι)^2 := by
  obtain ⟨v,_,h⟩ := exists_le_of_sum_le univ_nonempty (hazel_average f k)
  exact ⟨v,h⟩

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


def HazelLost (A : Finset ℕ) (p : ℕ × ℕ) := ∃ z ∈ Common p.1 p.2, ¬ CragRows A z

lemma hazel_count (S : Finset ℕ) (v : Fin k → ↥S) :
    let A := univ.image (fun i => (v i : ℕ))
    ((S ×ˢ S).filter (HazelLost A)).card = hazelCost (fun x : ↥S => (x:ℕ)) v := by
  intro A
  rw [← Nat.cast_id ((S ×ˢ S).filter (HazelLost A)).card,← sum_boole,sum_product]
  unfold hazelCost
  rw [sum_coe_sort S (fun x => ∑ y : ↥S,
    if HazelMiss ((fun z : ↥S => (z:ℕ)) ∘ v) x (y:ℕ) then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro x _
  rw [sum_coe_sort S (fun y =>
    if HazelMiss ((fun z : ↥S => (z:ℕ)) ∘ v) x y then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro y _
  exact if_congr (by simp [HazelLost,HazelMiss,CragRows,A]) rfl rfl

/-- Deterministic reference paths capture the entire common set for
all but 1/(k+1) of pairs. No assumptions on the orbits. -/
theorem hazel_sample (S : Finset ℕ) (k : ℕ) :
    ∃ A : Finset ℕ, A ⊆ S ∧ A.card ≤ k ∧
      (k+1)*((S ×ˢ S).filter (HazelLost A)).card ≤ S.card^2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; exact ⟨∅,by simp⟩
  let _ : Nonempty ↥S := ⟨⟨h.choose,h.choose_spec⟩⟩
  obtain ⟨v,p⟩ := hazel_pick (fun x : ↥S => (x:ℕ)) k
  let A := univ.image (fun i => (v i : ℕ))
  refine ⟨A,?_,card_image_le.trans (by simp),?_⟩
  · intro x l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact (v i).property
  rw [hazel_count S v]
  simpa only [Fintype.card_coe] using p

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


def HazelAbsent (S : Finset ℕ) (s : Set ℕ) := s.Nonempty ∧ s ∉ commonRows S

lemma hazel_rows (q : ¬ HazelLost A (x,y))
    (p : ∀ z, MossHit A x z → z ∈ S) (r : ∀ z, MossHit A y z → z ∈ S) :
    ¬ HazelAbsent S (Common x y) := by
  rintro ⟨⟨z,h⟩,w⟩
  have g : CragRows A z := by by_contra v;exact q ⟨z,h,v⟩
  obtain ⟨a,u,_⟩ := moss_first g h.1
  obtain ⟨b,v,_⟩ := moss_first g h.2
  have e : Common x y = Common a b := by
    ext t
    constructor
    · intro l
      have f : CragRows A t := by by_contra k; exact q ⟨t,l,k⟩
      obtain ⟨a',u',i⟩ := moss_first f l.1
      obtain ⟨b',v',j⟩ := moss_first f l.2
      rw [moss_unique u u',moss_unique v v']
      exact ⟨i,j⟩
    intro l
    obtain ⟨i,s,_⟩ := u.2
    obtain ⟨j,t,_⟩ := v.2
    exact ⟨follows ⟨i,s⟩ l.1,follows ⟨j,t⟩ l.2⟩
  apply w
  rw [e]
  exact row_member (p a u) (r b v)

lemma hazel_loss (N : ℕ) (j : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ 524272^j ∧
      ∃ V : Finset (ℕ × ℕ), (V.card:ℝ) ≤ 1/2^j*(N:ℝ)^2 ∧
        ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ V → ¬ HazelLost A (x,y) := by
  let L := Icc 1 N
  obtain ⟨A,_,p,r⟩ := hazel_sample L (2^j)
  let V := (L ×ˢ L).filter (HazelLost A)
  refine ⟨A,p.trans (Nat.pow_le_pow_left (by decide) j),V,?_,
    fun _ x _ y w q => w (mem_filter.mpr ⟨mem_product.mpr ⟨x,y⟩,q⟩)⟩
  have a : L.card = N := by simp [L]
  have e : 2^j*V.card ≤ N^2 := by rw [a] at r; exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) r
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast e

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


lemma hazel_cover {V : Finset (ℕ × ℕ)} {U : Finset ℕ}
    (c : (V.card:ℝ) ≤ 1/2^j*(N:ℝ)^2) (d : (U.card:ℝ) ≤ B/2^j*N)
    (w : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ V → ¬ HazelLost A (x,y))
    (p : ∀ x ∈ Icc 1 N, x ∉ U → ∀ z, MossHit A x z → z ∈ S)
    (b : 0 < B) :
    observation N (HazelAbsent S) ≤ (1+2*B)/2^j := by
  let L := Icc 1 N
  let E := V ∪ (U ×ˢ L) ∪ (L ×ˢ U)
  have f : E.card ≤ V.card+U.card*N+N*U.card := by
    refine (card_union_le ..).trans ?_
    have h := card_union_le V (U ×ˢ L)
    have a : L.card = N := by simp [L]
    rw [card_product,a] at h ⊢
    exact Nat.add_le_add_right h _
  have g : (E.card:ℝ) ≤ (1+2*B)/2^j*(N:ℝ)^2 := by
    calc
      _ ≤ (V.card:ℝ)+U.card*(N:ℝ)+N*(U.card:ℝ) := by exact_mod_cast f
      _ ≤ 1/2^j*(N:ℝ)^2+B/2^j*N*N+N*(B/2^j*N) :=
        add_le_add (add_le_add c (mul_le_mul_of_nonneg_right d (by positivity)))
          (mul_le_mul_of_nonneg_left d (by positivity))
      _ = _ := by ring
  have zero : pairFraction (fun _ _ => False) N = 0 := by
    simp [pairFraction,positiveStartsFraction]
  unfold observation
  rw [← sub_zero (pairFraction _ N),← zero]
  refine (le_abs_self _).trans (pair_error (by positivity) g ?_)
  intro x hx y hy r
  have t := not_or.mp (mt mem_union.mpr r)
  have u := not_or.mp (mt mem_union.mpr t.1)
  exact iff_false_intro (hazel_rows (w x hx y hy u.1)
    (p x hx (fun h => u.2 (mem_product.mpr ⟨h,hy⟩)))
    (p y hy (fun h => t.2 (mem_product.mpr ⟨hx,h⟩))))

/-- With no restrictions on where the paths meet, at most
144000*j^2*524272^j nonempty common sets carry the mass
apart from O(2^(-j)). The empirical list may depend on N. -/
theorem hazel_finite :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j → ∀ N ≥ cragH j,
      ∃ S : Finset ℕ, S.card ≤ 72000*j^2*524272^j ∧
        observation N (HazelAbsent S) ≤ B/2^j := by
  obtain ⟨B,h,g⟩ := moss_table
  refine ⟨1+2*B,by positivity,?_⟩
  intro j u N l
  obtain ⟨A,m,V,c,w⟩ := hazel_loss N j
  obtain ⟨S,f,r⟩ := g j u A m
  obtain ⟨U,d,p⟩ := r N l
  exact ⟨S,f,hazel_cover c d w p h⟩

end CollatzConjecture.Ceiling.FirstContactSampling

namespace CollatzConjecture.Ceiling.FirstContactSampling
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitTwentieth CommonOrbitPower OrdinaryArrowSparsity SparseNonperiodicCover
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


/-- The uniformity over *all* common-set predicates in CommonLaw
allows choosing a list on one very large sample after fixing j. -/
theorem hazel_limit {μ : (Set ℕ → Prop) → ℝ} (p : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, 1 ≤ j →
      ∃ S : Finset ℕ, S.card ≤ 72000*j^2*524272^j ∧
        (commonRows S).card ≤ 144000*j^2*524272^j ∧ μ (HazelAbsent S) ≤ B/2^j := by
  obtain ⟨B,h,g⟩ := hazel_finite
  refine ⟨B+1,by positivity,?_⟩
  intro j u
  obtain ⟨M,q⟩ := p (1/2^j) (by positivity)
  let N := max (cragH j) M
  obtain ⟨S,m,f⟩ := g j u N (le_max_left ..)
  have a := (abs_le.mp (q N (le_max_right ..) (HazelAbsent S))).1
  refine ⟨S,m,(commonRows_size S).trans ?_,?_⟩
  · exact (Nat.mul_le_mul_left 2 m).trans_eq (by ring)
  rw [add_div]
  linarith

end CollatzConjecture.Ceiling.FirstContactSampling
