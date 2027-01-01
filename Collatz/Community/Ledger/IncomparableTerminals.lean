import Collatz.Community.Ledger.CentralCommonOrbit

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
# Covering many ordinary histories and reading their common sets

Finite lemmas for n-50d7bd6e26 and n-e30b888957. In particular
barras_loss is Plasma AI L14061, Meetings with prescribed visitors,
(6), written for an arbitrary deterministic map of naturals. See
https://github.com/plasma-ai/collatz/blob/71b53079bf1e9524b1e8b6272414136e5109a76c/wiki/theory/g2_divergence/L14061_residue_coverage_in_height_intervals/_proof.md#meetings-with-prescribed-visitors
for the earlier two-entropy and list argument (5)-(7).
Matthew Hart spotted that antecedent and supplied the improved
ordinary-to-shortcut projection and long-comparison restriction
in the general thread, message 51d929e3e97a40c2a7a10dbbbdbd5a6a.

* barras_optimal. On any finite set the smallest orbit cover and a
  largest incomparable subset can use exactly the same origins.
* barras_common, barras_read. Incomparable terminals let us erase
  arbitrary earlier histories, simultaneously at all deadlines.
* barras_hart, barras_pack, barras_late. Pass to the shortcut orbits
  by advancing once. A common later image bounds the original set
  with twice its size plus a fee for each covering orbit.
* barras_mass. A bound for the weighted price of any list using
  the mass outside the retained set just once.
* barras_sparse, barras_dense. The two finite subsample estimates.

Uses the common sets, clocks and prefixes in the community ledger.
No entropy rate, limit, or signed upper bound is assumed or proved.
-/

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

/-- S lies on the union of the forward orbits from A. -/
def BarrasCover (φ : ℕ → ℕ) (A S : Finset ℕ) :=
  ∀ y ∈ S, ∃ x ∈ A, ∃ i : ℕ, φ^[i] x = y

noncomputable def barrasFront (φ : ℕ → ℕ) (A : Finset ℕ) (t : ℕ) :=
  A.biUnion fun x => (range t).image fun i => φ^[i] x

lemma barras_mem : y ∈ barrasFront φ A t ↔ ∃ x ∈ A, ∃ i < t, φ^[i] x = y := by
  simp only [barrasFront,mem_biUnion,mem_image,mem_range]

lemma barras_card (φ : ℕ → ℕ) (A : Finset ℕ) (t : ℕ) :
    (barrasFront φ A t).card ≤ t*A.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x ∈ A, t := sum_le_sum fun x _ =>
      card_image_le.trans (card_range t).le
    _ = _ := by simp [Nat.mul_comm]

lemma barras_finite (h : BarrasCover φ A S) :
    ∃ t, S ⊆ barrasFront φ A t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,empty_subset _⟩
  | @insert y S _ ih =>
    obtain ⟨t,v⟩ := ih (fun z hz => h z (mem_insert_of_mem hz))
    obtain ⟨x,g,i,rfl⟩ := h y (mem_insert_self ..)
    refine ⟨t+i+1, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl|u
    · exact barras_mem.mpr ⟨x,g,i,by omega,rfl⟩
    obtain ⟨a,b,j,l,rfl⟩ := barras_mem.mp (v u)
    exact barras_mem.mpr ⟨a,b,j,by omega,rfl⟩

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

lemma barras_shift (φ : ℕ → ℕ) (A : Finset ℕ) (t n : ℕ) :
    barrasFront φ A t ⊆ barrasFront φ A n ∪ (barrasFront φ A t).image (φ^[n]) := by
  intro y v
  obtain ⟨x,g,i,r,rfl⟩ := barras_mem.mp v
  by_cases b : i < n
  · exact mem_union_left _ (barras_mem.mpr ⟨x,g,i,b,rfl⟩)
  refine mem_union_right _ (mem_image.mpr
    ⟨φ^[i-n] x,barras_mem.mpr ⟨x,g,i-n,by omega,rfl⟩,?_⟩)
  rw [← Function.iterate_add_apply,Nat.add_sub_of_le (le_of_not_gt b)]

/-- The loss for any subfamily is bounded by the loss for a full
finite union of prefixes covering it. No injectivity assumption. -/
theorem barras_loss (h : BarrasCover φ A S) (n : ℕ) :
    S.card ≤ (S.image (φ^[n])).card + n*A.card := by
  obtain ⟨t,v⟩ := barras_finite h
  let L := barrasFront φ A t
  have u : L.image (φ^[n]) ⊆ S.image (φ^[n]) ∪ (L \ S).image (φ^[n]) := by
    intro y q
    obtain ⟨z,g,rfl⟩ := mem_image.mp q
    by_cases b : z ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ b)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨g,b⟩))
  have a : L.card ≤ n*A.card+(L.image (φ^[n])).card :=
    (card_le_card (barras_shift φ A t n)).trans <|
      (card_union_le ..).trans (Nat.add_le_add_right (barras_card ..) _)
  have c : (L.image (φ^[n])).card ≤ (S.image (φ^[n])).card + (L.card-S.card) :=
    (card_le_card u).trans <| (card_union_le ..).trans
      (Nat.add_le_add_left (card_image_le.trans (card_sdiff_of_subset v).le) _)
  have w : S.card ≤ L.card := card_le_card v
  omega

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

/-- If all paths reach G at dates in [d,D], synchronizing them
needs only D-d+1 translates of G, including when G meets cycles. -/
theorem barras_window (h : BarrasCover φ A S) (d D : ℕ)
    (u : ∀ x ∈ S, ∃ t, d ≤ t ∧ t ≤ D ∧ φ^[t] x ∈ G) :
    S.card ≤ (D-d+1)*G.card + D*A.card := by
  have v : S.image (φ^[D]) ⊆ barrasFront φ G (D-d+1) := by
    intro y r
    obtain ⟨x,g,rfl⟩ := mem_image.mp r
    obtain ⟨t,a,b,c⟩ := u x g
    refine barras_mem.mpr ⟨_,c,D-t,by omega,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel b]
  exact (barras_loss h D).trans
    (Nat.add_le_add_right ((card_le_card v).trans (barras_card ..)) _)

/-- The charge for the final set is paid once, even when many
ordinary forward orbits overlap. -/
theorem barras_shortcut (h : BarrasCover collatzStep A S) (n : ℕ)
    (u : ∀ x ∈ S, T^[n] x ∈ G) :
    S.card ≤ (n+1)*G.card + 2*n*A.card := by
  have v : 2*n-n = n := by omega
  refine (barras_window h n (2*n) (G:=G) ?_).trans (by rw [v])
  intro x r
  exact ⟨n+NeighbourSlopeWalk.odds n x,Nat.le_add_right _ _,by have := odds_le n x; omega,by
    rw [actual_time]
    exact u x r⟩

theorem barras_image (h : BarrasCover collatzStep A S) (n : ℕ) :
    S.card ≤ (n+1)*(S.image (T^[n])).card + 2*n*A.card :=
  barras_shortcut h n fun _ r => mem_image_of_mem _ r

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

/-- Distinct members never lie on the same forward orbit. May
still meet later. -/
def BarrasFree (φ : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℕ, φ^[t] x = y → x = y

lemma barras_erase (h : BarrasCover φ A S) (p : x ∈ A)
    (b : x ≠ y) (t : ℕ) (g : φ^[t] x = y) :
    BarrasCover φ (A.erase y) S := by
  intro z q
  obtain ⟨u,i,j,rfl⟩ := h z q
  by_cases r : u = y
  · subst u
    exact ⟨x,mem_erase.mpr ⟨b,p⟩,j+t,by rw [Function.iterate_add_apply,g]⟩
  exact ⟨u,mem_erase.mpr ⟨r,i⟩,j,rfl⟩

theorem barras_free (φ : ℕ → ℕ) (S : Finset ℕ) :
    ∃ A ⊆ S, BarrasCover φ A S ∧ BarrasFree φ A := by
  let L := S.powerset.filter fun A => BarrasCover φ A S
  have v : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),
    fun y g => ⟨y,g,0,rfl⟩⟩
  obtain ⟨A,u,b⟩ := exists_min_image L Finset.card ⟨S,v⟩
  obtain ⟨a,r⟩ := mem_filter.mp u
  have w := mem_powerset.mp a
  refine ⟨A,w,r,?_⟩
  intro x i y j t h
  by_contra q
  have e : A.erase y ∈ L := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset ..) w),barras_erase r i q t h⟩
  exact (card_erase_lt_of_mem j).not_ge (b _ e)

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

lemma barras_along (h : BarrasFree φ S) (p : x ∈ S) (q : y ∈ S)
    (u : φ^[i] z = x) (v : φ^[j] z = y) (l : i ≤ j) :
    x = y := by
  refine h _ p _ q (j-i) ?_
  rw [← u,← Function.iterate_add_apply,Nat.sub_add_cancel l,v]

/-- Every cover needs a different orbit for each free member,
including when the origins are not drawn from S. -/
theorem barras_dual (h : BarrasFree φ G) (v : G ⊆ S)
    (r : BarrasCover φ A S) : G.card ≤ A.card := by
  have g : ∀ y : ℕ, ∃ x : ℕ, y ∈ G → x ∈ A ∧ ∃ i : ℕ, φ^[i] x = y := by
    intro y
    by_cases q : y ∈ G
    · obtain ⟨x,a,b⟩ := r _ (v q)
      exact ⟨x,fun _ => ⟨a,b⟩⟩
    exact ⟨0,fun c => (q c).elim⟩
  choose f hf using g
  refine card_le_card_of_injOn f (fun y p => (hf y p).1) ?_
  intro x p y q e
  obtain ⟨i,u⟩ := (hf x p).2
  obtain ⟨j,w⟩ := (hf y q).2
  rw [e] at u
  rcases le_total i j with l|l
  · exact barras_along h p q u w l
  exact (barras_along h q p w u l).symm

/-- An optimal cover inside S and a largest free family are the
very same set. -/
theorem barras_optimal (φ : ℕ → ℕ) (S : Finset ℕ) :
    ∃ A ⊆ S, BarrasCover φ A S ∧ BarrasFree φ A ∧
      (∀ B, BarrasCover φ B S → A.card ≤ B.card) ∧
      (∀ G ⊆ S, BarrasFree φ G → G.card ≤ A.card) := by
  obtain ⟨A,u,v,b⟩ := barras_free φ S
  exact ⟨A,u,v,b,fun _ r => barras_dual b u r,
    fun _ g h => barras_dual h g v⟩

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

def BarrasApart (u v : ℕ) :=
  ¬ reachesTarget u v ∧ ¬ reachesTarget v u

lemma barras_apart (h : BarrasFree collatzStep S)
    (p : u ∈ S) (q : v ∈ S) (r : u ≠ v) : BarrasApart u v := by
  constructor
  · rintro ⟨i,e⟩
    exact r (h v q u p i e).symm
  rintro ⟨i,e⟩
  exact r (h u p v q i e)

lemma BarrasApart.symm (h : BarrasApart u v) : BarrasApart v u := ⟨h.2,h.1⟩

lemma barras_reach (g : collatzStep^[i] x = z)
    (f : collatzStep^[a] x = u) (l : i ≤ a) : reachesTarget u z :=
  ⟨a-i,by rw [← g,← Function.iterate_add_apply,Nat.sub_add_cancel l,f]⟩

lemma barras_after (h : BarrasApart u v) (f : collatzStep^[a] x = u)
    (g : collatzStep^[b] y = v) (p : collatzStep^[i] x = z)
    (q : collatzStep^[j] y = z) : a ≤ i := by
  by_contra! r
  have c := barras_reach p f r.le
  rcases le_total b j with w|w
  · exact h.1 (follows (barras_reach g q w) c)
  obtain ⟨k,d⟩ := c
  obtain ⟨m,e⟩ := barras_reach q g w
  rcases le_total k m with l|l
  · exact h.2 (barras_reach d e l)
  exact h.1 (barras_reach e d l)

/-- Full intersection, with the original start included. -/
theorem barras_common (h : BarrasApart u v) (f : collatzStep^[a] x = u)
    (g : collatzStep^[b] y = v) :
    Common x y = Common u v := by
  ext z
  constructor
  · rintro ⟨⟨i,p⟩,j,q⟩
    exact ⟨barras_reach f p (barras_after h f g p q),
      barras_reach g q (barras_after h.symm g f q p)⟩
  rintro ⟨m,n⟩
  exact ⟨follows ⟨a,f⟩ m,follows ⟨b,g⟩ n⟩

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

lemma barras_rest (p : collatzStep^[i] x = z) (u : i < t)
    (f : collatzStep^[a] x = y) (l : a ≤ i) :
    z ∈ prefixSet (t-a) y :=
  trace_mem.mpr ⟨i-a,by omega,by
    rw [← f,← Function.iterate_add_apply,Nat.sub_add_cancel l,p]⟩

lemma barras_add (p : z ∈ prefixSet (t-a) y) (f : collatzStep^[a] x = y) :
    z ∈ prefixSet t x := by
  obtain ⟨i,j,k⟩ := trace_mem.mp p
  exact trace_mem.mpr ⟨i+a,by omega,by rw [Function.iterate_add_apply,f,k]⟩

/-- prefixSet uses the half-open clock [0,t), so t-a=0 is the
empty observation, even when the deadline precedes the cut. -/
theorem barras_read (h : BarrasApart u v) (f : collatzStep^[a] x = u)
    (g : collatzStep^[b] y = v) (s t : ℕ) :
    prefixSet s x ∩ prefixSet t y =
      prefixSet (s-a) u ∩ prefixSet (t-b) v := by
  ext z
  rw [mem_inter,mem_inter]
  constructor
  · rintro ⟨w,r⟩
    obtain ⟨i,c,p⟩ := trace_mem.mp w
    obtain ⟨j,d,q⟩ := trace_mem.mp r
    exact ⟨barras_rest p c f (barras_after h f g p q),
      barras_rest q d g (barras_after h.symm g f q p)⟩
  rintro ⟨c,d⟩
  exact ⟨barras_add c f,barras_add d g⟩

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

lemma barras_step (x : ℕ) :
    T (collatzStep x) = T x ∨ T (collatzStep x) = T (T x) := by
  by_cases h : Even x
  · right
    rw [show collatzStep x = T x by simp [T,collatzStep,h]]
  left
  rw [collatzStep,ite_eq_right h,← T_odd (Nat.not_even_iff_odd.mp h),T_even]

lemma barras_bridge (x i : ℕ) :
    ∃ t : ℕ, T^[t] x = T (collatzStep^[i] x) := by
  induction i with
  | zero => exact ⟨1,rfl⟩
  | succ i ih =>
    obtain ⟨t,r⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases barras_step (collatzStep^[i] x) with e|e
    · exact ⟨t,r.trans e.symm⟩
    exact ⟨t+1,by rw [Function.iterate_succ_apply',r,e]⟩

theorem barras_project (h : BarrasCover collatzStep A S) :
    BarrasCover T A (S.image T) := by
  intro y u
  obtain ⟨z,v,rfl⟩ := mem_image.mp u
  obtain ⟨x,g,i,rfl⟩ := h _ v
  exact ⟨x,g,barras_bridge x i⟩

lemma barras_double (S : Finset ℕ) : S.card ≤ 2*(S.image T).card := by
  have v : S ⊆ (S.image T).image (fun y => 2*y) ∪
      (S.image T).image (fun y => (2*y-1)/3) := by
    intro x g
    have q : x = 2*T x ∨ (T x % 3 = 2 ∧ x = (2*T x-1)/3) :=
      shortcutStep_eq_iff_parents.mp rfl
    rcases q with r|⟨_,r⟩
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_image_of_mem T g,r.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_image_of_mem T g,r.symm⟩)
  rw [two_mul]
  exact (card_le_card v).trans <|
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

/-- Hart's improvement via the shortcut orbits of the same origins.
For positive lookahead the coefficient on the image size is two. -/
theorem barras_hart (h : BarrasCover collatzStep A S) (n : ℕ) :
    S.card ≤ 2*((S.image (T^[n+1])).card + n*A.card) := by
  have v := barras_loss (barras_project h) n
  have w : (S.image T).image (T^[n]) = S.image (T^[n+1]) := by
    rw [image_image,Function.iterate_succ]
  rw [w] at v
  exact (barras_double S).trans (Nat.mul_le_mul_left 2 v)

/-- Exact lower bound for disjoint histories using only the number
of terminals and of their future shortcut images. -/
theorem barras_pack (S : Finset ℕ) (n : ℕ) :
    ∃ A ⊆ S, BarrasFree collatzStep A ∧ BarrasCover collatzStep A S ∧
      S.card ≤ 2*((S.image (T^[n+1])).card + n*A.card) := by
  obtain ⟨A,u,v,b⟩ := barras_free collatzStep S
  exact ⟨A,u,b,v,barras_hart v n⟩

/-- All terminal pairs comparable at an ordinary lag of at least
2(n+1) end on one of the orbits of the final sites. -/
lemma barras_long (p : u ∈ S) (g : collatzStep^[i] u = v)
    (l : 2*(n+1) ≤ i) :
    ∃ y ∈ S.image (T^[n+1]), reachesTarget v y := by
  have q := odds_le (n+1) u
  exact ⟨_,mem_image_of_mem _ p,barras_reach (actual_time u (n+1)) g (by omega)⟩

noncomputable def barrasLate (S : Finset ℕ) (n : ℕ) :=
  S.filter fun v => ∃ u ∈ S, ∃ i : ℕ, 2*(n+1) ≤ i ∧ collatzStep^[i] u = v

theorem barras_late (S : Finset ℕ) (n : ℕ) :
    (barrasLate S n).card ≤ 2*((S.image (T^[n+1])).card +
      n*(S.image (T^[n+1])).card) := by
  let G := S.image (T^[n+1])
  have v : BarrasCover collatzStep G (barrasLate S n) := by
    intro y h
    obtain ⟨_,u,p,i,l,g⟩ := mem_filter.mp h
    exact barras_long p g l
  exact (barras_hart v n).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (card_le_card (image_mono _ (filter_subset ..))) _))

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

noncomputable def barrasOn (A S : Finset ℕ) :=
  S.filter fun y => ∃ x ∈ A, reachesTarget y x

/-- An orbit list pays the exceptional mass once. This is a finite
inequality for any retained support and any weights. -/
theorem barras_mass {L : Finset ℕ} (n : ℕ) (u : 0 ≤ ρ)
    (b : S ⊆ L) (g : ∀ x ∈ L, 0 ≤ w x) (q : ∀ x ∈ S, w x ≤ ρ)
    (v : ∀ x ∈ S, T^[n+1] x ∈ G) (A : Finset ℕ) :
    ∑ y ∈ barrasOn A L, w y ≤
      ∑ y ∈ L \ S, w y + 2*((G.card:ℝ)+n*(A.card:ℝ))*ρ := by
  let R := barrasOn A S
  have a : BarrasCover collatzStep A R := fun _ h => (mem_filter.mp h).2
  have d : R ⊆ S := filter_subset ..
  have r : R.image (T^[n+1]) ⊆ G := by
    intro y h
    obtain ⟨z,l,rfl⟩ := mem_image.mp h
    exact v z (d l)
  have f : R.card ≤ 2*(G.card+n*A.card) := (barras_hart a n).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card r) _))
  have p : ∑ y ∈ R, w y ≤ 2*((G.card:ℝ)+n*(A.card:ℝ))*ρ := by
    calc
      _ ≤ ∑ _y ∈ R, ρ := sum_le_sum fun y h => q y (d h)
      _ = (R.card:ℝ)*ρ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast f) u
  have h : barrasOn A L ⊆ (L \ S) ∪ R := by
    intro y z
    obtain ⟨i,j⟩ := mem_filter.mp z
    by_cases c : y ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨c,j⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,c⟩)
  have l : Disjoint (L \ S) R := disjoint_left.mpr fun _ e c =>
    (mem_sdiff.mp e).2 (d c)
  have k : (L \ S) ∪ R ⊆ L := union_subset sdiff_subset (Subset.trans d b)
  refine (sum_le_sum_of_subset_of_nonneg h (fun y z _ => g y (k z))).trans ?_
  rw [sum_union l]
  exact add_le_add le_rfl p

end CollatzConjecture.Ceiling.IncomparableTerminals

namespace CollatzConjecture.Ceiling.IncomparableTerminals
open Finset Filter Topology InvariantDensity TaoDensity CentralCommonOrbit RayAccounting NeighbourSlopeWalk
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

variable {φ : ℕ → ℕ}

/-- The indices in I can represent repeated observations. -/
def BarrasIndependent (Y : ℕ → ℕ) (I : Finset ℕ) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → BarrasApart (Y i) (Y j)

noncomputable def barrasConflicts (Y : ℕ → ℕ) (I : Finset ℕ) (i : ℕ) :=
  I.filter fun j => i ≠ j ∧ reachesTarget (Y j) (Y i)

/-- Keep an incomparable subsample by deleting the targets of
conflicts. The cost counts ordered pairs. -/
theorem barras_sparse (Y : ℕ → ℕ) (I : Finset ℕ) :
    ∃ J ⊆ I, BarrasIndependent Y J ∧
      I.card ≤ J.card + ∑ i ∈ I, (barrasConflicts Y I i).card := by
  let L := I.biUnion (barrasConflicts Y I)
  have f : L ⊆ I := by
    intro x g
    obtain ⟨_,_,u⟩ := mem_biUnion.mp g
    exact (mem_filter.mp u).1
  have a : ∀ i ∈ I \ L, ∀ j ∈ I \ L, i ≠ j → ¬ reachesTarget (Y j) (Y i) := by
    intro i p j q r e
    exact (mem_sdiff.mp q).2 (mem_biUnion.mpr
      ⟨i,(mem_sdiff.mp p).1,mem_filter.mpr ⟨(mem_sdiff.mp q).1,r,e⟩⟩)
  refine ⟨I \ L,sdiff_subset,
    fun i p j q r => ⟨a j q i p r.symm,a i p j q r⟩,?_⟩
  refine le_trans ?_ (Nat.add_le_add_left (show L.card ≤ _ from card_biUnion_le) _)
  rw [card_sdiff_of_subset f,Nat.sub_add_cancel (card_le_card f)]

/-- Conversely no incomparable subsample can include two copies of
one retained endpoint. -/
theorem barras_dense {I : Finset ℕ} {Y : ℕ → ℕ}
    (b : BarrasIndependent Y I) (S : Finset ℕ) :
    I.card ≤ S.card + (I.filter fun i => Y i ∉ S).card := by
  have u : (I.filter fun i => Y i ∈ S).card ≤ S.card := by
    refine card_le_card_of_injOn Y (fun _ q => (mem_filter.mp q).2) ?_
    intro i p j q e
    by_contra v
    exact (b i (mem_filter.mp p).1 j (mem_filter.mp q).1 v).2 ⟨0,e⟩
  exact le_trans (card_filter_add_card_filter_not (s:=I)
    (fun i => Y i ∈ S)).ge (Nat.add_le_add_right u _)

end CollatzConjecture.Ceiling.IncomparableTerminals
