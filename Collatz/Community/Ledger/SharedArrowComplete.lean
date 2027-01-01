import Collatz.Community.Ledger.SharedArrowGates
import Collatz.Community.Ledger.SharedArrowExits
import Collatz.Community.Ledger.SparseNonperiodicCover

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
# A finite inverse bound for the complete recorded table

Use n ordinary arrows per start on [N,2*N), stopping at 8.
A failure to reach 8 in the table has one of three forms.
* A first missing source other than 8.
* A last nonperiodic entrance to a recorded cycle.
* The start is itself periodic and the entire cycle is recorded.

The first two give disjoint columns. basaltSquare sums their squared
counts. Add a singleton for each unassigned failure to get basaltPrice.
The tests need inspect only the actual source set, with lag at most
its cardinality. Both prices are executable.

Write U = N - onyxScan N n, H = 2^(20*j). For 3H <= 2N <= 5*2^n
and 33*j <= n, uniformly for large j,
  [U/N - B/2^j]_+^2 <= 2^(19*j) basaltSquare/N^2.
Use SharedArrowExits at the open ends and SparseNonperiodicCover
for paths wholly in the table. The sparse lists are proof devices.
Neither the payoffs nor the stated tests require constructing them.
See basalt_inverse, basalt_bare and basalt_upper.
-/

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

/-- A path that never again needs an unrecorded arrow. -/
def BasaltClosed (S : Finset ℕ) (x : ℕ) := ∀ i : ℕ, collatzStep^[i] x ∈ S

lemma basalt_forward (u : BasaltClosed S x) (q : reachesTarget y x) : BasaltClosed S y := by
  obtain ⟨i,rfl⟩ := q
  exact fun k => by rw [← Function.iterate_add_apply];exact u _

lemma basalt_loop (u : BasaltClosed S x) :
    ∃ i j : ℕ, i < j ∧ j ≤ S.card ∧ collatzStep^[j] x = collatzStep^[i] x := by
  have b : S.card < (range (S.card+1)).card := by simp
  obtain ⟨i,a,j,d,h,f⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => collatzStep^[i] x) b (fun i _ => u i)
  rcases h.lt_or_gt with t|t
  · exact ⟨i,j,t,Nat.le_of_lt_succ (mem_range.mp d),f.symm⟩
  exact ⟨j,i,t,Nat.le_of_lt_succ (mem_range.mp a),f⟩

lemma basalt_after (u : BasaltClosed S x) :
    ∃ i : ℕ, Cyclic (collatzStep^[i] x) := by
  obtain ⟨i,j,g,_,v⟩ := basalt_loop u
  exact ⟨i,j-i,by omega,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel g.le,v]⟩

lemma basalt_lag (u : BasaltClosed S x) (p : Cyclic x) :
    ∃ k < S.card, collatzStep^[k+1] x = x := by
  obtain ⟨i,j,g,b,v⟩ := basalt_loop u
  refine ⟨j-i-1,by omega,vale_unique (t:=i) (p.forward ⟨_,rfl⟩) p ?_⟩
  rw [← Function.iterate_add_apply,show i+(j-i-1+1)=j by omega,v]

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

/-- Test the recorded sources only. A period of length at most
the cardinality of the source set suffices. -/
def basaltDoors (S : Finset ℕ) :=
  S.filter fun a => a ≠ 8 ∧ ∃ k ∈ range S.card,
    collatzStep^[k+1] (collatzStep a) = collatzStep a ∧
    collatzStep^[k+1] a ≠ a ∧ ((range (k+2)).filter (fun i => collatzStep^[i] a ∉ S)) = ∅

lemma basalt_known (v : a ∈ basaltDoors S) : a ∈ garnetDoors S (S.sup id+S.card+1) := by
  obtain ⟨p,h,k,q,b,c,f⟩ := mem_filter.mp v
  have t : a ≤ S.sup id := le_sup (f:=id) p
  have g := mem_range.mp q
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),h,k,mem_range.mpr (by omega),b,c,f⟩

lemma basalt_door (v : a ∈ basaltDoors S) : Door a ∧ a ≠ 8 :=
  shown_spec (garnet_known (basalt_known v))

lemma basalt_mem (h : a ≠ 8) (u : BasaltClosed S a) (v : Door a) :
    a ∈ basaltDoors S := by
  obtain ⟨k,b,r⟩ := basalt_lag (basalt_forward u ⟨1,rfl⟩) v.2
  refine mem_filter.mpr ⟨u 0,h,k,mem_range.mpr b,r,fun t => v.1 ⟨k+1,by omega,t⟩,?_⟩
  apply eq_empty_of_forall_notMem
  intro i p
  exact (mem_filter.mp p).2 (u i)

lemma basalt_includes (v : a ∈ garnetDoors S M) : a ∈ basaltDoors S :=
  basalt_mem (shown_spec (garnet_known v)).2 (garnet_inside v)
    (shown_spec (garnet_known v)).1

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_open (p : ¬BasaltClosed S x) : ∃ z, RubyStop S x z := by
  unfold BasaltClosed at p
  push Not at p
  exact ⟨_,Nat.find_spec p,Nat.find p,rfl,
    fun j b => Classical.byContradiction fun t => Nat.find_min p b t⟩

lemma basalt_walk (p : BasaltClosed S x) (t : reachesTarget a x) : RubyWalk S x a :=
  ⟨t.choose,t.choose_spec,fun i _ => p i⟩

lemma basalt_eight (N n : ℕ) : 8 ∉ onyxSources N n := by
  intro p
  obtain ⟨_,_,i,_,e,v⟩ := (onyx_sources ..).mp p
  exact v i le_rfl e

lemma basalt_entry (u : BasaltClosed S x) (v : ¬Cyclic x) (h : 8 ∉ S) :
    ∃ a ∈ basaltDoors S, RubyWalk S x a := by
  have g := basalt_after u
  obtain ⟨i,f⟩ : ∃ i, Nat.find g = i+1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    intro z
    have d := Nat.find_spec g
    rw [z] at d
    exact v d
  let a := collatzStep^[i] x
  have b : ¬Cyclic a := Nat.find_min g (show i < Nat.find g by omega)
  have c := Nat.find_spec g
  rw [f,Function.iterate_succ_apply'] at c
  have p : reachesTarget a x := ⟨i,rfl⟩
  have d : a ≠ 8 := fun r => h (r ▸ u i)
  exact ⟨a,basalt_mem d (basalt_forward u p) ⟨b,c⟩,basalt_walk u p⟩

lemma basalt_unique (p : a ∈ basaltDoors S) (q : z ∈ basaltDoors S)
    (u : RubyWalk S x a) (v : RubyWalk S x z) : a = z :=
  door_unique (basalt_door p).1 (basalt_door q).1 u.reach v.reach

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

/-- Only the proof of sparsity uses this choice. The full sum over
all gates below is executable without computing a true orbit predicate. -/
noncomputable def basaltTag (S : Finset ℕ) (x : ℕ) :=
  if g : ∃ a ∈ basaltDoors S, RubyWalk S x a then g.choose else 0

noncomputable def basaltKeep (S : Finset ℕ) (j : ℕ) :=
  basaltDoors S ∩ (valeCover j).image (basaltTag S)

lemma basalt_size (S : Finset ℕ) (j : ℕ) : (basaltKeep S j).card ≤ (valeCover j).card :=
  (card_le_card inter_subset_right).trans card_image_le

lemma basalt_kept (p : BasaltClosed S x) (q : ValeLow j x) (h : 8 ∉ S) :
    ∃ a ∈ basaltKeep S j, RubyWalk S x a := by
  obtain ⟨y,u,v⟩ := vale_eligible q
  have g := basalt_entry (basalt_forward p v) (vale_clean u) h
  obtain ⟨c,b⟩ := g.choose_spec
  refine ⟨_,mem_inter.mpr ⟨c,mem_image.mpr ⟨y,u,?_⟩⟩,(basalt_walk p v).follow b⟩
  rw [basaltTag,dite_eq_left g]

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

/-- Keep EVERY observed terminal other than 8, including short
columns which may have no bearing on the limiting square. -/
def basaltBins (N n : ℕ) :=
  ((Ico N (2*N)).image (rubyEnd N n)).filter (fun z => z ≠ 8 ∧ z ∉ onyxSources N n)

def basaltShort (N n j : ℕ) := basaltBins N n ∩ (range 5 ∪ slateBins N n j)

def basaltCount (N n a : ℕ) :=
  ((Ico N (2*N)).filter (fun x => garnetHit (onyxSources N n) a x = a)).card

def basaltSquare (N n : ℕ) :=
  (∑ z ∈ basaltBins N n, rubyCount N n z ^ 2) +
    ∑ a ∈ basaltDoors (onyxSources N n), basaltCount N n a ^ 2

lemma basalt_count (N n a : ℕ) :
    ∑ x ∈ Ico N (2*N), flag (RubyWalk (onyxSources N n) x a) = (basaltCount N n a:ℝ) := by
  rw [basaltCount,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases p : RubyWalk (onyxSources N n) x a <;> simp [flag,garnet_visit,p]

lemma basalt_short (N n j : ℕ) :
    (basaltShort N n j).card ≤ 5+1700*524272^j :=
  (card_le_card inter_subset_right).trans ((card_union_le ..).trans
    (Nat.add_le_add (le_of_eq (card_range _)) (slate_size ..)))

lemma basalt_mark (p : RubyStop (onyxSources N n) x 8) : OnyxMark N n x := by
  obtain ⟨_,i,h,t⟩ := p
  rw [OnyxMark,topaz_accept]
  exact ⟨i,h,fun k v => (onyx_sources ..).mp (t k v)⟩

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

structure BasaltClock (N n j : ℕ) : Prop where
  large : 16 < N
  index : 1 ≤ j
  floor : 3*cragH j ≤ 2*N
  spread : 2*N ≤ 5*2^n
  depth : 33*j ≤ n

lemma basalt_spread (v : BasaltClock N n j) : 2*N ≤ cragH j*2^n :=
  v.spread.trans (Nat.mul_le_mul_right _ (le_trans (by decide : 5 ≤ 8) (beryl_eight v.index).le))

lemma basalt_stop (v : BasaltClock N n j) (u : x ∈ Ico N (2*N))
    (p : ¬ OnyxMark N n x) (q : ¬BerylAvoid N n j x) (f : RubyStop (onyxSources N n) x z) :
    rubyEnd N n x ∈ basaltShort N n j := by
  have t : rubyEnd N n x = z := ((ruby_stop ..).mp f).1
  have b : z ≠ 8 := fun d => p (basalt_mark (d ▸ f))
  have g : z ∈ (Ico N (2*N)).image (rubyEnd N n) := mem_image.mpr ⟨x,u,t⟩
  rw [t]
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨g,b,f.1⟩,mem_union.mpr ?_⟩
  rcases lt_or_ge z 5 with a|a
  · exact Or.inl (mem_range.mpr a)
  have e : 2*N ≤ z := by
    by_contra! h
    exact f.1 ((onyx_sources ..).mpr (onyx_halves a b h (v.spread.trans (Nat.mul_le_mul_right _ a))))
  right
  by_contra h
  have m : z ∈ rubyBins N n := mem_filter.mpr ⟨g,e,f.1⟩
  exact q (slate_omit v.large v.index (basalt_spread v) v.depth v.floor
    (by rw [t];exact mem_sdiff.mpr ⟨m,h⟩))

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_point (v : BasaltClock N n j) (u : x ∈ Ico N (2*N)) :
    flag (¬OnyxMark N n x) ≤ flag (BerylAvoid N n j x) + flag (¬ValeLow j x)
      + ((∑ z ∈ basaltShort N n j, flag (rubyEnd N n x = z)) +
        ∑ a ∈ basaltKeep (onyxSources N n) j, flag (RubyWalk (onyxSources N n) x a)) := by
  have b : 0 ≤ ∑ z ∈ basaltShort N n j, flag (rubyEnd N n x = z) :=
    sum_nonneg fun _ _ => (flag_bounds _).1
  have d : 0 ≤ ∑ a ∈ basaltKeep (onyxSources N n) j, flag (RubyWalk (onyxSources N n) x a) :=
    sum_nonneg fun _ _ => (flag_bounds _).1
  have t := (flag_bounds (BerylAvoid N n j x)).1
  have l := (flag_bounds (¬ValeLow j x)).1
  by_cases p : ¬ OnyxMark N n x
  · rw [flag_yes p]
    by_cases q : BerylAvoid N n j x
    · exact le_add_of_le_of_nonneg
        (le_add_of_le_of_nonneg (flag_yes q).ge l) (add_nonneg b d)
    by_cases r : ValeLow j x
    · refine le_add_of_nonneg_of_le (add_nonneg t l) ?_
      by_cases w : BasaltClosed (onyxSources N n) x
      · obtain ⟨a,g,f⟩ := basalt_kept w r (basalt_eight N n)
        refine le_add_of_nonneg_of_le b ?_
        exact (flag_yes f).ge.trans (single_le_sum
          (f:=fun a => flag (RubyWalk (onyxSources N n) x a)) (fun _ _ => (flag_bounds _).1) g)
      obtain ⟨z,f⟩ := basalt_open w
      refine le_add_of_le_of_nonneg ?_ d
      have g := basalt_stop v u p q f
      exact (flag_yes (rfl : rubyEnd N n x = rubyEnd N n x)).ge.trans (single_le_sum
        (f:=fun a => flag (rubyEnd N n x = a)) (fun _ _ => (flag_bounds _).1) g)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le t (flag_yes r).ge) (add_nonneg b d)
  rw [flag_no p]
  exact add_nonneg (add_nonneg t l) (add_nonneg b d)

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

noncomputable def basaltMass (N n j : ℕ) :=
  (∑ z ∈ basaltShort N n j, (rubyCount N n z:ℝ)) +
  ∑ a ∈ basaltKeep (onyxSources N n) j, (basaltCount N n a:ℝ)

lemma basalt_sum (v : BasaltClock N n j) :
    1-(onyxScan N n:ℝ)/N ≤ onyxMean N (BerylAvoid N n j)
      + onyxMean N (fun x => ¬ValeLow j x) + basaltMass N n j/N := by
  have g : 0 < N := lt_trans (by decide : 0 < 16) v.large
  rw [← lapis_miss g n]
  unfold onyxMean
  rw [← add_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have w := sum_le_sum fun x u => basalt_point v (x:=x) u
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_comm (t:=basaltShort N n j),
    sum_comm (t:=basaltKeep (onyxSources N n) j)] at w
  simp only [ruby_count,basalt_count] at w
  exact w

theorem basalt_mass :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ, BasaltClock N n j →
      max 0 (1-(onyxScan N n:ℝ)/N-B/2^j) ≤ basaltMass N n j/N := by
  obtain ⟨B,h,v⟩ := beryl_mass
  obtain ⟨C,c,w⟩ := vale_access
  refine ⟨B+2*C,by positivity,?_⟩
  filter_upwards [v] with j f N n q
  have g : 0 < N := lt_trans (by decide : 0 < 16) q.large
  have r := f N n q.large (basalt_spread q) q.depth
  have l := q.floor
  have z := (beryl_one g _).trans (mul_le_mul_of_nonneg_left
    (w j (2*N) q.index (by omega)) (by norm_num : (0:ℝ) ≤ 2))
  refine max_le (by unfold basaltMass;positivity) ?_
  rw [add_div,mul_div_assoc]
  linarith only [basalt_sum q,r,z]

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_rank : ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ,
    (((basaltShort N n j).card:ℝ) + ((basaltKeep (onyxSources N n) j).card:ℝ))
      ≤ (2:ℝ)^(19*j) := by
  have v := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (by norm_num : (0:ℝ) ≤ 524272/524288)
    (by norm_num : (524272:ℝ)/524288 < 1)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/301705 by norm_num))
  filter_upwards [v,eventually_ge_atTop 1] with j u h N n
  change (j:ℝ)^3*(524272/524288)^j < 1/301705 at u
  rw [div_pow,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)] at u
  have g : ((basaltKeep (onyxSources N n) j).card:ℝ) ≤ 300000*(j:ℝ)^3*524272^j :=
    by exact_mod_cast (basalt_size _ _).trans (vale_size j)
  have f : ((basaltShort N n j).card:ℝ) ≤ 5+1700*524272^j :=
    by exact_mod_cast basalt_short N n j
  have w := one_le_pow₀ (n:=3) (by exact_mod_cast h : (1:ℝ) ≤ j)
  have t := one_le_pow₀ (n:=j) (by norm_num : (1:ℝ) ≤ 524272)
  have y := mul_le_mul_of_nonneg_right w (show (0:ℝ) ≤ 524272^j by positivity)
  rw [pow_mul]
  norm_num
  linarith only [y,t,g,f,u]

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_cauchy (A G : Finset ℕ) (f w : ℕ → ℝ) :
    ((∑ z ∈ A, f z) + ∑ a ∈ G, w a)^2 ≤
      ((A.card:ℝ) + (G.card:ℝ)) * ((∑ z ∈ A, f z^2) + ∑ a ∈ G, w a^2) := by
  have t := sum_mul_sq_le_sq_mul_sq (A.disjSum G) (fun _ => (1:ℝ)) (Sum.elim f w)
  simpa [sum_disjSum] using t

lemma basalt_square (N n j : ℕ)
    (r : ((basaltShort N n j).card:ℝ) + ((basaltKeep (onyxSources N n) j).card:ℝ)
      ≤ (2:ℝ)^(19*j)) :
    (basaltMass N n j/N)^2 ≤ (2:ℝ)^(19*j) * ((basaltSquare N n:ℝ)/(N:ℝ)^2) := by
  have h := basalt_cauchy (basaltShort N n j) (basaltKeep (onyxSources N n) j)
    (fun z => (rubyCount N n z:ℝ)) (fun a => (basaltCount N n a:ℝ))
  rw [div_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right (h.trans (mul_le_mul r ?_
    (by positivity) (by positivity))) (sq_nonneg _)
  rw [basaltSquare]
  push_cast
  exact add_le_add
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _))

/-- Both sides are read from a finite table. No search for actual
periodic sites or infinite paths is needed to evaluate them. -/
theorem basalt_inverse :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j : ℕ in atTop, ∀ N n : ℕ, BasaltClock N n j →
      max 0 (1-(onyxScan N n:ℝ)/N-B/2^j)^2 ≤
        (2:ℝ)^(19*j) * ((basaltSquare N n:ℝ)/(N:ℝ)^2) := by
  obtain ⟨B,h,v⟩ := basalt_mass
  refine ⟨B,h,?_⟩
  filter_upwards [v,basalt_rank] with j f r N n q
  have z := f N n q
  exact ((sq_le_sq₀ (le_max_left ..) ((le_max_left ..).trans z)).mpr z).trans
    (basalt_square N n j (r N n))

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

def basaltLabels (N n : ℕ) :=
  basaltBins N n ∪ basaltDoors (onyxSources N n)

def basaltFiber (N n a : ℕ) :=
  if a ∈ onyxSources N n then
    (Ico N (2*N)).filter (fun x => garnetHit (onyxSources N n) a x = a)
  else
    (Ico N (2*N)).filter (fun x => rubyEnd N n x = a)

def basaltRecorded (N n : ℕ) :=
  ∑ a ∈ basaltLabels N n, (basaltFiber N n a).card

lemma basalt_disjoint (N n : ℕ) :
    Disjoint (basaltBins N n) (basaltDoors (onyxSources N n)) := by
  exact disjoint_left.mpr fun _ p q => (mem_filter.mp p).2.2 (mem_filter.mp q).1

lemma basalt_identity (N n : ℕ) :
    basaltSquare N n = ∑ a ∈ basaltLabels N n, (basaltFiber N n a).card ^ 2 := by
  rw [basaltSquare,basaltLabels,sum_union (basalt_disjoint ..)]
  congr 1
  · refine sum_congr rfl fun a p => ?_
    rw [basaltFiber,ite_eq_right (mem_filter.mp p).2.2]
    rfl
  refine sum_congr rfl fun a p => ?_
  rw [basaltFiber,ite_eq_left (mem_filter.mp p).1]
  rfl

lemma basalt_kind (p : a ∈ basaltLabels N n) (u : x ∈ basaltFiber N n a) :
    x ∈ Ico N (2*N) ∧ ((a ≠ 8 ∧ RubyStop (onyxSources N n) x a) ∨
      (a ∈ basaltDoors (onyxSources N n) ∧ RubyWalk (onyxSources N n) x a)) := by
  rcases mem_union.mp p with h|h
  · obtain ⟨_,i,b⟩ := mem_filter.mp h
    rw [basaltFiber,ite_eq_right b] at u
    obtain ⟨q,v⟩ := mem_filter.mp u
    exact ⟨q,Or.inl ⟨i,(ruby_stop ..).mpr ⟨v,b⟩⟩⟩
  rw [basaltFiber,ite_eq_left (mem_filter.mp h).1] at u
  obtain ⟨q,v⟩ := mem_filter.mp u
  exact ⟨q,Or.inr ⟨h,(garnet_visit ..).mp v⟩⟩

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_once (p : a ∈ basaltLabels N n) (q : z ∈ basaltLabels N n)
    (u : x ∈ basaltFiber N n a) (v : x ∈ basaltFiber N n z) : a = z := by
  rcases (basalt_kind p u).2 with ⟨_,b⟩|⟨d,b⟩ <;>
    rcases (basalt_kind q v).2 with ⟨_,c⟩|⟨e,c⟩
  · exact b.unique c
  · exact (garnet_separate (basalt_known e) c b).elim
  · exact (garnet_separate (basalt_known d) b c).elim
  exact basalt_unique d e b c

lemma basalt_unmarked (N n : ℕ) :
    ((Ico N (2*N)).filter (fun x => ¬OnyxMark N n x)).card = N-onyxScan N n := by
  rw [onyx_scan,onyxCount]
  have v := card_filter_add_card_filter_not (s:=Ico N (2*N)) (OnyxMark N n)
  rw [Nat.card_Ico] at v
  omega

lemma basalt_billed (N n : ℕ) : basaltRecorded N n ≤ N-onyxScan N n := by
  have b : Set.PairwiseDisjoint (↑(basaltLabels N n) : Set ℕ) (basaltFiber N n) := by
    intro a v z w h
    exact disjoint_left.mpr fun _ f g => h (basalt_once v w f g)
  rw [basaltRecorded,← card_biUnion b,← basalt_unmarked]
  refine card_le_card ?_
  intro x h
  obtain ⟨a,p,q⟩ := mem_biUnion.mp h
  obtain ⟨r,k⟩ := basalt_kind p q
  refine mem_filter.mpr ⟨r,?_⟩
  intro t
  rcases k with ⟨i,v⟩|⟨i,v⟩
  · exact i (v.unique (garnet_stop t))
  exact garnet_separate (basalt_known i) v (garnet_stop t)

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

/-- Give any remaining unmarked input its own diagonal entry. -/
def basaltPrice (N n : ℕ) :=
  basaltSquare N n + (N-onyxScan N n-basaltRecorded N n)

lemma basalt_raw (N n : ℕ) :
    basaltRecorded N n ≤ basaltSquare N n ∧
    basaltSquare N n ≤ (basaltRecorded N n)^2 := by
  rw [basalt_identity,basaltRecorded]
  refine ⟨sum_le_sum fun a _ => ?_,sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.zero_le _)⟩
  exact Nat.le_self_pow (by decide : 2 ≠ 0) _

lemma basalt_credit (N n : ℕ) :
    basaltSquare N n ≤ basaltPrice N n ∧ basaltPrice N n ≤ basaltSquare N n + N :=
  ⟨Nat.le_add_right ..,Nat.add_le_add_left (by omega) _⟩

theorem basalt_upper (N n : ℕ) :
    N-onyxScan N n ≤ basaltPrice N n ∧
      basaltPrice N n ≤ (N-onyxScan N n)^2 := by
  obtain ⟨p,q⟩ := basalt_raw N n
  have b := basalt_billed N n
  unfold basaltPrice
  refine ⟨by omega,?_⟩
  let d := N-onyxScan N n-basaltRecorded N n
  have v : N-onyxScan N n = basaltRecorded N n + d := by unfold d;omega
  have g : d ≤ d^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ basaltRecorded N n ^ 2 + d^2 := Nat.add_le_add q g
    _ ≤ (basaltRecorded N n + d)^2 := by rw [add_sq];omega
    _ = _ := congrArg (fun t => t^2) v.symm

end CollatzConjecture.Ceiling.SharedArrowComplete

namespace CollatzConjecture.Ceiling.SharedArrowComplete
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower OrdinaryArrowThreshold MissingArrowSquare CommonOrbitTwentieth MovingArrowThreshold SharedArrowThreshold SharedArrowShell SharedArrowGates SharedArrowExits InwardBalance SparseNonperiodicCover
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

lemma basalt_bare (u : x ∈ Ico N (2*N)) (p : ¬ OnyxMark N n x) :
    (¬∃ a ∈ basaltLabels N n, x ∈ basaltFiber N n a) ↔
      BasaltClosed (onyxSources N n) x ∧ Cyclic x := by
  constructor
  · intro h
    have d : BasaltClosed (onyxSources N n) x := by
      by_contra g
      obtain ⟨z,f⟩ := basalt_open g
      have t : rubyEnd N n x = z := ((ruby_stop ..).mp f).1
      have b : z ≠ 8 := fun r => p (basalt_mark (r ▸ f))
      have c : z ∈ basaltBins N n :=
        mem_filter.mpr ⟨mem_image.mpr ⟨x,u,t⟩,b,f.1⟩
      refine h ⟨z,mem_union_left _ c,?_⟩
      rw [basaltFiber,ite_eq_right f.1]
      exact mem_filter.mpr ⟨u,t⟩
    refine ⟨d,?_⟩
    by_contra w
    obtain ⟨a,y,t⟩ := basalt_entry d w (basalt_eight N n)
    refine h ⟨a,mem_union_right _ y,?_⟩
    rw [basaltFiber,ite_eq_left (mem_filter.mp y).1]
    exact mem_filter.mpr ⟨u,(garnet_visit ..).mpr t⟩
  rintro ⟨d,q⟩ ⟨a,b,c⟩
  rcases (basalt_kind b c).2 with ⟨_,i,k,rfl,_⟩|⟨g,f⟩
  · exact i (d k)
  exact (basalt_door g).1.1 (q.forward f.reach)

end CollatzConjecture.Ceiling.SharedArrowComplete
