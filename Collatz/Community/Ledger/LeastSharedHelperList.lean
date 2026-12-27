import Collatz.Community.Ledger.RayPivotDeletion

/-! # A least shared helper list iff the union of single-deletion witnesses is feasible
(part lean-a2e25e90af1b)

Abstract form of the least-list criterion of n-920fcba293, on the deletion API of
`RayPivotDeletion` (n-84c5b08a21). Indices `I`, targets `J`, graphs `g j : I → Bool → V` with
arms `s j`, `t j`. A sublist `S` is `Feasible` when every target has a walk using only indices
in `S`. The single-deletion union is `M = {i | ∃ j, ¬survives (g j) (s j) (t j) i}`.

* `union_eq_sInter`: `M = ⋂₀ {S | Feasible S}`, with no finiteness or connectivity hypothesis.
* `least_iff`: an inclusion-least feasible `S` exists iff `Feasible M`, and then it is `M`.
* `least_iff_unique_minimal`: for finite `I`, this is also equivalent to the existence of a
  unique inclusion-minimal feasible sublist.
* `refine_subset`: if child graphs are images of the parent graphs under a label map that keeps
  every edge index and both buyer ends, the child union is contained in the parent union. -/

namespace CollatzConjecture.LeastSharedHelperList
open RayPivotDeletion

variable {J I V : Type} (g : J → RayPivotDeletion.Graph I V) (s t : J → V)

/-- Every target has a walk whose helper indices lie in `S`. -/
def Feasible (S : Set I) : Prop :=
  ∀ j, ∃ w : Word I, walk (g j) (t j) (s j) w ∧ ∀ a ∈ w, a.1 ∈ S

/-- The union of the single-deletion witnesses. -/
def union : Set I := {i | ∃ j, ¬survives (g j) (s j) (t j) i}

variable {g s t}

theorem feasible_mono {S T : Set I} (sub : S ⊆ T) (f : Feasible g s t S) : Feasible g s t T :=
  fun j => let ⟨w,run,all⟩ := f j; ⟨w,run,fun a ha => sub (all a ha)⟩

theorem union_eq_sInter : union g s t = ⋂₀ {S | Feasible g s t S} := by
  ext i
  constructor
  · rintro ⟨j,h⟩ S hS
    by_contra hi
    obtain ⟨w,run,all⟩ := hS j
    apply h
    refine ⟨w,run,fun mem => ?_⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 mem
    exact hi (all a ha)
  · intro h
    by_contra hn
    have every : ∀ j, survives (g j) (s j) (t j) i := by
      intro j
      by_contra no
      exact hn ⟨j,no⟩
    have f : Feasible g s t {k | k ≠ i} := by
      intro j
      obtain ⟨w,run,av⟩ := every j
      exact ⟨w,run,fun a ha heq => av (List.mem_map.2 ⟨a,ha,heq⟩)⟩
    exact (h _ f : i ∈ {k | k ≠ i}) rfl

theorem union_subset {S : Set I} (f : Feasible g s t S) : union g s t ⊆ S := by
  rw [union_eq_sInter]
  exact Set.sInter_subset_of_mem f

/-- A least feasible sublist exists iff the single-deletion union is feasible; it is the union. -/
theorem least_iff :
    (∃ L, Feasible g s t L ∧ ∀ S, Feasible g s t S → L ⊆ S) ↔ Feasible g s t (union g s t) := by
  constructor
  · rintro ⟨L,fL,hL⟩
    refine feasible_mono ?_ fL
    rw [union_eq_sInter]
    exact Set.subset_sInter fun S hS => hL S hS
  · intro fM
    exact ⟨_,fM,fun _ hS => union_subset hS⟩

theorem least_eq {L : Set I} (fL : Feasible g s t L) (hL : ∀ S, Feasible g s t S → L ⊆ S) :
    L = union g s t :=
  Set.Subset.antisymm (by rw [union_eq_sInter]; exact Set.subset_sInter fun S hS => hL S hS)
    (union_subset fL)

/-- Inclusion-minimal feasible sublists. -/
abbrev MinFeasible (S : Set I) : Prop :=
  Feasible g s t S ∧ ∀ T, Feasible g s t T → T ⊆ S → T = S

theorem exists_minimal_below [Finite I] :
    ∀ n (S : Set I), S.ncard = n → Feasible g s t S → ∃ T ⊆ S, MinFeasible (g:=g) (s:=s) (t:=t) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    by_cases hm : ∀ T, Feasible g s t T → T ⊆ S → T = S
    · exact ⟨S,subset_rfl,hS,hm⟩
    · push_neg at hm
      obtain ⟨T,fT,sub,ne⟩ := hm
      have lt : T.ncard < S.ncard :=
        Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.2 ⟨sub,ne⟩)
      obtain ⟨U,sU,mU⟩ := ih _ (hn ▸ lt) T rfl fT
      exact ⟨U,sU.trans sub,mU⟩

/-- For finite `I`: a least feasible sublist exists iff the minimal feasible sublist is unique. -/
theorem least_iff_unique_minimal [Finite I] :
    (∃ L, Feasible g s t L ∧ ∀ S, Feasible g s t S → L ⊆ S) ↔
      ∃! S, MinFeasible (g:=g) (s:=s) (t:=t) S := by
  constructor
  · rintro ⟨L,fL,hL⟩
    refine ⟨L,⟨fL,fun T fT sub => Set.Subset.antisymm sub (hL T fT)⟩,?_⟩
    rintro T ⟨fT,mT⟩
    exact (mT L fL (hL T fT)).symm
  · rintro ⟨U,mU,uniq⟩
    refine ⟨U,mU.1,fun S hS => ?_⟩
    obtain ⟨T,sub,mT⟩ := exists_minimal_below _ S rfl hS
    rw [← uniq T mT]
    exact sub

theorem walk_map {V' : Type} (f : V → V') {h : RayPivotDeletion.Graph I V} {x y : V} {w : Word I}
    (run : walk h y x w) : walk (fun i b => f (h i b)) (f y) (f x) w := by
  induction w generalizing x with
  | nil => exact congrArg f run
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    rw [walk] at run ⊢
    exact ⟨congrArg f run.1,ih run.2⟩

/-- Refinement: child graphs that are label images of the parent graphs, keeping every edge
index and both buyer ends, have single-deletion union inside the parent union. -/
theorem refine_subset {V' : Type} (f : V → V') (g' : J → RayPivotDeletion.Graph I V') (s' t' : J → V')
    (edges : ∀ j i b, g' j i b = f (g j i b)) (left : ∀ j, s' j = f (s j))
    (right : ∀ j, t' j = f (t j)) :
    union g' s' t' ⊆ union g s t := by
  rintro i ⟨j,h⟩
  refine ⟨j,?_⟩
  rintro ⟨w,run,av⟩
  apply h
  refine ⟨w,?_,av⟩
  have e : g' j = fun i b => f (g j i b) := funext fun i => funext fun b => edges j i b
  rw [e,left j,right j]
  exact walk_map f run

#print axioms union_eq_sInter
#print axioms least_iff
#print axioms least_iff_unique_minimal
#print axioms refine_subset
end CollatzConjecture.LeastSharedHelperList
