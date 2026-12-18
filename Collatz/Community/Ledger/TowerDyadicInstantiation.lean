import Mathlib
import Collatz.Community.Ledger.TowerForestIdentity
import Collatz.Community.Ledger.TowerNesting

/-! Tower forest dyadic instantiation, maximal leaves
(delegate lean-295d6162214a; abstract core
CollatzConjecture.TowerForest from lean-5839143e6af0 landed
3aeef236c60340bba839b4df7c11de77; nesting/distinctness
TowerNesting from lean-6bcbe9050281 landed
2a77231e923141cf815bb33eb7051f40; source thinking-h
n-10e8292a5c).

Instantiation packaging only.  The identification of tower
choice nodes N(S,a2) with the abstract node type, children
from extension u in [amin, A-1] with slack_child = A-1-u,
m-classes mod 2^(p2-2) nested by larger a2 / truncation to
the root minimal node, pairwise disjointness of maximal
(root minimal) classes, and card = 2^slack for maximal
classes are explicit hypotheses below, NOT proved here.
What is proved from those hypotheses plus the landed core:
covered classes = maximal-leaf classes; their card is
sum over maximal leaves of 2^slack; forest total over roots
is sum of 2^slack(root); child slacks are exactly below the
parent slack; extension slack A-1-u is injective on
[amin, A-1] and hits every k < A-amin; maximal templates
with equal 3^m mod 2^38 and m,m' < 2^36 have m = m'
(landed TowerNesting.discrete_log_injective).
Census counts (8677820, 2^36 density) are NOT claimed.
No S cover, StepOnS, Q(B) or persistence is asserted.
Named consumer: DYADIC LIFT pricing / PowerHeightReduction.At
coverage: non-maximal tower choices add no covered classes
beyond maximal templates. -/

namespace TowerDyadicInstantiation

open CollatzConjecture.TowerForest

/-- Covered classes equal maximal-leaf classes, under the
explicit nesting hypothesis (every node's class is contained
in some maximal node's class). -/
theorem covered_eq_maximal {α β : Type*} [Fintype α]
    [DecidableEq β] (C : α → Finset β) (M : Finset α)
    (hnest : ∀ i, ∃ j ∈ M, C i ⊆ C j) :
    Finset.univ.biUnion C = M.biUnion C :=
  biUnion_eq_biUnion_maximal C M hnest

/-- Card of covered classes is the sum of 2^slack over
maximal leaves, under explicit nesting, pairwise
disjointness of maximal classes, and card = 2^slack. -/
theorem card_covered {α β : Type*} [Fintype α]
    [DecidableEq β] (C : α → Finset β) (M : Finset α)
    (slack : α → ℕ)
    (hnest : ∀ i, ∃ j ∈ M, C i ⊆ C j)
    (hdisj : (M : Set α).Pairwise (Function.onFun Disjoint C))
    (hcard : ∀ j ∈ M, (C j).card = 2 ^ slack j) :
    (Finset.univ.biUnion C).card
      = ∑ j ∈ M, 2 ^ slack j := by
  rw [covered_eq_maximal C M hnest,
    card_biUnion_of_pairwise_disjoint C M hdisj]
  exact Finset.sum_congr rfl hcard

/-- Forest total over roots is sum of 2^slack(root), under
the explicit children/slack hypotheses of the landed core
(children slacks permute range (slack v)). -/
theorem forest_total_dyadic {α : Type*}
    (children : α → List α) (slack : α → ℕ) (T : α → ℕ)
    (hT : ∀ v, T v = 1 + ((children v).map T).sum)
    (hchild : ∀ v, ((children v).map slack).Perm
      (List.range (slack v)))
    (roots : List α) :
    (roots.map T).sum
      = (roots.map (fun r => 2 ^ slack r)).sum :=
  forest_total children slack T hT hchild roots

/-- Every child has strictly smaller slack than its parent,
from the children-slack permutation hypothesis. -/
theorem child_slack_lt {α : Type*}
    (children : α → List α) (slack : α → ℕ)
    (hchild : ∀ v, ((children v).map slack).Perm
      (List.range (slack v)))
    {v w : α} (hw : w ∈ children v) :
    slack w < slack v := by
  have hmem : slack w ∈ (children v).map slack :=
    List.mem_map.mpr ⟨w, hw, rfl⟩
  have hmem2 := (hchild v).mem_iff.mp hmem
  exact List.mem_range.mp hmem2

/-- Extension slack A-1-u is injective for u in [amin, A-1]. -/
theorem slack_child_injective {A amin u u' : ℕ}
    (hu : amin ≤ u) (huA : u < A)
    (hu' : amin ≤ u') (hu'A : u' < A)
    (h : A - 1 - u = A - 1 - u') :
    u = u' := by
  omega

/-- Extension slack A-1-u hits every k < A-amin, with
u = A-1-k in [amin, A-1]: child slacks exhaust the range. -/
theorem slack_child_surjective {A amin k : ℕ}
    (hk : k < A - amin) :
    ∃ u, amin ≤ u ∧ u < A ∧ A - 1 - u = k := by
  refine ⟨A - 1 - k, by omega, by omega, by omega⟩

/-- Maximal-template distinctness from landed TowerNesting:
equal discrete logs mod 2^38 below 2^36 are equal. -/
theorem maximal_distinct_of_discrete_log {m m' : ℕ}
    (hm : m < 2 ^ 36) (hm' : m' < 2 ^ 36)
    (h : (3 : ZMod (2 ^ 38)) ^ m = (3 : ZMod (2 ^ 38)) ^ m') :
    m = m' :=
  TowerNesting.discrete_log_injective hm hm' h

end TowerDyadicInstantiation
