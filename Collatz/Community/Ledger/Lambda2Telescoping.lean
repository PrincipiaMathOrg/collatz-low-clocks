import Mathlib

/-!
# Lambda_2 two-differ floor: finite-tree local-loss telescoping
(delegate lean-64cdb6cf417a; source note `n-d1bdb388d2`)

Abstract finite-tree accounting behind `Lambda_2 = LambdaPlus + S2`
(T16 `0.156404` / T20 `0.159736` in the census; those numbers, Sigma
realizability, and the values `lf(g,m)` are NOT formalized here).

Model. `internal` and `leaves` are disjoint finite sets of nodes,
`root ∈ internal ∪ leaves`, `U i` is the node weight, and
`children i` is the finite set of alive children of an internal
node `i`.  The tree axioms used are exactly the partition facts:
the children sets of distinct internal nodes are pairwise disjoint,
and their union is every node except the root
(`internal.biUnion children = (internal ∪ leaves) \ {root}`).
No depth bound is needed: the telescoping identity holds for any
finite tree, in particular depth `≤ 4` as in the delegate.

The local loss is `L i = U i - ∑ c ∈ children i, U c`.
`sum_localLoss` proves the telescoping identity
`∑ i ∈ internal, L i = U root - ∑ i ∈ leaves, U i`:
every non-root node's weight is subtracted exactly once (as a
child) and added back exactly once if internal, leaving the root
minus the leaves.

Main inequality `lambda2_le`: let `A, B ⊆ internal` be disjoint
(in the application `A` = second-differ nodes with `g ≤ 0`,
`B` = first-step-exit / first-differ nodes), let contraction terms
satisfy `0 ≤ s i ≤ L i` on `A`, let
`LambdaPlus ≤ ∑ i ∈ B, L i`, and assume the U-supermartingale
hypothesis `0 ≤ L i` on all internal nodes.  Then
`LambdaPlus + ∑ i ∈ A, s i ≤ U root - ∑ i ∈ leaves, U i`.
The load-bearing steps are disjointness of `A` and `B` (no local
loss is counted twice) and nonnegativity of the uncounted local
losses.  `lambda2_le_of_nonneg_U` packages the same statement with
the delegate's explicit `U ≥ 0` hypothesis added.

Not claimed: uniform `inf Lambda_2 > 0` over restarts (drift,
think-89e55dd252b0), census values, Sigma realizability, `lf(g,m)`
values, S cover / StepOnS, pointwise `Q(B)`, callbacks, ChartAsk.
This complements the landed `FPrimeTelescoping` layer partition
(lean-f9c02990a9d1) without duplicating it: here the identity is
`U(root) - sum leaves = sum of all local losses`.
-/

namespace CollatzConjecture.Lambda2Telescoping

variable {ι : Type*} [DecidableEq ι]

/-- Local loss at node `i`: `U i` minus the alive-children weights. -/
def localLoss (U : ι → ℝ) (children : ι → Finset ι) (i : ι) : ℝ :=
  U i - ∑ c ∈ children i, U c

/-- Telescoping identity: the sum of local losses over all internal
nodes is `U root - ∑ leaves, U`.  Pure finite accounting from the
tree partition axioms; no sign hypothesis is needed. -/
theorem sum_localLoss {internal leaves : Finset ι} {root : ι}
    {U : ι → ℝ} {children : ι → Finset ι}
    (hdisj : Disjoint internal leaves)
    (hroot : root ∈ internal ∪ leaves)
    (hpair : (internal : Set ι).PairwiseDisjoint children)
    (hunion : internal.biUnion children
      = (internal ∪ leaves) \ {root}) :
    ∑ i ∈ internal, localLoss U children i
      = U root - ∑ i ∈ leaves, U i := by
  have hchild : ∑ i ∈ internal, ∑ c ∈ children i, U c
      = ∑ i ∈ (internal ∪ leaves) \ {root}, U i := by
    rw [← hunion, Finset.sum_biUnion hpair]
  have hsplit : ∑ i ∈ (internal ∪ leaves) \ {root}, U i
      = (∑ i ∈ internal, U i) + (∑ i ∈ leaves, U i) - U root := by
    have h1 := Finset.sum_sdiff
      (Finset.singleton_subset_iff.mpr hroot) (f := U)
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
    linarith
  simp only [localLoss, Finset.sum_sub_distrib]
  rw [hchild, hsplit]
  ring

/-- Main Lambda_2 telescoping inequality: with `A, B ⊆ internal`
disjoint, contraction terms `0 ≤ s i ≤ L i` on `A`,
`LambdaPlus ≤ ∑ i ∈ B, L i`, and local losses nonnegative on
internal nodes (U-supermartingale hypothesis),
`LambdaPlus + ∑ i ∈ A, s i ≤ U root - ∑ i ∈ leaves, U i`. -/
theorem lambda2_le {internal leaves A B : Finset ι} {root : ι}
    {U s : ι → ℝ} {children : ι → Finset ι} {LambdaPlus : ℝ}
    (hdisj : Disjoint internal leaves)
    (hroot : root ∈ internal ∪ leaves)
    (hpair : (internal : Set ι).PairwiseDisjoint children)
    (hunion : internal.biUnion children
      = (internal ∪ leaves) \ {root})
    (hA : A ⊆ internal) (hB : B ⊆ internal)
    (hAB : Disjoint A B)
    (hs0 : ∀ i ∈ A, 0 ≤ s i)
    (hs : ∀ i ∈ A, s i ≤ localLoss U children i)
    (hLambda : LambdaPlus ≤ ∑ i ∈ B, localLoss U children i)
    (hL : ∀ i ∈ internal, 0 ≤ localLoss U children i) :
    LambdaPlus + ∑ i ∈ A, s i
      ≤ U root - ∑ i ∈ leaves, U i := by
  have hsumA : ∑ i ∈ A, s i ≤ ∑ i ∈ A, localLoss U children i :=
    Finset.sum_le_sum hs
  have hABsum : (∑ i ∈ A, localLoss U children i)
        + ∑ i ∈ B, localLoss U children i
      = ∑ i ∈ A ∪ B, localLoss U children i := by
    rw [Finset.sum_union hAB]
  have hsub : ∑ i ∈ A ∪ B, localLoss U children i
      ≤ ∑ i ∈ internal, localLoss U children i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset hA hB)
      (fun i hi _ => hL i hi)
  have htele : ∑ i ∈ internal, localLoss U children i
      = U root - ∑ i ∈ leaves, U i :=
    sum_localLoss hdisj hroot hpair hunion
  have _hs0sum : 0 ≤ ∑ i ∈ A, s i := Finset.sum_nonneg hs0
  linarith

/-- Delegate-form packaging: same conclusion with the explicit
nonnegative node-weight hypothesis `0 ≤ U i` on all nodes added
(it is not needed for the inequality once `0 ≤ L i` is assumed,
but is part of the stated finite-tree setup). -/
theorem lambda2_le_of_nonneg_U {internal leaves A B : Finset ι}
    {root : ι} {U s : ι → ℝ} {children : ι → Finset ι}
    {LambdaPlus : ℝ}
    (hU : ∀ i ∈ internal ∪ leaves, 0 ≤ U i)
    (hdisj : Disjoint internal leaves)
    (hroot : root ∈ internal ∪ leaves)
    (hpair : (internal : Set ι).PairwiseDisjoint children)
    (hunion : internal.biUnion children
      = (internal ∪ leaves) \ {root})
    (hA : A ⊆ internal) (hB : B ⊆ internal)
    (hAB : Disjoint A B)
    (hs0 : ∀ i ∈ A, 0 ≤ s i)
    (hs : ∀ i ∈ A, s i ≤ localLoss U children i)
    (hLambda : LambdaPlus ≤ ∑ i ∈ B, localLoss U children i)
    (hL : ∀ i ∈ internal, 0 ≤ localLoss U children i) :
    LambdaPlus + ∑ i ∈ A, s i
      ≤ U root - ∑ i ∈ leaves, U i := by
  have _hrootU : 0 ≤ U root := hU root hroot
  exact lambda2_le hdisj hroot hpair hunion hA hB hAB hs0 hs
    hLambda hL

end CollatzConjecture.Lambda2Telescoping
