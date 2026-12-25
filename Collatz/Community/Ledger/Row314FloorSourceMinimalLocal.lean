import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

namespace CollatzConjecture.Row314FloorSourceMinimalLocal

open Row314CommonRank (parent)
open Row314NestedSiblingRule (Mark)
open Row314OwnerFloorDiscount (Floor)
open Row314CompFiveGraph (Used)
open Row314FloorSourceJointFrontier (Local Stalled SourceLeaf)

/-- Pool inclusion between primitive leaves: every terminal used from the
smaller leaf `(j', v')` is also used from `(j, v)`. -/
def PoolIncl (j' v' j v : ℕ) : Prop :=
  ∀ w, Used j' v' w → Used j v w

/-- The Floor flag is monotone along a pool inclusion: a Floor source owner
only transfers to a Floor target owner. -/
def FlagLe (h' h : ℕ) : Prop :=
  Floor (parent h') → Floor (parent h)

/-- The triple `(h', j', v')` lies below `(h, j, v)` at `c`: it is a source
triple with smaller pool and smaller Floor flag. -/
def BelowTriple (extra : ℕ → Prop) (c h' j' v' h j v : ℕ) : Prop :=
  SourceLeaf extra h' j' v' c ∧ PoolIncl j' v' j v ∧ FlagLe h' h

/-- The triple `(h', j', v')` lies above `(h, j, v)` at `c`. -/
def AboveTriple (extra : ℕ → Prop) (c h j v h' j' v' : ℕ) : Prop :=
  SourceLeaf extra h' j' v' c ∧ PoolIncl j v j' v' ∧ FlagLe h h'

/-- A minimal representative triple at `c`: a source triple with no strictly
smaller source triple below it in the pool-inclusion quotient. -/
def MinimalRep (extra : ℕ → Prop) (c h j v : ℕ) : Prop :=
  SourceLeaf extra h j v c ∧
    ∀ h' j' v', BelowTriple extra c h' j' v' h j v →
      PoolIncl j v j' v' ∧ FlagLe h h'

/-- A maximal representative triple at `c`: a source triple with no strictly
larger source triple above it in the pool-inclusion quotient. -/
def MaximalRep (extra : ℕ → Prop) (c h j v : ℕ) : Prop :=
  SourceLeaf extra h j v c ∧
    ∀ h' j' v', AboveTriple extra c h j v h' j' v' →
      PoolIncl j' v' j v ∧ FlagLe h' h

/-- `Local` transfers down a pool inclusion: the same chain witnesses the
target triple, since every hop terminal of the smaller pool is used from
the larger leaf and the Floor disjunct only strengthens. -/
theorem local_of_poolIncl_flagLe {h' j' v' h j v c : ℕ}
    (pool : PoolIncl j' v' j v) (flag : FlagLe h' h)
    (src : Local h' j' v' c) : Local h j v c := by
  obtain ⟨C, t, eq, valid, small, hops⟩ := src
  refine ⟨C, t, eq, valid, small, ?_⟩
  intro g mem
  obtain ⟨used, hor⟩ := hops g mem
  refine ⟨pool _ used, ?_⟩
  rcases hor with hf | hs
  · exact Or.inl (flag hf)
  · exact Or.inr hs

/-- If `Local` holds at every source triple at a marked `c`, then `c` is not
stalled: the first disjunct contradicts the mark and the second disjunct
would supply a triple without `Local`. -/
theorem notStalled_of_forall_local {extra : ℕ → Prop} {c : ℕ}
    (mark : Mark extra c)
    (hloc : ∀ h j v, SourceLeaf extra h j v c → Local h j v c) :
    ¬ Stalled extra c := by
  intro stuck
  rcases stuck with ⟨notmark, _⟩ | ⟨_, h, j, v, leaf, nolocal⟩
  · exact notmark mark
  · exact nolocal (hloc h j v leaf)

/-- The checklist form: if every source triple at a marked `c` is covered
from below by a minimal representative triple at which `Local` holds, then
`c` is not stalled. Existence of the covering minimal representatives is
the explicit hypothesis `cover`; the transfer along pool inclusion and
the Floor flag is proved in `local_of_poolIncl_flagLe`. -/
theorem notStalled_of_local_minimal {extra : ℕ → Prop} {c : ℕ}
    (mark : Mark extra c)
    (cover : ∀ h j v, SourceLeaf extra h j v c →
      ∃ h' j' v', MinimalRep extra c h' j' v' ∧
        BelowTriple extra c h' j' v' h j v)
    (hloc : ∀ h j v, MinimalRep extra c h j v → Local h j v c) :
    ¬ Stalled extra c := by
  intro stuck
  rcases stuck with ⟨notmark, _⟩ | ⟨_, h, j, v, leaf, nolocal⟩
  · exact notmark mark
  · obtain ⟨h', j', v', minrep, below⟩ := cover h j v leaf
    obtain ⟨_, pool', flag'⟩ := below
    exact nolocal
      (local_of_poolIncl_flagLe pool' flag' (hloc h' j' v' minrep))

/-- Dual checklist direction: a single maximal representative triple with
`SourceLeaf` but without `Local` at a marked `c` makes `c` stalled, via
the second disjunct. -/
theorem stalled_of_notLocal_maximal {extra : ℕ → Prop} {c h j v : ℕ}
    (mark : Mark extra c) (maxrep : MaximalRep extra c h j v)
    (nolocal : ¬ Local h j v c) : Stalled extra c := by
  obtain ⟨leaf, _⟩ := maxrep
  exact Or.inr ⟨mark, h, j, v, leaf, nolocal⟩

/-- Converse checklist direction: if a marked `c` is stalled and every
source triple is covered from below by a minimal representative triple,
then some minimal representative triple fails `Local`, by contraposing
the transfer lemma (`Local` at the smaller triple would transfer up). -/
theorem exists_minimal_notLocal_of_stalled {extra : ℕ → Prop} {c : ℕ}
    (mark : Mark extra c) (stuck : Stalled extra c)
    (cover : ∀ h j v, SourceLeaf extra h j v c →
      ∃ h' j' v', MinimalRep extra c h' j' v' ∧
        BelowTriple extra c h' j' v' h j v) :
    ∃ h j v, MinimalRep extra c h j v ∧ ¬ Local h j v c := by
  rcases stuck with ⟨notmark, _⟩ | ⟨_, h, j, v, leaf, nolocal⟩
  · exact absurd mark notmark
  · obtain ⟨h', j', v', minrep, below⟩ := cover h j v leaf
    obtain ⟨_, pool', flag'⟩ := below
    refine ⟨h', j', v', minrep, ?_⟩
    intro loc'
    exact nolocal (local_of_poolIncl_flagLe pool' flag' loc')

#print axioms local_of_poolIncl_flagLe
#print axioms notStalled_of_local_minimal
#print axioms stalled_of_notLocal_maximal
#print axioms exists_minimal_notLocal_of_stalled

end CollatzConjecture.Row314FloorSourceMinimalLocal
