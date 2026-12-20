import Mathlib

namespace CollatzConjecture.Ray40SmallerFailureWalls

/-- The four smaller-failure residues are pairwise distinct modulo
`108`.  This is the exact finite wall used below; identification of
the concrete L/U witnesses with these classes is supplied by the
consumer. -/
theorem residues_distinct_mod_108 :
    (44 : ZMod 108) ≠ 71 ∧ (44 : ZMod 108) ≠ 47 ∧
    (44 : ZMod 108) ≠ 80 ∧ (71 : ZMod 108) ≠ 47 ∧
    (71 : ZMod 108) ≠ 80 ∧ (47 : ZMod 108) ≠ 80 := by
  decide

/-- A residue-preserving meet cannot identify two different residue
classes modulo `108`. -/
theorem no_residue_preserving_meet {x y : ℕ}
    (hxy : (x : ZMod 108) = y)
    {a b : ℕ} (hx : (x : ZMod 108) = a) (hy : (y : ZMod 108) = b) :
    (a : ZMod 108) = b := by
  rw [← hx, hxy, hy]

/-- In particular, an L witness in class `44` cannot meet, by a
mod-`108`-preserving identification, a U witness in class `47`. -/
theorem no_meet_44_47 {x y : ℕ}
    (hx : (x : ZMod 108) = 44) (hy : (y : ZMod 108) = 47) :
    (x : ZMod 108) ≠ y := by
  intro h
  have h47 : (44 : ZMod 108) = 47 :=
    no_residue_preserving_meet h hx hy
  exact residues_distinct_mod_108.2.1 h47

/-- Similarly class `71` cannot meet class `80` under a
mod-`108`-preserving identification. -/
theorem no_meet_71_80 {x y : ℕ}
    (hx : (x : ZMod 108) = 71) (hy : (y : ZMod 108) = 80) :
    (x : ZMod 108) ≠ y := by
  intro h
  have h80 : (71 : ZMod 108) = 80 :=
    no_residue_preserving_meet h hx hy
  exact residues_distinct_mod_108.2.2.2.2.1 h80

/-- Price-transfer obstruction in conditional form: if rank transfer
requires a non-prepaid door or a rank door, then a prepaid door with
no rank door cannot transfer rank.  The requirement and the concrete
door identifications are explicit hypotheses. -/
theorem no_transfer_prepaid_no_rank_door
    {Transfer NonPrepaid RankDoor : Prop}
    (hneed : Transfer → NonPrepaid ∨ RankDoor)
    (hprepaid : ¬ NonPrepaid) (hnorank : ¬ RankDoor) :
    ¬ Transfer :=
  fun h => (hneed h).elim hprepaid hnorank

/-- Witnesses are not endpoints, conditional form: if every endpoint
has a property `Q` that the witness lacks, the witness is not an
endpoint. -/
theorem witness_not_endpoint {Witness Endpoint : Prop} {Q : Prop}
    (hendpoint : Endpoint → Q) (hwitness : ¬ Q) :
    ¬ Endpoint :=
  fun h => hwitness (hendpoint h)

end CollatzConjecture.Ray40SmallerFailureWalls
