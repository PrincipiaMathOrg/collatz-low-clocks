import Mathlib.Tactic

/-!
# F4 completeness implies uniqueness (abstract core)

Part `lean-62c5bd977080`, from note `n-2fa2715cbc`.

If every owner accounts for every Extra witness at the same tariff
(pointwise all-owner same-Extra same-tariff completeness), no Extra
witness at that tariff is differently owned from any prescribed
owner; with per-owner local uniqueness, at most one such witness
exists.  Completeness plus uniqueness do not imply `¬ Mark`: one
owner, one Extra marked witness satisfies both.
-/

namespace CollatzConjecture.F4CompletenessUniqueness

variable {Owner Witness Tariff : Type*}

/-- Every owner accounts for every Extra witness at the same tariff:
the witness's owner is that owner and its tariff is the prescribed
tariff. -/
def Complete (ownerOf : Witness → Owner) (tariffOf : Witness → Tariff)
    (Extra : Witness → Prop) : Prop :=
  ∀ (o : Owner) (w : Witness), Extra w →
    ownerOf w = o ∧ ∀ w', Extra w' → tariffOf w' = tariffOf w

/-- Per-owner local uniqueness: two Extra witnesses with the same
owner and tariff are equal. -/
def LocalUnique (ownerOf : Witness → Owner)
    (tariffOf : Witness → Tariff) (Extra : Witness → Prop) : Prop :=
  ∀ w w', Extra w → Extra w' → ownerOf w = ownerOf w' →
    tariffOf w = tariffOf w' → w = w'

theorem no_differently_owned {ownerOf : Witness → Owner}
    {tariffOf : Witness → Tariff} {Extra : Witness → Prop}
    (hcomplete : Complete ownerOf tariffOf Extra)
    (o : Owner) {w : Witness} (hw : Extra w) :
    ownerOf w = o :=
  (hcomplete o w hw).1

theorem owners_eq_of_complete {ownerOf : Witness → Owner}
    {tariffOf : Witness → Tariff} {Extra : Witness → Prop}
    (hcomplete : Complete ownerOf tariffOf Extra)
    [Nonempty Witness] (o o' : Owner)
    (hex : ∃ w, Extra w) : o = o' := by
  obtain ⟨w, hw⟩ := hex
  rw [← (hcomplete o w hw).1, (hcomplete o' w hw).1]

/-- Completeness plus local uniqueness: at most one Extra witness. -/
theorem at_most_one {ownerOf : Witness → Owner}
    {tariffOf : Witness → Tariff} {Extra : Witness → Prop}
    (hcomplete : Complete ownerOf tariffOf Extra)
    (hunique : LocalUnique ownerOf tariffOf Extra)
    {w w' : Witness} (hw : Extra w) (hw' : Extra w') :
    w = w' := by
  apply hunique w w' hw hw'
  · rw [(hcomplete (ownerOf w') w hw).1]
  · exact ((hcomplete (ownerOf w) w hw).2 w' hw').symm

theorem exists_unique_of_exists {ownerOf : Witness → Owner}
    {tariffOf : Witness → Tariff} {Extra : Witness → Prop}
    (hcomplete : Complete ownerOf tariffOf Extra)
    (hunique : LocalUnique ownerOf tariffOf Extra)
    (hex : ∃ w, Extra w) :
    ∃! w, Extra w := by
  obtain ⟨w, hw⟩ := hex
  exact ⟨w, hw, fun w' hw' => at_most_one hcomplete hunique hw' hw⟩

/-- Countermodel: completeness and local uniqueness do not imply
`¬ Mark`.  One owner, one Extra marked witness. -/
theorem complete_not_implies_not_mark :
    ¬ ∀ (ownerOf : Fin 1 → Fin 1) (tariffOf : Fin 1 → Fin 1)
        (Extra Mark : Fin 1 → Prop),
      Complete ownerOf tariffOf Extra →
      LocalUnique ownerOf tariffOf Extra →
      ∀ w, Extra w → ¬ Mark w := by
  intro h
  have hcomplete : Complete (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1))
      (fun _ : Fin 1 => True) := by
    intro o w _
    exact ⟨Subsingleton.elim _ _, fun w' _ => rfl⟩
  have hunique : LocalUnique (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1))
      (fun _ : Fin 1 => True) := by
    intro w w' _ _ _ _
    exact Subsingleton.elim w w'
  exact h (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => True) (fun _ : Fin 1 => True)
    hcomplete hunique 0 trivial trivial

#print axioms at_most_one
#print axioms complete_not_implies_not_mark

end CollatzConjecture.F4CompletenessUniqueness
