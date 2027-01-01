import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Bounds.Defs
import Collatz.Community.Ledger.OneFamilySparseActiveSection

namespace CollatzConjecture.OneFamilySparseFirstUpper

open OneFamilySparseActiveSection (Dies Smaller active_of_dies ordinary_min)
open OneFamilySparseEqualCapSwitch (Earlier Invariant Same)
open OriginalSparseFirstFailure (Sparse upper)
open TriplingOneFamilySparseRequests (Q)

private abbrev J := OneFamilyComponentMinimum.Joined

/-- The lower physical arm at every genuine Sparse buyer meets (c−2)/8. -/
theorem lower_clocks {c : ℕ} (sc : Sparse c) :
    0 < (c-2)/8 ∧ shortcutStep^[1] ((c-2)/8) = shortcutStep^[4] c := by
  have profile := TriplingOneFamilySparseRequests.sparse_profile sc
  let u := c / 144
  have shape : c = 10+144*u := by dsimp [u]; omega
  have rep : (c-2)/8 = 1+18*u := by omega
  refine ⟨by omega,?_⟩
  have z1 : shortcutStep (1+18*u) = 2+27*u := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have c1 : shortcutStep (10+144*u) = 5+72*u := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have c2 : shortcutStep (5+72*u) = 8+108*u := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have c3 : shortcutStep (8+108*u) = 4+54*u := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have c4 : shortcutStep (4+54*u) = 2+27*u := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  change shortcutStep ((c-2)/8) = shortcutStep (shortcutStep (shortcutStep (shortcutStep c)))
  rw [rep,z1,shape,c1,c2,c3,c4]

private theorem transfer {c : ℕ} (sc : Sparse c) {P : ℕ → Prop} (inv : Invariant P) :
    P ((c-2)/8) ↔ P c :=
  OneFamilyComponentMinimum.joined_label inv ⟨1,4,(lower_clocks sc).2⟩

private theorem misses_lower {m c : ℕ} (minimum : OneFamilyComponentMinimum.ComponentMin m)
    (sc : Sparse c) (low : c < 8*m+2) : ¬ J m c := by
  intro hit
  have rep := (transfer sc (OneFamilyComponentMinimum.joined_step m)).mpr hit
  have pos := (lower_clocks sc).1
  have bound := minimum _ pos rep
  omega

private theorem misses_earlier_upper {b m c : ℕ} (loss : Dies b m)
    (low : b < 8*m+2) (pc : 0 < c) (sc : Sparse c) (lt : c < b) : ¬ J m (upper c) := by
  intro hit
  apply loss.2.1
  refine ⟨(c-2)/8,(lower_clocks sc).1,by omega,?_⟩
  intro P inv old
  exact (OneFamilyComponentMinimum.joined_label inv hit).trans
    ((old c pc sc lt).symm.trans (transfer sc inv).symm)

/-- Before this death price the strict block of m equals its ordinary component. -/
theorem untouched {b m : ℕ} (loss : Dies b m) (low : b < 8*m+2) :
    ∀ x, Same b m x ↔ OneFamilyComponentMinimum.Joined m x := by
  have inv := OneFamilyComponentMinimum.joined_step m
  have old : Earlier b (J m) := by
    intro c pc sc lt
    exact iff_of_false (misses_lower (ordinary_min loss).2 sc (by omega))
      (misses_earlier_upper loss low pc sc lt)
  intro x
  constructor
  · intro same
    exact (same _ inv old).mp (show J m m from ⟨0,0,rfl⟩)
  · intro joined P hp _
    exact OneFamilyComponentMinimum.joined_label hp joined

/-- The first genuinely issued upper in the ordinary component is exactly b. -/
theorem first_upper {b m : ℕ} (loss : Dies b m) (low : b < 8*m+2) :
    (0 < b ∧ Sparse b ∧ OneFamilyComponentMinimum.Joined m (upper b)) ∧
    ∀ c, 0 < c → Sparse c → OneFamilyComponentMinimum.Joined m (upper c) → b ≤ c := by
  have act := active_of_dies loss
  have hit : J m (upper b) := by
    obtain ⟨y,py,lt,new⟩ := loss.2.2
    rcases (OneFamilySparseActiveSection.successor act.1 act.2.1).mp new with
      old | ⟨lower,_⟩ | ⟨higher,_⟩
    · exact False.elim (loss.2.1 ⟨y,py,lt,old⟩)
    · exact False.elim (misses_lower (ordinary_min loss).2 act.2.1 low
          ((untouched loss low b).mp lower))
    · exact (untouched loss low (upper b)).mp higher
  refine ⟨⟨act.1,act.2.1,hit⟩,?_⟩
  intro c pc sc meet
  exact Nat.le_of_not_gt (fun earlier => misses_earlier_upper loss low pc sc earlier meet)

/-- Instantiation at the canonical price assigned to an ordinary minimum. -/
theorem at_assigned (m : {x : ℕ // 1 < x ∧ OneFamilyComponentMinimum.ComponentMin x})
    (low : (OneFamilySparseActiveSection.sectionEquiv.symm m).val < 8*m.val+2) :
    IsLeast {c : ℕ | 0 < c ∧ Sparse c ∧ OneFamilyComponentMinimum.Joined m.val (upper c)}
      (OneFamilySparseActiveSection.sectionEquiv.symm m).val := by
  have death := OneFamilySparseActiveSection.section_spec
    (OneFamilySparseActiveSection.sectionEquiv.symm m)
  rw [Equiv.apply_symm_apply] at death
  obtain ⟨member,first⟩ := first_upper death low
  exact ⟨member,fun c ⟨pc,sc,hit⟩ => first c pc sc hit⟩

#print axioms lower_clocks
#print axioms untouched
#print axioms first_upper
#print axioms at_assigned

end CollatzConjecture.OneFamilySparseFirstUpper
