import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314BoardAxisGate
import Collatz.Community.Ledger.Row314BoardB16Family

namespace CollatzConjecture.Row314BoardPrefixRepresentatives

open Row314BoardOriginalRemaining (Required Family)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Mark)
open Row314CrossedFloorBatchCriterion (weight Remaining)
open Row314BoardChargePartition (cell)

/-- Original parameter and physical buyer of the common nineteen-bit cylinder. -/
abbrev input (j : ℕ) := 355491 + 524288*j
abbrev buyer (j : ℕ) := 204762898 + 301989888*j
abbrev markedIndex (t : ℕ) := 6368461 + 10077696*t
abbrev shieldIndex (t : ℕ) := 547 + 729*t

theorem shield_index {j : ℕ} (h : Shield (buyer j)) : ∃ t, j = shieldIndex t := by
  obtain ⟨u, eqn⟩ := Row314BoardAxisGate.on_gate j h
  change 204762898 + 301989888*j = 165393231634 + 110075314176*u at eqn
  exact ⟨u/2, by unfold shieldIndex; omega⟩

theorem disjoint (s t : ℕ) : markedIndex s ≠ shieldIndex t := by
  unfold markedIndex shieldIndex
  omega

theorem marked_off_shield (s : ℕ) : ¬Shield (buyer (markedIndex s)) := by
  intro h
  obtain ⟨t, eqn⟩ := shield_index h
  exact disjoint s t eqn

theorem shield_unmarked (t : ℕ) (extra : ℕ → Prop) : ¬Mark extra (buyer (shieldIndex t)) := by
  intro h
  obtain ⟨s, eqn⟩ := Row314BoardAxisMark.required_parameter _ extra h
  exact disjoint s t eqn.symm

theorem prefix_iff (P : ℕ → Prop) :
    (∀ j, Required P (input j)) ↔
    (∀ s, Required P (input (markedIndex s))) ∧
    (∀ t, Required P (input (shieldIndex t))) := by
  constructor
  · exact fun all => ⟨fun s => all _, fun t => all _⟩
  · rintro ⟨onMark, onShield⟩ j
    by_cases m : ∃ s, j = markedIndex s
    · obtain ⟨s, rfl⟩ := m
      exact onMark s
    by_cases g : Shield (buyer j)
    · obtain ⟨t, rfl⟩ := shield_index g
      exact onShield t
    · have off (extra : ℕ → Prop) : ¬Mark extra (buyer j) :=
        fun mark => m (Row314BoardAxisMark.required_parameter j extra mark)
      intro _ cb _ _ _
      have addr : Row314CommonRank.parent (2*input j) = buyer j := by
        change 82+288*(2*(355491+524288*j)) = 204762898+301989888*j
        omega
      rcases cb with ⟨res,_⟩ | mark
      · rcases res.1 with ⟨_,sh⟩ | ⟨odd,_⟩
        · change Shield (Row314CommonRank.parent (2*input j)) at sh
          exact (g (addr ▸ sh)).elim
        · omega
      · rw [addr] at mark
        exact (off _ mark).elim

private theorem tail_cells : ∀ i : Fin 34, 19 ≤ i.val →
    (cell i.castSucc).residue % 524288 = 355491 ∧
    (cell i.castSucc).stride % 524288 = 0 := by decide +kernel

/-- The first eighteen unpaid binary cells and two disjoint families on the
remaining prefix suffice, with the actual original guard and price throughout. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔
      (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
      (∀ s, Required P (input (markedIndex s))) ∧
      (∀ t, Required P (input (shieldIndex t))) := by
  constructor
  · intro all
    exact ⟨fun i _ _ => (Row314BoardOriginalRemaining.remaining_iff inv).mp all i,
      fun s => all _, fun t => all _⟩
  · rintro ⟨early, marks, shields⟩
    apply (Row314BoardOriginalRemaining.remaining_iff inv).mpr
    intro i
    by_cases b16 : i = 15
    · subst i
      exact Row314BoardB16Family.b16 P
    by_cases small : i.val < 19
    · exact early i small (fun hv => b16 (Fin.ext hv))
    intro j
    obtain ⟨r, d⟩ := tail_cells i (by omega)
    let u := (cell i.castSucc).residue + (cell i.castSucc).stride*j
    have residue : u % 524288 = 355491 := by
      simp [u, Nat.add_mod, Nat.mul_mod, r, d]
    have expand : u = input (u/524288) := by
      have h := Nat.mod_add_div u 524288
      rw [residue] at h
      exact h.symm
    change Required P u
    rw [expand]
    exact (prefix_iff P).mpr ⟨marks, shields⟩ _

#print axioms remaining_iff
end CollatzConjecture.Row314BoardPrefixRepresentatives
