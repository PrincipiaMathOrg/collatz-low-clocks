/-!
Two-case budget-40 phase-six selector check
(part `lean-491da27b1dc9`, triage classification `n-0b16f3c3b0`,
findings `n-0d69c678e5`, ryansandford).

Selector layer only, standalone with no imports: for rows `r = 0..10`
and ratio addresses `j mod 2^16`,

  selector r j = (18, 21)  if r = 0 and j % 32 = 30,
                 (21, 19)  otherwise,

with worst clock sum 40, exactly 2048 exceptional addresses among
720896, selected-sum total `40 * 720896 - 2048`, and 16 low-bit
dyadic leaves (6 in row 0, one per row `r ≥ 1`).

Explicit remaining inputs, not proved here: the direct/terminal
contact enumeration itself (in `n-0d69c678e5`: `(21,19)` covers every
non-exceptional address and `(18,21)` covers all 32 exceptional
residue classes in row 0), its identification with
`MixedPhaseSixJoint.Contact`/`family` at unchanged rank `R`, and
preservation of the full `(21,21)` union
(`MixedPhaseSixJoint.Covered`) for every admitted cofactor.  Those
enter only through the explicit `Covers`/`Full` hypotheses of
`all_covered_of_covers` / `selector_and_full_of_covers`.  This file
alone discharges neither callback and does not prove Collatz.
-/

namespace PhaseSixTwoCaseSelector

/-- The two-case selector: exceptional option `(18,21)` exactly on
row 0 addresses `j ≡ 30 (mod 32)`, main option `(21,19)` elsewhere. -/
def selector (r j : Nat) : Nat × Nat :=
  if r = 0 ∧ j % 32 = 30 then (18, 21) else (21, 19)

theorem selector_exceptional {j : Nat} (hj : j % 32 = 30) :
    selector 0 j = (18, 21) := by
  simp [selector, hj]

theorem selector_other {r j : Nat} (h : ¬ (r = 0 ∧ j % 32 = 30)) :
    selector r j = (21, 19) := by
  simp [selector, h]

theorem selector_eq_exceptional_iff {r j : Nat} :
    selector r j = (18, 21) ↔ r = 0 ∧ j % 32 = 30 := by
  by_cases h : r = 0 ∧ j % 32 = 30
  · simp [selector, h]
  · simp [selector, h]

theorem selector_mem (r j : Nat) :
    selector r j = (18, 21) ∨ selector r j = (21, 19) := by
  by_cases h : r = 0 ∧ j % 32 = 30
  · exact Or.inl (by simp [selector, h])
  · exact Or.inr (by simp [selector, h])

/-- Both clocks respect the cap 21. -/
theorem selector_caps (r j : Nat) :
    (selector r j).1 ≤ 21 ∧ (selector r j).2 ≤ 21 := by
  rcases selector_mem r j with h | h <;> rw [h] <;> decide

/-- Worst selected clock sum is the budget 40; the exceptional
option has sum 39. -/
theorem selector_sum_le (r j : Nat) :
    (selector r j).1 + (selector r j).2 ≤ 40 := by
  rcases selector_mem r j with h | h <;> rw [h] <;> decide

theorem selector_sum_exceptional {j : Nat} (hj : j % 32 = 30) :
    (selector 0 j).1 + (selector 0 j).2 = 39 := by
  simp [selector_exceptional hj]

theorem selector_sum_other {r j : Nat} (h : ¬ (r = 0 ∧ j % 32 = 30)) :
    (selector r j).1 + (selector r j).2 = 40 := by
  simp [selector_other h]

/-- Total addresses: 11 rows of `2^16`. -/
theorem addresses_eq : 11 * 65536 = 720896 := by decide

/-- Exceptional addresses in row 0: exactly 2048 of 65536. -/
theorem exceptional_count :
    ((List.range 65536).filter (fun j => j % 32 = 30)).length = 2048 := by
  decide +kernel

/-- Selected-sum total over all addresses, from the exceptional
count: 2048 addresses at sum 39, the rest at sum 40. -/
theorem selected_sum_total :
    2048 * 39 + (720896 - 2048) * 40 = 40 * 720896 - 2048 := by decide

/-- Row-0 low-bit dyadic leaf sizes: `j` odd, `j ≡ 0 (mod 4)`,
`j ≡ 2 (mod 8)`, `j ≡ 6 (mod 16)`, `j ≡ 14 (mod 32)`,
`j ≡ 30 (mod 32)`. -/
def row0LeafSizes : List Nat := [32768, 16384, 8192, 4096, 2048, 2048]

theorem row0LeafSizes_sum :
    row0LeafSizes.foldl (· + ·) 0 = 65536 := by decide

theorem leaf_count : row0LeafSizes.length + 10 = 16 := by decide

/-- The selector is constant on the exceptional leaf and on every
non-exceptional address; in particular no row `r ≥ 1` address and
no row-0 address off the `30 mod 32` leaf uses `(18,21)`. -/
theorem selector_row_pos {r j : Nat} (hr : 1 ≤ r) :
    selector r j = (21, 19) := by
  apply selector_other
  rintro ⟨h0, -⟩
  omega

/-- Abstract Covers consumer: if the main option covers every
non-exceptional address and the exceptional option covers every
exceptional row-0 address (the enumeration content of
`n-0d69c678e5`, here an explicit hypothesis), then the selector
covers every address. -/
theorem all_covered_of_covers
    {Covers : Nat × Nat → Nat → Nat → Prop}
    (hmain : ∀ r j, ¬ (r = 0 ∧ j % 32 = 30) → Covers (21, 19) r j)
    (hexc : ∀ j, j % 32 = 30 → Covers (18, 21) 0 j) :
    ∀ r j, Covers (selector r j) r j := by
  intro r j
  by_cases h : r = 0 ∧ j % 32 = 30
  · obtain ⟨rfl, hj⟩ := h
    simp [selector_exceptional hj]
    exact hexc j hj
  · simp [selector_other h]
    exact hmain r j h

/-- Preservation packaging: selector coverage does not replace the
full `(21,21)` union; both are retained side by side. -/
theorem selector_and_full_of_covers
    {Covers : Nat × Nat → Nat → Nat → Prop} {Full : Nat → Nat → Prop}
    (hmain : ∀ r j, ¬ (r = 0 ∧ j % 32 = 30) → Covers (21, 19) r j)
    (hexc : ∀ j, j % 32 = 30 → Covers (18, 21) 0 j)
    (hfull : ∀ r j, Full r j) :
    ∀ r j, Covers (selector r j) r j ∧ Full r j := by
  intro r j
  exact ⟨all_covered_of_covers hmain hexc r j, hfull r j⟩

#print axioms selector_exceptional
#print axioms selector_eq_exceptional_iff
#print axioms selector_sum_le
#print axioms exceptional_count
#print axioms selected_sum_total
#print axioms all_covered_of_covers
#print axioms selector_and_full_of_covers

end PhaseSixTwoCaseSelector
