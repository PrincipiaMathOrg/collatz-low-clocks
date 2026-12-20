import Mathlib

namespace CollatzConjecture.RowsShieldPhaseExclusion

/-- Finite Transition-phase exclusion, abstract core of note
n-c052900c2a: if a Shield Source line in rows (2,1)-(2,9) can
only occur at Transition phase 1, 2, 3 or 4 (catalogue input,
explicit hypothesis), then no such Source occurs at any other
phase.  The catalogue identification itself is not proved here. -/
theorem no_shield_source_outside_phases
    (ShieldSource : ℕ → Prop)
    (hphase : ∀ p : ℕ, ShieldSource p → p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4)
    {p : ℕ} (hp : p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 4) :
    ¬ ShieldSource p := by
  intro h
  rcases hphase p h with rfl | rfl | rfl | rfl
  · exact hp.1 rfl
  · exact hp.2.1 rfl
  · exact hp.2.2.1 rfl
  · exact hp.2.2.2 rfl

/-- Row (2,1) refinement from the note: the one-step phase-1234
Shield lines in row (2,1) have `u ≡ 2 [MOD 4]` (catalogue input,
explicit hypothesis), so no row-(2,1) Shield Source has
`u % 4 ≠ 2`. -/
theorem row21_u_mod_four
    (ShieldSource21 : ℕ → Prop)
    (hu : ∀ u : ℕ, ShieldSource21 u → u % 4 = 2)
    {u : ℕ} (h : u % 4 ≠ 2) :
    ¬ ShieldSource21 u :=
  fun hs => h (hu u hs)

/-- DirectImages finite count from the note: 7 (row 2,1) + 35
(row 2,2) + 1 (row 2,4) = 43 finite gate lines in total. -/
theorem direct_images_total : 7 + 35 + 1 = 43 := by norm_num

/-- Mark catalogue line total from the note:
5508 + 14719 + 1950 + 477 + 849 + 324 + 102 + 210 + 95 = 24234. -/
theorem mark_lines_total :
    5508 + 14719 + 1950 + 477 + 849 + 324 + 102 + 210 + 95 = 24234 := by
  norm_num

/-- Density complement: if the marked density in row (2,2) is at
most 189/1000 (the note's `<= 18.9%`, explicit hypothesis), then
the unmarked proportion is at least 811/1000. -/
theorem unmarked_density_ge
    (marked : ℚ) (h : marked ≤ 189 / 1000) :
    811 / 1000 ≤ 1 - marked := by
  linarith

/-- Source exclusion outside the finite lines, conditional form:
if every Source parent in rows (2,1)-(2,9) lies on a Shield or
Mark catalogue line (finite superset input, explicit hypothesis),
then a parent on neither line is not a Source parent; the
exact Edge/CheapSix and Keep/Paid/Local filters remain to be
enumerated, so this is a superset exclusion only. -/
theorem no_source_outside_catalogue
    (Source ShieldLine MarkLine : ℕ → Prop)
    (hsuper : ∀ x : ℕ, Source x → ShieldLine x ∨ MarkLine x)
    {x : ℕ} (h1 : ¬ ShieldLine x) (h2 : ¬ MarkLine x) :
    ¬ Source x := by
  intro hs
  rcases hsuper x hs with h | h
  · exact h1 h
  · exact h2 h

end CollatzConjecture.RowsShieldPhaseExclusion
