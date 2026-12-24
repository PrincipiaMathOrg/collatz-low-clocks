import Mathlib

/- Multi-seed menu lower bounds, staged abstract core
(part lean-2c691af753c0).

Pigeonhole core of the helper-count lower bounds: if `n` seeds
each require a helper and distinct seeds require distinct
helpers (an injective assignment on the seed set), then any
menu containing all required helpers has cardinality at least
`n`.  In particular three pairwise-distinct-helper seeds defeat
every menu of cardinality `<= 2`, and four defeat every menu of
cardinality `<= 3`, even if different branches use different
submenus of the fixed menu (submenus only shrink it).

NOT established here: the grade graphs, the 64 physical seeds,
RayPackedForms.forms, distinctness of helpers at z=11000161, and
any transfer to noDivergentOrbit / noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.MenuLowerBoundCore

/-- Injective helper assignment on a seed finset forces any
containing menu to be at least as large as the seed set. -/
theorem menu_card_ge {Seed Helper : Type*} [DecidableEq Helper]
    (seeds : Finset Seed) (assign : Seed → Helper)
    (hinj : Set.InjOn assign seeds) (menu : Finset Helper)
    (hsub : seeds.image assign ⊆ menu) :
    seeds.card ≤ menu.card := by
  calc seeds.card = (seeds.image assign).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ menu.card := Finset.card_le_card hsub

/-- Three seeds with pairwise distinct helpers defeat menus of
cardinality at most 2. -/
theorem three_seeds_defeat_two {Helper : Type*} [DecidableEq Helper]
    (a b c : Helper) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (menu : Finset Helper) (ha : a ∈ menu) (hb : b ∈ menu)
    (hc : c ∈ menu) : 3 ≤ menu.card := by
  have hsub : ({a, b, c} : Finset Helper) ⊆ menu := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset Helper).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Four seeds with pairwise distinct helpers defeat menus of
cardinality at most 3. -/
theorem four_seeds_defeat_three {Helper : Type*} [DecidableEq Helper]
    (a b c d : Helper)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (menu : Finset Helper) (ha : a ∈ menu) (hb : b ∈ menu)
    (hc : c ∈ menu) (hd : d ∈ menu) : 4 ≤ menu.card := by
  have hsub : ({a, b, c, d} : Finset Helper) ⊆ menu := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset Helper).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Submenus cannot help: if branches use submenus of a fixed
menu, every required helper still lies in the fixed menu, so
the lower bound applies to the fixed menu itself. -/
theorem submenu_lower_bound {Seed Helper : Type*} [DecidableEq Helper]
    (seeds : Finset Seed) (assign : Seed → Helper)
    (hinj : Set.InjOn assign seeds) (menu : Finset Helper)
    (hbranch : ∀ s ∈ seeds, ∃ sub ⊆ menu, assign s ∈ sub) :
    seeds.card ≤ menu.card := by
  apply menu_card_ge seeds assign hinj menu
  intro h hh
  simp only [Finset.mem_image] at hh
  obtain ⟨s, hs, rfl⟩ := hh
  obtain ⟨sub, hsub, hmem⟩ := hbranch s hs
  exact hsub hmem

/-- Exact minimum form: a menu that works has cardinality at
least the seed count, so `card <= n - 1` menus never suffice
when `n` distinct helpers are required. -/
theorem no_small_menu {Seed Helper : Type*} [DecidableEq Helper]
    (seeds : Finset Seed) (assign : Seed → Helper)
    (hinj : Set.InjOn assign seeds) (menu : Finset Helper)
    (hsub : seeds.image assign ⊆ menu)
    (hsmall : menu.card < seeds.card) : False :=
  absurd (menu_card_ge seeds assign hinj menu hsub) (by omega)

end CollatzConjecture.MenuLowerBoundCore
