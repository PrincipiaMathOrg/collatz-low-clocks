import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Ring

/-!
# AP-free Source exclusion equivalence (abstract core)

Formalizes jackrichardson's note `n-4e49dc3c00` abstractly.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

Plain meaning.  Let `U` be a set of natural numbers (in the application
`U = {h | Row314ResidualBuyerRank.Source h}`, the unpaid "Source" cases)
and call `U` AP-free if it contains no infinite arithmetic progression
`a, a+d, a+2d, ...` with `d > 0` (the note's diagonal/menu progression
in particular contains such a progression, and everything also holds
for 3-term-AP-free, formalized alongside).  The exclusion statement
`(X)  ¬(U.Nonempty ∧ APFree U)` then has exactly the following strength:

* if `APFree U` is already known -- in the application this is what the
  menu bridge `(B)` (menu-paid implies not Source, `n-38a26a264a`)
  would supply -- then `(X)` is equivalent to `U` being empty, hence,
  given the landed `source_empty_iff_open_steps` and the open-steps /
  callback equivalence as explicit hypotheses, equivalent to
  `NoNontrivialCycle ∧ NoDivergentOrbit`.  So excluding a nonempty
  AP-free Source set is Collatz-strength modulo `(B)`, not a cheaper
  lemma;
* without `APFree U`, `(X)` does not imply emptiness: `U = univ`
  satisfies `(X)` (it contains progressions) and is nonempty;
* pointwise fields cannot shrink the target: a nonempty AP-free subset
  of `U` exists iff `U` is nonempty (a singleton is AP-free), and more
  generally a nonempty AP-free set all of whose points satisfy a
  pointwise predicate `P` exists iff some point satisfies `P`.  So
  "AP-free plus every Source field at every point" characterizes
  exactly the AP-free subsets of the Source set, nothing smaller.

Connection to Collatz: with `U = {h | Row314ResidualBuyerRank.Source h}`,
`(X) + (B)` is equivalent, via the landed emptiness/open-steps theorem
(used here only as an explicit hypothesis), to the conjunction of the
two row-314 callbacks; pointwise semantic fields plus AP-freeness
cannot exclude a nonempty Source subset.  Remaining explicit links:
the menu bridge `(B)` itself (delegated separately), AP-freeness of
the actual Source set under `(B)`, identification of `U`/`P` with the
actual Source predicate and its fields, and the landed
emptiness/open-steps/callback equivalences.  Neither callback is
discharged and Collatz is not proved.
-/

namespace APFreeSourceExclusion

/-- `U` contains no infinite arithmetic progression `a + d * k`
(`k = 0, 1, 2, ...`) with positive difference `d`. -/
def APFree (U : Set ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ k : ℕ, a + d * k ∈ U

/-- `U` contains no 3-term arithmetic progression `x < y < z` with
`x + z = 2 * y`. -/
def ThreeTermAPFree (U : Set ℕ) : Prop :=
  ∀ x y z : ℕ, x ∈ U → y ∈ U → z ∈ U → x < y → y < z → x + z ≠ 2 * y

theorem apFree_empty : APFree (∅ : Set ℕ) := by
  intro a d _ h
  exact h 0

theorem threeTermAPFree_empty : ThreeTermAPFree (∅ : Set ℕ) := by
  intro x _ _ hx
  simp at hx

/-- Singletons are AP-free: a progression with `d > 0` takes the two
distinct values `a` and `a + d`. -/
theorem apFree_singleton (h : ℕ) : APFree ({h} : Set ℕ) := by
  intro a d hd hall
  have h0 : a = h := by
    have := hall 0
    simpa using this
  have h1 : a + d = h := by
    have := hall 1
    simpa using this
  omega

theorem threeTermAPFree_singleton (h : ℕ) :
    ThreeTermAPFree ({h} : Set ℕ) := by
  intro x y z hx hy _ hxy _
  rw [Set.mem_singleton_iff] at hx hy
  omega

/-- AP-freeness is hereditary: subsets of an AP-free set are AP-free.
Hence subsets inherit any pointwise fields of the ambient set. -/
theorem apFree_subset {A U : Set ℕ} (hAU : A ⊆ U) (hU : APFree U) :
    APFree A :=
  fun a d hd hall => hU a d hd (fun k => hAU (hall k))

theorem threeTermAPFree_subset {A U : Set ℕ} (hAU : A ⊆ U)
    (hU : ThreeTermAPFree U) : ThreeTermAPFree A :=
  fun x y z hx hy hz => hU x y z (hAU hx) (hAU hy) (hAU hz)

/-- Part (1) of the part goal: once `APFree U` is known, the exclusion
statement `(X)` is equivalent to `U` not being nonempty. -/
theorem exclusion_iff_not_nonempty_of_apFree {U : Set ℕ} (hU : APFree U) :
    (¬ (U.Nonempty ∧ APFree U)) ↔ ¬ U.Nonempty := by
  constructor
  · intro hX hne
    exact hX ⟨hne, hU⟩
  · intro hne h
    exact hne h.1

/-- The same with emptiness phrased as `U = ∅`. -/
theorem exclusion_iff_eq_empty_of_apFree {U : Set ℕ} (hU : APFree U) :
    (¬ (U.Nonempty ∧ APFree U)) ↔ U = ∅ := by
  rw [exclusion_iff_not_nonempty_of_apFree hU,
    Set.not_nonempty_iff_eq_empty]

/-- Part (2) of the part goal: given AP-freeness of `U` (in the
application supplied by the menu bridge `(B)`), the landed
`source_empty_iff_open_steps` equivalence `U = ∅ ↔ OpenSteps`, and
`OpenSteps ↔ Callback` (in the application
`Callback = NoNontrivialCycle ∧ NoDivergentOrbit`), the exclusion
statement `(X)` is equivalent to the callback conjunction.  The two
landed equivalences are explicit hypotheses here, not reproved. -/
theorem exclusion_iff_callback_of_apFree {U : Set ℕ}
    {OpenSteps Callback : Prop} (hU : APFree U)
    (hempty : U = ∅ ↔ OpenSteps) (hsteps : OpenSteps ↔ Callback) :
    (¬ (U.Nonempty ∧ APFree U)) ↔ Callback := by
  rw [exclusion_iff_eq_empty_of_apFree hU]
  exact hempty.trans hsteps

/-- Without AP-freeness, `(X)` alone does not imply emptiness:
`U = univ` satisfies `(X)` because it contains progressions, yet is
nonempty.  So the AP-free input (bridge `(B)`) is essential. -/
theorem exclusion_not_implies_empty :
    ∃ U : Set ℕ, (¬ (U.Nonempty ∧ APFree U)) ∧ U.Nonempty := by
  refine ⟨Set.univ, ?_, ⟨0, Set.mem_univ 0⟩⟩
  rintro ⟨_, hfree⟩
  exact hfree 0 1 (by norm_num) (fun k => Set.mem_univ _)

/-- Part (3) of the part goal: a nonempty AP-free subset of `U` exists
iff `U` is nonempty -- take a singleton.  Hence AP-freeness plus
pointwise Source fields characterize exactly the AP-free subsets of
the Source set and nothing smaller. -/
theorem exists_nonempty_apFree_subset_iff {U : Set ℕ} :
    (∃ A : Set ℕ, A.Nonempty ∧ A ⊆ U ∧ APFree A) ↔ U.Nonempty := by
  constructor
  · rintro ⟨A, ⟨h, hh⟩, hAU, -⟩
    exact ⟨h, hAU hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨{h}, ⟨h, rfl⟩, Set.singleton_subset_iff.mpr hh,
      apFree_singleton h⟩

/-- Pointwise-field form: for any pointwise predicate `P` (in the
application, the conjunction of the semantic Source fields at `h`), a
nonempty AP-free set all of whose points satisfy `P` exists iff some
point satisfies `P`.  No argument using only "AP-free" and pointwise
fields can exclude a nonempty such set without excluding every
`P`-point. -/
theorem exists_nonempty_apFree_pointwise_iff {P : ℕ → Prop} :
    (∃ A : Set ℕ, A.Nonempty ∧ (∀ h ∈ A, P h) ∧ APFree A) ↔
      ∃ h, P h := by
  constructor
  · rintro ⟨A, ⟨h, hh⟩, hP, -⟩
    exact ⟨h, hP h hh⟩
  · rintro ⟨h, hh⟩
    refine ⟨{h}, ⟨h, rfl⟩, ?_, apFree_singleton h⟩
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    rwa [hg]

/-- 3-term form of part (3): singletons are also 3-term-AP-free, so the
same characterization holds in that sense. -/
theorem exists_nonempty_threeTermAPFree_subset_iff {U : Set ℕ} :
    (∃ A : Set ℕ, A.Nonempty ∧ A ⊆ U ∧ ThreeTermAPFree A) ↔
      U.Nonempty := by
  constructor
  · rintro ⟨A, ⟨h, hh⟩, hAU, -⟩
    exact ⟨h, hAU hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨{h}, ⟨h, rfl⟩, Set.singleton_subset_iff.mpr hh,
      threeTermAPFree_singleton h⟩

#print axioms apFree_empty
#print axioms threeTermAPFree_empty
#print axioms apFree_singleton
#print axioms threeTermAPFree_singleton
#print axioms apFree_subset
#print axioms threeTermAPFree_subset
#print axioms exclusion_iff_not_nonempty_of_apFree
#print axioms exclusion_iff_eq_empty_of_apFree
#print axioms exclusion_iff_callback_of_apFree
#print axioms exclusion_not_implies_empty
#print axioms exists_nonempty_apFree_subset_iff
#print axioms exists_nonempty_apFree_pointwise_iff
#print axioms exists_nonempty_threeTermAPFree_subset_iff

end APFreeSourceExclusion
