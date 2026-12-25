import Mathlib
import Collatz.Community.Ledger.B19MeetCriterion

/-!
# Joint B19 catalogue zero-hit assembly (stage 3 design)

Source: delegate `lean-3441c5cdd640`; stage 1
`B19Survivor.lean` (land `16e0c888`), stage 2
`B19MeetCriterion.lean` (land `af2621d1`). This file is
the abstract assembly the enumeration/catalogue stages
feed: if every gate in an explicit finite catalogue
fails the stage-2 gcd test against a founder form
`A + M * u`, then no gate in the catalogue is hit; and
if an occurrence node in an explicit list satisfies a
property that every non-survivor node in the list fails,
the occurrence is the survivor. The catalogue and
occurrence lists themselves enter only as hypotheses.

Not proved: that the 11 occurrence nodes are complete,
that the Keep catalogue has 11618 gates, that ten
incidences have zero hits, sole-survivor uniqueness on
the actual data, the exclusion, or MarkedRows i=18.
Mirror: `audit/verify_lean_f_b19_catalogue.py` ALL PASS.
No axioms beyond the standard ones.
-/

namespace CollatzConjecture.B19CatalogueZeroHit

open CollatzConjecture.B19MeetCriterion

/-- Finite catalogue zero-hit assembly: a gate is a pair
`(c, d)` for the affine form `c + d * v`. If every gate
in the explicit list fails the gcd test against the
founder form `A + M * u`, no gate is hit. -/
theorem catalogue_no_hit {A M : ℤ} {gates : List (ℤ × ℤ)}
    (hfail : ∀ g ∈ gates,
      ¬ (Int.gcd M g.2 : ℤ) ∣ g.1 - A) :
    ∀ g ∈ gates, ∀ u v : ℤ, A + M * u ≠ g.1 + g.2 * v := by
  intro g hg u v
  exact no_hit_of_not_dvd (hfail g hg) u v

/-- Contrapositive form: if some gate in the catalogue
is hit, that gate passes the gcd test. This is the form
used to extract a surviving gate from a hit. -/
theorem exists_gate_passes_of_hit {A M : ℤ}
    {gates : List (ℤ × ℤ)} {g : ℤ × ℤ} (_hg : g ∈ gates)
    {u v : ℤ} (hhit : A + M * u = g.1 + g.2 * v) :
    (Int.gcd M g.2 : ℤ) ∣ g.1 - A := by
  exact keep_hit_iff.mp ⟨u, v, hhit⟩

/-- Survivor-only assembly over an explicit occurrence
list: if `x` is in the list, satisfies `Q`, and every
non-survivor node in the list fails `Q`, then `x` is
the survivor. -/
theorem eq_survivor_of_mem {nodes : List ℕ} {s x : ℕ}
    {Q : ℕ → Prop} (hx : x ∈ nodes) (hQx : Q x)
    (hfail : ∀ n ∈ nodes, n ≠ s → ¬ Q n) :
    x = s := by
  by_contra hne
  exact hfail x hx hne hQx

/-- The ten non-survivor occurrence nodes, as explicit
data. Completeness of the 11-node list is NOT proved
here; this only pins the count used by the assembly. -/
theorem nonSurvivorNodes_length :
    (occurrenceNodes.filter (fun n => n ≠ 2526)).length
      = 10 := by
  decide

end CollatzConjecture.B19CatalogueZeroHit
