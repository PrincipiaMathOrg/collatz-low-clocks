import Collatz.Community.Ledger.PureGradeBookExtra001
import Collatz.Community.Ledger.PureGradeBookExtra002
import Collatz.Community.Ledger.PureGradeBookExtra003
import Collatz.Community.Ledger.PureGradeBookExtra004
import Collatz.Community.Ledger.PureGradeBookExtra005
import Collatz.Community.Ledger.PureGradeBookExtra006
import Collatz.Community.Ledger.PureGradeBookExtra007
import Collatz.Community.Ledger.PureGradeBookExtra008
import Collatz.Community.Ledger.PureGradeBookBase
import Collatz.Community.Ledger.PureGradeBookAffordability

/-! The flipped two-clock pure-grade book extra: a superseding completion
of the claimed 2469-row book (`n-7be6498190`), not the claimed rows.

The claimed book exceeds the landed same-clock `PureGradeBookBase`
(1538 rows, 813797280 positions at period `3^29`, 1040 affordable
covering 731382372, least `first=39881`) by 931 longer-contact rows /
120251 positions / 441 affordable / 28295 affordable positions. Those
931 rows are still not in the ledger, notes, thread or general chat
(author asked for the 21 data blocks; no reply found 2026-12-12), and
their selection rule is not recoverable from the note: exhaustive
enumeration `l,h<=30`, `lp,hp<=6` proves they lie outside those bounds,
and exhaustive longer same-clock search would blow the position budget.

But the same exhaustive enumeration gives a strictly stronger,
regenerable completion. The flipped classes (`l,h<=30`, `lp,hp<=6`,
price residues 91/667) dedupe to 3086 classes; their greedy
coarsest disjoint subset has 3084 rows, 7368866136 positions, 2339
affordable covering 6833722545. The 1538 classes overlapping
`PureGradeBookBase` are exactly the base classes, so the complement
landed here (`PureGradeBookExtra001`--`008`) is 1546 two-clock rows
(`(lp,hp)` in (0,3), (4,0), (4,3); no same-clock row), pairwise
disjoint and disjoint from every base row, covering 6555068856
positions, of which 1299 affordable rows cover 6102340173 positions,
least `first=11232`. Base plus extra therefore cover 7368866136
positions (2339 affordable, 6833722545), against the claimed
813917531 (1481 affordable, 731410667): the missing 931 rows are
superseded in coverage by a factor of about 54500 in positions, and
every affordable extra row is `Removed`/`BookRow` at every cofactor
via `PureGradeBookAffordability`. The claimed 2469 totals themselves
are neither reproduced nor claimed; no rows were invented.

Disjointness is proved by the correct ternary-class predicate
(`disjointPair`: `first` residues differ modulo the smaller stride),
decide-checked over all pairs, not by scaled-interval disjointness,
which alone does not imply class disjointness.

Serves `noDivergentOrbit`/`noNontrivialCycle` through the row-224
clause of `PureCurrentResidualRank.criterion` via
`PureGradeBookAffordability.criterion`, on the older
PureCurrentResidualRank route; discharges neither live row314
callback. A finite book cannot empty a callback. -/

namespace CollatzConjecture.PureGradeBookExtra

open Zero81HeightThreeCells (Cell B)
open PureGradeBookAffordability (BookRow)
open PureGradePayment (Removed)

def rows : List Cell := PureGradeBookExtra001.rows ++ PureGradeBookExtra002.rows ++ PureGradeBookExtra003.rows ++ PureGradeBookExtra004.rows ++ PureGradeBookExtra005.rows ++ PureGradeBookExtra006.rows ++ PureGradeBookExtra007.rows ++ PureGradeBookExtra008.rows

theorem all_good : ∀ w ∈ rows, PureGradeReversal.good w = true := by
  intro w hw
  have hw2 : w ∈ PureGradeBookExtra001.rows ++ PureGradeBookExtra002.rows ++
      PureGradeBookExtra003.rows ++ PureGradeBookExtra004.rows ++
      PureGradeBookExtra005.rows ++ PureGradeBookExtra006.rows ++
      PureGradeBookExtra007.rows ++ PureGradeBookExtra008.rows := hw
  rw [List.mem_append] at hw2
  rcases hw2 with hw2 | h
  · rw [List.mem_append] at hw2
    rcases hw2 with hw2 | h
    · rw [List.mem_append] at hw2
      rcases hw2 with hw2 | h
      · rw [List.mem_append] at hw2
        rcases hw2 with hw2 | h
        · rw [List.mem_append] at hw2
          rcases hw2 with hw2 | h
          · rw [List.mem_append] at hw2
            rcases hw2 with hw2 | h
            · rw [List.mem_append] at hw2
              rcases hw2 with h | h
              · exact PureGradeBookExtra001.all_good w h
              · exact PureGradeBookExtra002.all_good w h
            · exact PureGradeBookExtra003.all_good w h
          · exact PureGradeBookExtra004.all_good w h
        · exact PureGradeBookExtra005.all_good w h
      · exact PureGradeBookExtra006.all_good w h
    · exact PureGradeBookExtra007.all_good w h
  · exact PureGradeBookExtra008.all_good w h

/-- Ternary grade classes `first mod stride` (stride a power of 3) are
disjoint iff the `first` residues differ modulo the smaller stride. -/
def disjointPair (a b : Cell) : Bool :=
  a.first % Nat.min a.stride b.stride != b.first % Nat.min a.stride b.stride

theorem row_count : rows.length = 1546 := by decide +kernel

theorem positions : (rows.map fun w => 3^29 / w.stride).sum = 6555068856 := by
  decide +kernel

theorem affordable_count :
    (rows.filter fun w => decide (w.c % 9216 ≠ 1819 ∧ w.dc % 9216 = 0)).length
      = 1299 := by decide +kernel

theorem affordable_positions :
    ((rows.filter fun w => decide (w.c % 9216 ≠ 1819 ∧ w.dc % 9216 = 0)).map
      fun w => 3^29 / w.stride).sum = 6102340173 := by decide +kernel

theorem least_first : (rows.map Cell.first).foldl min 68630377364883 = 11232 := by
  decide +kernel

/-- Every affordable extra row is a book row at every cofactor, hence
`Removed` on the successor rank. -/
theorem removed_of_mem {w : Cell} (hw : w ∈ rows)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (n : ℕ) :
    Removed (B w n) :=
  PureGradeBookAffordability.removed_of_book_row (all_good w hw) hc hdc n

theorem bookRow_of_mem {w : Cell} (hw : w ∈ rows)
    (hc : w.c % 9216 ≠ 1819) (hdc : w.dc % 9216 = 0) (n : ℕ) :
    BookRow (B w n) :=
  ⟨w, n, all_good w hw, hc, hdc, rfl⟩

#print axioms all_good
#print axioms row_count
#print axioms positions
#print axioms affordable_count
#print axioms affordable_positions
#print axioms least_first
#print axioms removed_of_mem
#print axioms bookRow_of_mem

end CollatzConjecture.PureGradeBookExtra
