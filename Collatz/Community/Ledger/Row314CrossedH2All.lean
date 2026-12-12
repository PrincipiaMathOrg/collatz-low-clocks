import Collatz.Community.Ledger.Row314CrossedH2Classes
import Collatz.Community.Ledger.CrossedKept2533

namespace CollatzConjecture.Row314CrossedH2Kept

/-- Crossed H2 callers `B v q` (v = 13..35) are not Kept at the Middle rank
off the explicit classes of note n-b9c7dc221e. Cells 25 and 33 are
`CrossedKept2533.not_kept25` / `not_kept33` (adriendeliege); the other
cells are `not_kept_v` / `not_kept_off_v` above. -/
theorem crossed_not_kept_13 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨13, by decide⟩ q) :=
  not_kept_13 q
theorem crossed_not_kept_14 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨14, by decide⟩ q) :=
  not_kept_14 q
theorem crossed_not_kept_off_15 (q : ℕ) (off : ¬ (q % 33059881728 = 13506085517 % 33059881728 ∨ q % 892616806656 = 223429532045 % 892616806656 ∨ q % 892616806656 = 322609177229 % 892616806656 ∨ q % 892616806656 = 818507403149 % 892616806656 ∨ q % 967458816 = 699858423 % 967458816)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨15, by decide⟩ q) :=
  not_kept_off_15 q off
theorem crossed_not_kept_16 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨16, by decide⟩ q) :=
  not_kept_16 q
theorem crossed_not_kept_17 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨17, by decide⟩ q) :=
  not_kept_17 q
theorem crossed_not_kept_off_18 (q : ℕ) (off : ¬ (q % 1594323 = 11657 % 1594323 ∨ q % 43046721 = 23408300 % 43046721 ∨ q % 129140163 = 36223310 % 129140163 ∨ q % 129140163 = 100724060 % 129140163 ∨ q % 1162261467 = 270514046 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨18, by decide⟩ q) :=
  not_kept_off_18 q off
theorem crossed_not_kept_off_19 (q : ℕ) (off : ¬ (q % 43046721 = 1730890 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨19, by decide⟩ q) :=
  not_kept_off_19 q off
theorem crossed_not_kept_off_20 (q : ℕ) (off : ¬ (q % 1594323 = 613428 % 1594323 ∨ q % 43046721 = 37528350 % 43046721 ∨ q % 129140163 = 8681838 % 129140163 ∨ q % 129140163 = 36111579 % 129140163 ∨ q % 1162261467 = 486313134 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨20, by decide⟩ q) :=
  not_kept_off_20 q off
theorem crossed_not_kept_21 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨21, by decide⟩ q) :=
  not_kept_21 q
theorem crossed_not_kept_off_22 (q : ℕ) (off : ¬ (q % 43046721 = 39339958 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨22, by decide⟩ q) :=
  not_kept_off_22 q off
theorem crossed_not_kept_23 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨23, by decide⟩ q) :=
  not_kept_23 q
theorem crossed_not_kept_24 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨24, by decide⟩ q) :=
  not_kept_24 q
theorem crossed_not_kept_25 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨25, by decide⟩ q) :=
  CrossedKept2533.not_kept25 q
theorem crossed_not_kept_off_26 (q : ℕ) (off : ¬ (q % 43046721 = 11772124 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨26, by decide⟩ q) :=
  not_kept_off_26 q off
theorem crossed_not_kept_off_27 (q : ℕ) (off : ¬ (q % 43046721 = 21652921 % 43046721 ∨ q % 129140163 = 70574576 % 129140163 ∨ q % 3486784401 = 213000764 % 3486784401 ∨ q % 3486784401 = 987841742 % 3486784401 ∨ q % 3486784401 = 2150103209 % 3486784401)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨27, by decide⟩ q) :=
  not_kept_off_27 q off
theorem crossed_not_kept_off_28 (q : ℕ) (off : ¬ (q % 1594323 = 1303838 % 1594323 ∨ q % 43046721 = 16143731 % 43046721 ∨ q % 129140163 = 44544149 % 129140163 ∨ q % 129140163 = 99403631 % 129140163 ∨ q % 1162261467 = 354105926 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨28, by decide⟩ q) :=
  not_kept_off_28 q off
theorem crossed_not_kept_off_29 (q : ℕ) (off : ¬ (q % 43046721 = 34821528 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨29, by decide⟩ q) :=
  not_kept_off_29 q off
theorem crossed_not_kept_30 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨30, by decide⟩ q) :=
  not_kept_30 q
theorem crossed_not_kept_off_31 (q : ℕ) (off : ¬ (q % 1594323 = 1337211 % 1594323 ∨ q % 43046721 = 30774267 % 43046721 ∨ q % 129140163 = 51152652 % 129140163 ∨ q % 129140163 = 128837448 % 129140163 ∨ q % 1162261467 = 797369382 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨31, by decide⟩ q) :=
  not_kept_off_31 q off
theorem crossed_not_kept_off_32 (q : ℕ) (off : ¬ (q % 129140163 = 48768888 % 129140163 ∨ q % 3486784401 = 1704207603 % 3486784401 ∨ q % 3486784401 = 2091628092 % 3486784401 ∨ q % 3486784401 = 2866469070 % 3486784401)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨32, by decide⟩ q) :=
  not_kept_off_32 q off
theorem crossed_not_kept_off_33 (q : ℕ) (off : ¬ (q % 43046721 = 39147970 % 43046721)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨33, by decide⟩ q) :=
  CrossedKept2533.not_kept33 q (fun h => off h)
theorem crossed_not_kept_off_34 (q : ℕ) (off : ¬ (q % 1594323 = 700621 % 1594323 ∨ q % 43046721 = 20814469 % 43046721 ∨ q % 129140163 = 101240827 % 129140163 ∨ q % 129140163 = 120662026 % 129140163 ∨ q % 1162261467 = 998065906 % 1162261467)) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨34, by decide⟩ q) :=
  not_kept_off_34 q off
theorem crossed_not_kept_35 (q : ℕ) :
    ¬ Row314MiddleFootprints.Kept (Original54Crossed.B ⟨35, by decide⟩ q) :=
  not_kept_35 q

end CollatzConjecture.Row314CrossedH2Kept
