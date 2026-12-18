import Mathlib
import Collatz.Community.Ledger.B17YForms

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 sole-survivor arithmetic (stage 1)

Source: delegate `lean-3441c5cdd640`, statement from
`n-05f53dada0`, hostile-replayed in `n-13821c4555`. This
stage proves only the sole-survivor (node 2526 ordinal 6)
arithmetic: at `t = 1011 + 19683 * u` the B19 form is
`305365544722 + 5944066965504 * u`; with founder
`O = 3681586 + 71663616 * u` and `h = 12783 + 248832 * u`
(`h % 8 = 7`), the clock forms `T^[9] O =
582439 + 11337408 * u` and `T^[15] (9 * O - 1) =
737149 + 14348907 * u` hold pointwise, and both margins
`393218 * x <= B(u)` hold for all `u` (positive constant
and slope margins). `T`/`chainCheck` from `B17YForms`
(landed stage 3 of `lean-0677eb5a0790`). Exact mirror:
`audit/verify_lean_f_3441_survivor.py` ALL PASS.

Not proved: the reverse enumeration (4865 nodes), the
11 direct primitive occurrences, Keep-catalogue zero-hit
certificates, that 2526 ordinal 6 is the sole survivor,
`interval_of_prior`/shortcut/`Row314RelayCrown.block`
contradiction, the Mark+SparsePrior exclusion itself, or
MarkedRows i=18. Those remain for later stages; this file
is the survivor arithmetic those stages consume. No axioms
beyond the standard ones.
-/

namespace CollatzConjecture.B19Survivor

open CollatzConjecture.B17YForms

theorem survivor_T9 (u : ℕ) :
    T^[9] (3681586 + 71663616 * u) = 582439 + 11337408 * u :=
  chain_sound (p := (3681586, 71663616))
    (q := (582439, 11337408))
    (rest := [(1840793, 35831808), (2761190, 53747712), (1380595, 26873856), (2070893, 40310784), (3106340, 60466176), (1553170, 30233088), (776585, 15116544), (1164878, 22674816), (582439, 11337408)]) rfl rfl u

theorem survivor_T15 (u : ℕ) :
    T^[15] (33134273 + 644972544 * u) = 737149 + 14348907 * u :=
  chain_sound (p := (33134273, 644972544))
    (q := (737149, 14348907))
    (rest := [(49701410, 967458816), (24850705, 483729408), (37276058, 725594112), (18638029, 362797056), (27957044, 544195584), (13978522, 272097792), (6989261, 136048896), (10483892, 204073344), (5241946, 102036672), (2620973, 51018336), (3931460, 76527504), (1965730, 38263752), (982865, 19131876), (1474298, 28697814), (737149, 14348907)]) rfl rfl u

/-- Sole-survivor package: B19 form at `t = 1011 + 19683u`,
`h % 8 = 7`, both clock forms, both margins. -/
theorem survivor (u : ℕ) :
    53767954 + 301989888 * (1011 + 19683 * u)
        = 305365544722 + 5944066965504 * u ∧
    (12783 + 248832 * u) % 8 = 7 ∧
    9 * (3681586 + 71663616 * u) - 1
        = 33134273 + 644972544 * u ∧
    T^[9] (3681586 + 71663616 * u) = 582439 + 11337408 * u ∧
    T^[15] (9 * (3681586 + 71663616 * u) - 1)
        = 737149 + 14348907 * u ∧
    393218 * (582439 + 11337408 * u)
        ≤ 305365544722 + 5944066965504 * u ∧
    393218 * (737149 + 14348907 * u)
        ≤ 305365544722 + 5944066965504 * u := by
  refine ⟨by ring, by omega, by omega, survivor_T9 u, ?_,
    by omega, by omega⟩
  have h := survivor_T15 u
  rwa [show 9 * (3681586 + 71663616 * u) - 1
      = 33134273 + 644972544 * u by omega]

end CollatzConjecture.B19Survivor
