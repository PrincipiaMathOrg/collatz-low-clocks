import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsValidCertificate

/-!
# B17 first certification through `j ≤ 48`: the concrete two-slope-test iff

Closes part `lean-cc7e8bd0014a` (n-08b6c0ba28 §1, definitions of
n-7ec91daf1c).  For `r = 230 + 256 * low + 65536 * t` with `low < 256`,
`S ≥ 26`, `r < 2 ^ S`, either arm (`e = 5`, start `a0 = 1442098 + 4478976 r`;
`e = 7`, start `9 a0 - 1`) and `J ≤ min 48 (11 + S)`:

a valid pruned backward certificate (depth `≤ 10`, `f ≤ 20`, forced
parity of `f`, both visit prunes, both ratios `< 4`) exists at some clock
`j ≤ J` iff some `j ≤ J` passes, with denominators cleared,

* `393218 * 3 ^ (e + o_j) < 4 * 2 ^ (j + 19)`  (`L < 4`), or
* `a_j % 3 = 2` and `393218 * 3 ^ (e + o_j) < 6 * 2 ^ (j + 19)`  (`2L < 12`),

where `a_j = shortcutStep^[j] a0` and `o_j = shortcutOddCount j a0`.

This only composes @jackrichardson's landed
`certThrough_iff_exists_validCertificate_arm{1,2}`
(B17SlopeTestsValidCertificate) with `certThrough_concrete_iff_nat`
(B17SlopeTestsConcreteArm), and restates them in the part's own terms.
The hypotheses `low < 256`, `S ≥ 26`, `r < 2 ^ S` are not needed: the
general forms below hold for every `r ≥ 230`.

Not established here: identification of `ValidCertificate` with the
source program's own traversal / `arm_category` value (`c1 ≤ 3`), and
the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

open CollatzConjecture

/-- The two cleared slope tests at clock `j` for arm exponent `e`
and start `a`. -/
def SlopeTestsAt (e a j : ℕ) : Prop :=
  393218 * 3 ^ (e + shortcutOddCount j a) < 4 * 2 ^ (j + 19) ∨
    ((shortcutStep^[j] a) % 3 = 2 ∧
      393218 * 3 ^ (e + shortcutOddCount j a) < 6 * 2 ^ (j + 19))

theorem slopeTestsAt_iff (e a j : ℕ) :
    SlopeTestsAt e a j ↔
      (393218 * 3 ^ (expOf e a j) < 4 * 2 ^ (j + 19) ∨
        (fwd a j % 3 = 2 ∧
          393218 * 3 ^ (expOf e a j) < 6 * 2 ^ (j + 19))) :=
  Iff.rfl

/-- Arm 1 (`e = 5`), every `r ≥ 230`, `J ≤ min 48 (11 + S)`. -/
theorem validCertificate_iff_slopeTests_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S) :
    (∃ j ≤ J, ValidCertificate 5 (arm1Start r) r S j) ↔
      ∃ j ≤ J, SlopeTestsAt 5 (arm1Start r) j := by
  exact (certThrough_iff_exists_validCertificate_arm1 hr hJ hJS).symm.trans
    (certThrough_concrete_iff_nat _ _ _)

/-- Arm 2 (`e = 7`), every `r ≥ 230`, `J ≤ min 48 (11 + S)`. -/
theorem validCertificate_iff_slopeTests_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S) :
    (∃ j ≤ J, ValidCertificate 7 (arm2Start r) r S j) ↔
      ∃ j ≤ J, SlopeTestsAt 7 (arm2Start r) j := by
  exact (certThrough_iff_exists_validCertificate_arm2 hr hJ hJS).symm.trans
    (certThrough_concrete_iff_nat _ _ _)

/-- Either arm: a valid certificate on arm 1 or on arm 2 through `J`
iff the two slope tests pass on arm 1 or on arm 2 through `J`. -/
theorem validCertificate_iff_slopeTests_either
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48) (hJS : J ≤ 11 + S) :
    ((∃ j ≤ J, ValidCertificate 5 (arm1Start r) r S j) ∨
        (∃ j ≤ J, ValidCertificate 7 (arm2Start r) r S j)) ↔
      ((∃ j ≤ J, SlopeTestsAt 5 (arm1Start r) j) ∨
        (∃ j ≤ J, SlopeTestsAt 7 (arm2Start r) j)) := by
  rw [validCertificate_iff_slopeTests_arm1 hr hJ hJS,
    validCertificate_iff_slopeTests_arm2 hr hJ hJS]

/-- The part's statement, arm 1, in its own parametrisation
`r = 230 + 256 * low + 65536 * t`, `low < 256`, `S ≥ 26`, `r < 2 ^ S`,
`J ≤ min 48 (11 + S)`, with the start and the slope tests written out. -/
theorem part_arm1 {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    (∃ j ≤ J, ValidCertificate 5
        (1442098 + 4478976 * (230 + 256 * low + 65536 * t))
        (230 + 256 * low + 65536 * t) S j) ↔
      ∃ j ≤ J,
        393218 * 3 ^ (5 + shortcutOddCount j
            (1442098 + 4478976 * (230 + 256 * low + 65536 * t))) <
            4 * 2 ^ (j + 19) ∨
          ((shortcutStep^[j]
              (1442098 + 4478976 * (230 + 256 * low + 65536 * t))) % 3 = 2 ∧
            393218 * 3 ^ (5 + shortcutOddCount j
                (1442098 + 4478976 * (230 + 256 * low + 65536 * t))) <
              6 * 2 ^ (j + 19)) :=
  validCertificate_iff_slopeTests_arm1 (by omega)
    (le_trans hJ (min_le_left _ _)) (le_trans hJ (min_le_right _ _))

/-- The part's statement, arm 2 (start `9 a0 - 1`, `e = 7`). -/
theorem part_arm2 {low t S J : ℕ} (_hlow : low < 256) (_hS : 26 ≤ S)
    (_hrS : 230 + 256 * low + 65536 * t < 2 ^ S)
    (hJ : J ≤ min 48 (11 + S)) :
    (∃ j ≤ J, ValidCertificate 7
        (9 * (1442098 + 4478976 * (230 + 256 * low + 65536 * t)) - 1)
        (230 + 256 * low + 65536 * t) S j) ↔
      ∃ j ≤ J,
        393218 * 3 ^ (7 + shortcutOddCount j
            (9 * (1442098 + 4478976 * (230 + 256 * low + 65536 * t)) - 1)) <
            4 * 2 ^ (j + 19) ∨
          ((shortcutStep^[j]
              (9 * (1442098 + 4478976 * (230 + 256 * low + 65536 * t)) - 1))
              % 3 = 2 ∧
            393218 * 3 ^ (7 + shortcutOddCount j
                (9 * (1442098 + 4478976 * (230 + 256 * low + 65536 * t)) - 1)) <
              6 * 2 ^ (j + 19)) :=
  validCertificate_iff_slopeTests_arm2 (by omega)
    (le_trans hJ (min_le_left _ _)) (le_trans hJ (min_le_right _ _))

end B17SlopeTests

#print axioms B17SlopeTests.validCertificate_iff_slopeTests_arm1
#print axioms B17SlopeTests.validCertificate_iff_slopeTests_arm2
#print axioms B17SlopeTests.validCertificate_iff_slopeTests_either
#print axioms B17SlopeTests.part_arm1
#print axioms B17SlopeTests.part_arm2
