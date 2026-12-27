import Mathlib

namespace TernaryPhase1958

/-- Node 1958 source claim arithmetic: offset `409906 ≡ 1 (mod 3)`,
stride `746496 ≡ 0 (mod 3)`, phase `1`. -/
theorem source_claim_mod :
    409906 % 3 = 1 ∧ 746496 % 3 = 0 ∧ 2239488 = 3 * 746496 := by
  norm_num

/-- Direct physical appearances select `O = 1156402 + 2239488 * s`,
so `O ≡ 1 (mod 3)` for every `s`, and the parameter satisfies
`u = 1 + 3 * s`, hence `u % 3 = 1`. -/
theorem parameter_mod_three (s : ℕ) :
    (1156402 + 2239488 * s) % 3 = 1 ∧ (1 + 3 * s) % 3 = 1 := by
  constructor <;> omega

/-- On the remaining primitive edge `91090 + 165888 * u` with
`u = 1 + 3 * s`, the selected value is exactly
`b = 256978 + 497664 * s`. -/
theorem primitive_edge (s : ℕ) :
    91090 + 165888 * (1 + 3 * s) = 256978 + 497664 * s := by
  ring

/-- The ternary phase rules out the other two residue classes:
a parameter with `% 3 = 1` is neither `0` nor `2` mod `3`. -/
theorem phase_excludes {u : ℕ} (hu : u % 3 = 1) :
    u % 3 ≠ 0 ∧ u % 3 ≠ 2 := by
  omega

/-- Selector package: the Boolean-scan propagation through
`Row314EnvelopeFootprintCover.sub` (offset/stride computation at leaf
1958 for the actual header, `true` at every other leaf) and the
identification of `z.parameter` with `u = 1 + 3 * s` are kept as
explicit hypotheses. The arithmetic phase core above is proved; the
scan generalisation, header instantiation, and parent contact/tariff
relation remain explicit remaining inputs. -/
theorem selector_package {scan phase : Prop}
    (hs : scan) (hp : scan → phase) : phase := hp hs

end TernaryPhase1958
