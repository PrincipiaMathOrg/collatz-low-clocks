import Mathlib

namespace CollatzConjecture.DeepWordU7Value

/-- Exact value arithmetic for the deep-word u7 part, which states
`u = 1031897545` with `E < B` and equal labels. The word, `D`,
`alpha`, `rho`, `E`, `B` and label definitions are not supplied in
the part/thread, so they are explicit inputs. Proved exactly: the
factorisation and residue classes of the stated `u`, and its first
shortcut step value. No counterexample to Collatz is claimed: this
is a finite value computation only. -/
theorem u_factorisation : 1031897545 = 5 * 7 * 53 * 556279 := by
  norm_num

theorem u_odd : Odd 1031897545 := by decide

theorem u_mod_9 : 1031897545 % 9 = 7 := by norm_num

theorem u_mod_24 : 1031897545 % 24 = 1 := by norm_num

theorem u_mod_576 : 1031897545 % 576 = 457 := by norm_num

/-- First shortcut step: `(3u + 1) / 2 = 1547846318`, which is
larger than `u` (a single ascent step, not divergence). -/
theorem u_shortcut_step : (3 * 1031897545 + 1) / 2 = 1547846318 := by
  norm_num

theorem u_shortcut_gt : 1031897545 < (3 * 1031897545 + 1) / 2 := by
  norm_num

end CollatzConjecture.DeepWordU7Value
