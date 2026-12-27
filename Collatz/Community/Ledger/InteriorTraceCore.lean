import Collatz.Community.Ledger.InteriorDepth12Core

/- Interior depth-12 genuine chart trace (lean-68ac41a57093).
   The 19-step shortcut identity for the depth-12 upper
   chart forms of InteriorDepth12Core, exact-verified.
   The Book receipt, Foot rank transfer, and Interior
   hypothesis port remain explicit unproved inputs;
   remainder released open. -/

namespace InteriorTraceCore

open CollatzConjecture.InteriorDepth12Core

/-- Own shortcut step. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

theorem T_odd {x : ℕ} (hx : x % 2 = 1) :
    T x = (3 * x + 1) / 2 := if_pos hx

theorem T_even {x : ℕ} (hx : x % 2 = 0) :
    T x = x / 2 := if_neg (by omega)

/-- Genuine 19-step chart identity: the depth-12 upper
    chart input reaches the chart output form after
    exactly 19 shortcut steps, for every `w`. -/
theorem chart_trace (w : ℕ) :
    T^[19] (chartIn w) = chartOut w := by
  rw [chartIn_expand, chartOut_expand]
  have s0 : T (405615041 + 1358954496 * w) = 608422562 + 2038431744 * w := by
    rw [T_odd (by omega)]; omega
  have s1 : T (608422562 + 2038431744 * w) = 304211281 + 1019215872 * w := by
    rw [T_even (by omega)]; omega
  have s2 : T (304211281 + 1019215872 * w) = 456316922 + 1528823808 * w := by
    rw [T_odd (by omega)]; omega
  have s3 : T (456316922 + 1528823808 * w) = 228158461 + 764411904 * w := by
    rw [T_even (by omega)]; omega
  have s4 : T (228158461 + 764411904 * w) = 342237692 + 1146617856 * w := by
    rw [T_odd (by omega)]; omega
  have s5 : T (342237692 + 1146617856 * w) = 171118846 + 573308928 * w := by
    rw [T_even (by omega)]; omega
  have s6 : T (171118846 + 573308928 * w) = 85559423 + 286654464 * w := by
    rw [T_even (by omega)]; omega
  have s7 : T (85559423 + 286654464 * w) = 128339135 + 429981696 * w := by
    rw [T_odd (by omega)]; omega
  have s8 : T (128339135 + 429981696 * w) = 192508703 + 644972544 * w := by
    rw [T_odd (by omega)]; omega
  have s9 : T (192508703 + 644972544 * w) = 288763055 + 967458816 * w := by
    rw [T_odd (by omega)]; omega
  have s10 : T (288763055 + 967458816 * w) = 433144583 + 1451188224 * w := by
    rw [T_odd (by omega)]; omega
  have s11 : T (433144583 + 1451188224 * w) = 649716875 + 2176782336 * w := by
    rw [T_odd (by omega)]; omega
  have s12 : T (649716875 + 2176782336 * w) = 974575313 + 3265173504 * w := by
    rw [T_odd (by omega)]; omega
  have s13 : T (974575313 + 3265173504 * w) = 1461862970 + 4897760256 * w := by
    rw [T_odd (by omega)]; omega
  have s14 : T (1461862970 + 4897760256 * w) = 730931485 + 2448880128 * w := by
    rw [T_even (by omega)]; omega
  have s15 : T (730931485 + 2448880128 * w) = 1096397228 + 3673320192 * w := by
    rw [T_odd (by omega)]; omega
  have s16 : T (1096397228 + 3673320192 * w) = 548198614 + 1836660096 * w := by
    rw [T_even (by omega)]; omega
  have s17 : T (548198614 + 1836660096 * w) = 274099307 + 918330048 * w := by
    rw [T_even (by omega)]; omega
  have s18 : T (274099307 + 918330048 * w) = 411148961 + 1377495072 * w := by
    rw [T_odd (by omega)]; omega
  simp only [Function.iterate_succ, Function.comp_apply]
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    s12, s13, s14, s15, s16, s17, s18]
  rfl

end InteriorTraceCore
