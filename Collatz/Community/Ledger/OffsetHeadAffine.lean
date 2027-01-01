import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting

/-!
# Offset head affine forms and t = 16 meeting class

Source: thinking-e note `n-3e01e17412`, delegate
`lean-c49d138e79ee`. For `B = 2098 + 2304 * q`, the first
eight shortcut steps are affine in `q`:
`shortcutStep^[8] B = 729 * q + 665` and
`shortcutStep^[8] (9 * B - 1) = 6561 * q + 5975`
(hence `Y8 = 9 * X8 - 10`, the pair-walk initial state
`(k, m) = (0, -10)` at `t = 8` in the `n-6e1bb3e76e`
normalization). Also the `t = 16` meeting class
`q = 137 mod 256`: both sides reach `19683 * k + 10604`.

Not proved: density / hitting probability, completeness of
the `t = 16` class list (paper/script), Merged/Paid/Source
consequences (those need the `lean-6bcaea3579df` general
form), S cover / StepOnS, or Collatz. No axioms beyond the
standard ones.
-/

namespace CollatzConjecture.OffsetHeadAffine

open CollatzConjecture.QBDirectMeeting

theorem head8 (q : ℕ) :
    shortcutStep^[8] (2098 + 2304 * q) = 729 * q + 665 ∧
    shortcutStep^[8] (9 * (2098 + 2304 * q) - 1)
      = 6561 * q + 5975 := by
  constructor
  · have arg_eq : 2098 + 2304 * q = 2304 * q + 2098 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (2304 * q + 2098) = 1152 * q + 1049 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (1152 * q + 1049) = 1728 * q + 1574 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (1728 * q + 1574) = 864 * q + 787 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (864 * q + 787) = 1296 * q + 1181 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (1296 * q + 1181) = 1944 * q + 1772 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (1944 * q + 1772) = 972 * q + 886 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (972 * q + 886) = 486 * q + 443 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (486 * q + 443) = 729 * q + 665 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7]
  · have arg_eq : 9 * (2098 + 2304 * q) - 1
        = 20736 * q + 18881 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (20736 * q + 18881) = 31104 * q + 28322 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (31104 * q + 28322) = 15552 * q + 14161 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (15552 * q + 14161) = 23328 * q + 21242 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (23328 * q + 21242) = 11664 * q + 10621 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (11664 * q + 10621) = 17496 * q + 15932 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (17496 * q + 15932) = 8748 * q + 7966 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (8748 * q + 7966) = 4374 * q + 3983 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (4374 * q + 3983) = 6561 * q + 5975 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7]

theorem head8_offset (q : ℕ) :
    shortcutStep^[8] (9 * (2098 + 2304 * q) - 1)
      + 10 = 9 * shortcutStep^[8] (2098 + 2304 * q) := by
  obtain ⟨h1, h2⟩ := head8 q
  omega

theorem meet16_137 (k : ℕ) :
    shortcutStep^[16] (2098 + 2304 * (137 + 256 * k))
      = 19683 * k + 10604 ∧
    shortcutStep^[16]
        (9 * (2098 + 2304 * (137 + 256 * k)) - 1)
      = 19683 * k + 10604 := by
  constructor
  · have arg_eq : 2098 + 2304 * (137 + 256 * k)
        = 589824 * k + 317746 := by ring
    rw [arg_eq]
    have s0 : shortcutStep (589824 * k + 317746) = 294912 * k + 158873 := by
      rw [step_even (by omega)]; omega
    have s1 : shortcutStep (294912 * k + 158873) = 442368 * k + 238310 := by
      rw [step_odd (by omega)]; omega
    have s2 : shortcutStep (442368 * k + 238310) = 221184 * k + 119155 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (221184 * k + 119155) = 331776 * k + 178733 := by
      rw [step_odd (by omega)]; omega
    have s4 : shortcutStep (331776 * k + 178733) = 497664 * k + 268100 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (497664 * k + 268100) = 248832 * k + 134050 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (248832 * k + 134050) = 124416 * k + 67025 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (124416 * k + 67025) = 186624 * k + 100538 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (186624 * k + 100538) = 93312 * k + 50269 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (93312 * k + 50269) = 139968 * k + 75404 := by
      rw [step_odd (by omega)]; omega
    have s10 : shortcutStep (139968 * k + 75404) = 69984 * k + 37702 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (69984 * k + 37702) = 34992 * k + 18851 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (34992 * k + 18851) = 52488 * k + 28277 := by
      rw [step_odd (by omega)]; omega
    have s13 : shortcutStep (52488 * k + 28277) = 78732 * k + 42416 := by
      rw [step_odd (by omega)]; omega
    have s14 : shortcutStep (78732 * k + 42416) = 39366 * k + 21208 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (39366 * k + 21208) = 19683 * k + 10604 := by
      rw [step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  · have arg_eq : 9 * (2098 + 2304 * (137 + 256 * k)) - 1
        = 5308416 * k + 2859713 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (5308416 * k + 2859713) = 7962624 * k + 4289570 := by
      rw [step_odd (by omega)]; omega
    have s1 : shortcutStep (7962624 * k + 4289570) = 3981312 * k + 2144785 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (3981312 * k + 2144785) = 5971968 * k + 3217178 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (5971968 * k + 3217178) = 2985984 * k + 1608589 := by
      rw [step_even (by omega)]; omega
    have s4 : shortcutStep (2985984 * k + 1608589) = 4478976 * k + 2412884 := by
      rw [step_odd (by omega)]; omega
    have s5 : shortcutStep (4478976 * k + 2412884) = 2239488 * k + 1206442 := by
      rw [step_even (by omega)]; omega
    have s6 : shortcutStep (2239488 * k + 1206442) = 1119744 * k + 603221 := by
      rw [step_even (by omega)]; omega
    have s7 : shortcutStep (1119744 * k + 603221) = 1679616 * k + 904832 := by
      rw [step_odd (by omega)]; omega
    have s8 : shortcutStep (1679616 * k + 904832) = 839808 * k + 452416 := by
      rw [step_even (by omega)]; omega
    have s9 : shortcutStep (839808 * k + 452416) = 419904 * k + 226208 := by
      rw [step_even (by omega)]; omega
    have s10 : shortcutStep (419904 * k + 226208) = 209952 * k + 113104 := by
      rw [step_even (by omega)]; omega
    have s11 : shortcutStep (209952 * k + 113104) = 104976 * k + 56552 := by
      rw [step_even (by omega)]; omega
    have s12 : shortcutStep (104976 * k + 56552) = 52488 * k + 28276 := by
      rw [step_even (by omega)]; omega
    have s13 : shortcutStep (52488 * k + 28276) = 26244 * k + 14138 := by
      rw [step_even (by omega)]; omega
    have s14 : shortcutStep (26244 * k + 14138) = 13122 * k + 7069 := by
      rw [step_even (by omega)]; omega
    have s15 : shortcutStep (13122 * k + 7069) = 19683 * k + 10604 := by
      rw [step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

end CollatzConjecture.OffsetHeadAffine
