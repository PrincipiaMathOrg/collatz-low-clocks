import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting
import Collatz.Community.Ledger.PaidSourceEmpty

/-! OddPaidSource23Meet16 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Bridge: t16 meeting class q=137 mod256, B=2098+2304q merged.
Proof copied verbatim from lean-e OffsetHead draft (meet16_137,
merged_137); inlined because Collatz.Community.Ledger.OffsetHead
failed to build on the runner for P01 land1 40649f36 (import build
failure, no source messages), blocking all OddPaidSource23P01-P33.
Consumer: OddPaidSource23 assembly (1197 q-classes mod32768).
Sorry-free, kernel decide only. -/

namespace CollatzConjecture.OddPaidSource23Meet16

open CollatzConjecture

theorem meet16_137 (k : ℕ) :
    shortcutStep^[16] (2098 + 2304 * (137 + 256 * k)) = 19683 * k + 10604 ∧
    shortcutStep^[16] (9 * (2098 + 2304 * (137 + 256 * k)) - 1) =
      19683 * k + 10604 := by
  constructor
  · have arg_eq : 2098 + 2304 * (137 + 256 * k) = 589824 * k + 317746 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (589824 * k + 317746) = 294912 * k + 158873 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s1 : shortcutStep (294912 * k + 158873) = 442368 * k + 238310 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s2 : shortcutStep (442368 * k + 238310) = 221184 * k + 119155 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s3 : shortcutStep (221184 * k + 119155) = 331776 * k + 178733 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s4 : shortcutStep (331776 * k + 178733) = 497664 * k + 268100 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s5 : shortcutStep (497664 * k + 268100) = 248832 * k + 134050 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s6 : shortcutStep (248832 * k + 134050) = 124416 * k + 67025 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s7 : shortcutStep (124416 * k + 67025) = 186624 * k + 100538 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s8 : shortcutStep (186624 * k + 100538) = 93312 * k + 50269 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s9 : shortcutStep (93312 * k + 50269) = 139968 * k + 75404 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s10 : shortcutStep (139968 * k + 75404) = 69984 * k + 37702 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s11 : shortcutStep (69984 * k + 37702) = 34992 * k + 18851 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s12 : shortcutStep (34992 * k + 18851) = 52488 * k + 28277 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s13 : shortcutStep (52488 * k + 28277) = 78732 * k + 42416 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s14 : shortcutStep (78732 * k + 42416) = 39366 * k + 21208 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s15 : shortcutStep (39366 * k + 21208) = 19683 * k + 10604 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  · have arg_eq : 9 * (2098 + 2304 * (137 + 256 * k)) - 1 = 5308416 * k + 2859713 := by omega
    rw [arg_eq]
    have s0 : shortcutStep (5308416 * k + 2859713) = 7962624 * k + 4289570 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s1 : shortcutStep (7962624 * k + 4289570) = 3981312 * k + 2144785 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s2 : shortcutStep (3981312 * k + 2144785) = 5971968 * k + 3217178 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s3 : shortcutStep (5971968 * k + 3217178) = 2985984 * k + 1608589 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s4 : shortcutStep (2985984 * k + 1608589) = 4478976 * k + 2412884 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s5 : shortcutStep (4478976 * k + 2412884) = 2239488 * k + 1206442 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s6 : shortcutStep (2239488 * k + 1206442) = 1119744 * k + 603221 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s7 : shortcutStep (1119744 * k + 603221) = 1679616 * k + 904832 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s8 : shortcutStep (1679616 * k + 904832) = 839808 * k + 452416 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s9 : shortcutStep (839808 * k + 452416) = 419904 * k + 226208 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s10 : shortcutStep (419904 * k + 226208) = 209952 * k + 113104 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s11 : shortcutStep (209952 * k + 113104) = 104976 * k + 56552 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s12 : shortcutStep (104976 * k + 56552) = 52488 * k + 28276 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s13 : shortcutStep (52488 * k + 28276) = 26244 * k + 14138 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s14 : shortcutStep (26244 * k + 14138) = 13122 * k + 7069 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s15 : shortcutStep (13122 * k + 7069) = 19683 * k + 10604 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem merged_137 (k : ℕ) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * (137 + 256 * k)) :=
  ⟨16, (meet16_137 k).1.trans (meet16_137 k).2.symm⟩

#print axioms meet16_137
#print axioms merged_137

end CollatzConjecture.OddPaidSource23Meet16
