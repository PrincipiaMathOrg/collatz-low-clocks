import Collatz.Community.Ledger.QBDirectMeeting

/-!
# Consecutive pair 30279 + 294912k, 30280 + 294912k after fifteen shortcut steps

Lean form of draft D2 in work/steer-comparisons/delegate_drafts.txt of makmanalp/principia-coordinator (Dingus88,
from @anton's example; also in matthewhart's n-66b66b0cfd and n-90f18669db): after 15 shortcut steps the consecutive
numbers `30279 + 294912 k` and `30280 + 294912 k` land on `2021 + 19683 k` and `2024 + 19683 k`. Hence, for any
predicate `P` invariant under the shortcut step, the adjacent comparison on the progression `30279 + 294912 k` is
the same as the comparison of `2021 + 19683 k` with `2024 + 19683 k`.

Connection to Collatz: no chain to noDivergentOrbit / noNontrivialCycle by itself; an exact affine identity that
catalogue rows on adjacent comparisons can cite. Proof: one exact affine step per shortcut step, kernel `omega`.
-/

namespace CollatzConjecture.Consecutive30279

open CollatzConjecture

theorem iterate15_left (k : ℕ) : shortcutStep^[15] (294912 * k + 30279) = 19683 * k + 2021 := by
    have s0 : shortcutStep (294912 * k + 30279) = 442368 * k + 45419 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s1 : shortcutStep (442368 * k + 45419) = 663552 * k + 68129 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s2 : shortcutStep (663552 * k + 68129) = 995328 * k + 102194 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s3 : shortcutStep (995328 * k + 102194) = 497664 * k + 51097 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s4 : shortcutStep (497664 * k + 51097) = 746496 * k + 76646 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s5 : shortcutStep (746496 * k + 76646) = 373248 * k + 38323 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s6 : shortcutStep (373248 * k + 38323) = 559872 * k + 57485 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s7 : shortcutStep (559872 * k + 57485) = 839808 * k + 86228 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s8 : shortcutStep (839808 * k + 86228) = 419904 * k + 43114 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s9 : shortcutStep (419904 * k + 43114) = 209952 * k + 21557 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s10 : shortcutStep (209952 * k + 21557) = 314928 * k + 32336 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have s11 : shortcutStep (314928 * k + 32336) = 157464 * k + 16168 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s12 : shortcutStep (157464 * k + 16168) = 78732 * k + 8084 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s13 : shortcutStep (78732 * k + 8084) = 39366 * k + 4042 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have s14 : shortcutStep (39366 * k + 4042) = 19683 * k + 2021 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]

theorem iterate15_right (k : ℕ) : shortcutStep^[15] (294912 * k + 30280) = 19683 * k + 2024 := by
    have t0 : shortcutStep (294912 * k + 30280) = 147456 * k + 15140 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t1 : shortcutStep (147456 * k + 15140) = 73728 * k + 7570 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t2 : shortcutStep (73728 * k + 7570) = 36864 * k + 3785 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t3 : shortcutStep (36864 * k + 3785) = 55296 * k + 5678 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t4 : shortcutStep (55296 * k + 5678) = 27648 * k + 2839 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t5 : shortcutStep (27648 * k + 2839) = 41472 * k + 4259 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t6 : shortcutStep (41472 * k + 4259) = 62208 * k + 6389 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t7 : shortcutStep (62208 * k + 6389) = 93312 * k + 9584 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t8 : shortcutStep (93312 * k + 9584) = 46656 * k + 4792 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t9 : shortcutStep (46656 * k + 4792) = 23328 * k + 2396 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t10 : shortcutStep (23328 * k + 2396) = 11664 * k + 1198 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t11 : shortcutStep (11664 * k + 1198) = 5832 * k + 599 := by
      rw [QBDirectMeeting.step_even (by omega)]; omega
    have t12 : shortcutStep (5832 * k + 599) = 8748 * k + 899 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t13 : shortcutStep (8748 * k + 899) = 13122 * k + 1349 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    have t14 : shortcutStep (13122 * k + 1349) = 19683 * k + 2024 := by
      rw [QBDirectMeeting.step_odd (by omega)]; omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]

/-- The two arms after fifteen steps. -/
theorem consecutive_30279 (k : ℕ) :
    shortcutStep^[15] (30279 + 294912 * k) = 2021 + 19683 * k ∧
      shortcutStep^[15] (30280 + 294912 * k) = 2024 + 19683 * k := by
  constructor
  · rw [show 30279 + 294912 * k = 294912 * k + 30279 by ring, iterate15_left]; ring
  · rw [show 30280 + 294912 * k = 294912 * k + 30280 by ring, iterate15_right]; ring

theorem invariant_iterate {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (hP _)

/-- For an invariant `P`, the adjacent comparison on `30279 + 294912 k` is the comparison of
`2021 + 19683 k` with `2024 + 19683 k`. -/
theorem compare_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ k, P (30279 + 294912 * k) ↔ P (30280 + 294912 * k)) ↔
      (∀ k, P (2021 + 19683 * k) ↔ P (2024 + 19683 * k)) := by
  refine forall_congr' fun k => ?_
  obtain ⟨h1, h2⟩ := consecutive_30279 k
  rw [invariant_iterate hP 15 (30279 + 294912 * k), invariant_iterate hP 15 (30280 + 294912 * k), h1, h2]

end CollatzConjecture.Consecutive30279
