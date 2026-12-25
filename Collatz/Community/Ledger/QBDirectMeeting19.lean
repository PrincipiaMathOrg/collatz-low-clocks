import Mathlib
import Collatz.Community.Ledger.QBDirectMeeting19A
import Collatz.Community.Ledger.QBDirectMeeting19B

/-!
# Direct Q(B) meeting at t = 19: 82 classes mod 8192 (assembly)

lean-e, 2026-12-16.  Assembly of QBDirectMeeting19A/B (26 new classes)
with t=18 lifts: 82 classes mod 8192, density 82/8192, P B <-> P (9B-1)
for shortcut-invariant P, B = 82 + 576u.  Completeness script-only
(audit/verify_lean_e_qb_t19.py).  General Q(B) and S cover remain open.
-/

namespace CollatzConjecture.QBDirectMeeting19

open CollatzConjecture.QBDirectMeeting
open CollatzConjecture.QBDirectMeeting18
open CollatzConjecture.QBDirectMeeting19A
open CollatzConjecture.QBDirectMeeting19B

theorem q19_of_invariant {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ}
    (hu : u % 8192 = 35 ∨ u % 8192 = 89 ∨ u % 8192 = 265 ∨ u % 8192 = 291 ∨ u % 8192 = 345 ∨ u % 8192 = 419 ∨ u % 8192 = 521 ∨ u % 8192 = 606 ∨ u % 8192 = 1059 ∨ u % 8192 = 1113 ∨ u % 8192 = 1468 ∨ u % 8192 = 1599 ∨ u % 8192 = 1788 ∨ u % 8192 = 1801 ∨ u % 8192 = 1881 ∨ u % 8192 = 1980 ∨ u % 8192 = 1998 ∨ u % 8192 = 2083 ∨ u % 8192 = 2137 ∨ u % 8192 = 2273 ∨ u % 8192 = 2339 ∨ u % 8192 = 2393 ∨ u % 8192 = 2492 ∨ u % 8192 = 2521 ∨ u % 8192 = 2905 ∨ u % 8192 = 2957 ∨ u % 8192 = 3107 ∨ u % 8192 = 3161 ∨ u % 8192 = 3297 ∨ u % 8192 = 3502 ∨ u % 8192 = 3534 ∨ u % 8192 = 3849 ∨ u % 8192 = 3854 ∨ u % 8192 = 3875 ∨ u % 8192 = 3878 ∨ u % 8192 = 4028 ∨ u % 8192 = 4046 ∨ u % 8192 = 4073 ∨ u % 8192 = 4099 ∨ u % 8192 = 4131 ∨ u % 8192 = 4185 ∨ u % 8192 = 4361 ∨ u % 8192 = 4387 ∨ u % 8192 = 4441 ∨ u % 8192 = 4515 ∨ u % 8192 = 4526 ∨ u % 8192 = 4558 ∨ u % 8192 = 4899 ∨ u % 8192 = 5155 ∨ u % 8192 = 5209 ∨ u % 8192 = 5321 ∨ u % 8192 = 5401 ∨ u % 8192 = 5564 ∨ u % 8192 = 5593 ∨ u % 8192 = 5723 ∨ u % 8192 = 5872 ∨ u % 8192 = 5897 ∨ u % 8192 = 5977 ∨ u % 8192 = 6076 ∨ u % 8192 = 6094 ∨ u % 8192 = 6179 ∨ u % 8192 = 6233 ∨ u % 8192 = 6282 ∨ u % 8192 = 6435 ∨ u % 8192 = 6489 ∨ u % 8192 = 6617 ∨ u % 8192 = 6945 ∨ u % 8192 = 7145 ∨ u % 8192 = 7203 ∨ u % 8192 = 7257 ∨ u % 8192 = 7315 ∨ u % 8192 = 7393 ∨ u % 8192 = 7395 ∨ u % 8192 = 7433 ∨ u % 8192 = 7587 ∨ u % 8192 = 7598 ∨ u % 8192 = 7630 ∨ u % 8192 = 7945 ∨ u % 8192 = 7971 ∨ u % 8192 = 8124 ∨ u % 8192 = 8142 ∨ u % 8192 = 8169) :
    P (82 + 576 * u) ↔ P (9 * (82 + 576 * u) - 1) := by
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inl (by omega : u % 4096 = 35))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inl (by omega : u % 4096 = 89)))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 265))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 291)))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 345))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 419)))))))
  rcases hu with h | hu
  ·
    have hu' : u = 521 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_521 (u / 8192)).1.trans (meet19_521 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 606 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_606 (u / 8192)).1.trans (meet19_606 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1059))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1113)))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1468))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 1599 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_1599 (u / 8192)).1.trans (meet19_1599 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 1788 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_1788 (u / 8192)).1.trans (meet19_1788 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1801)))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1881))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1980)))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1998))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2083)))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2137))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 2273 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_2273 (u / 8192)).1.trans (meet19_2273 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2339)))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2393))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 2492 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_2492 (u / 8192)).1.trans (meet19_2492 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2521)))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 2905 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_2905 (u / 8192)).1.trans (meet19_2905 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 2957 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_2957 (u / 8192)).1.trans (meet19_2957 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3107))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3161)))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3297))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3502)))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3534))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3849)))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 3854 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_3854 (u / 8192)).1.trans (meet19_3854 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3875))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 3878 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_3878 (u / 8192)).1.trans (meet19_3878 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 4028)))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 4046))))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega : u % 4096 = 4073)))))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 4099 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_4099 (u / 8192)).1.trans (meet19_4099 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inl (by omega : u % 4096 = 35))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inl (by omega : u % 4096 = 89)))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 265))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 291)))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 345))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 419)))))))
  rcases hu with h | hu
  ·
    have hu' : u = 4526 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_4526 (u / 8192)).1.trans (meet19_4526 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 4558 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_4558 (u / 8192)).1.trans (meet19_4558 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 4899 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_4899 (u / 8192)).1.trans (meet19_4899 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1059))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1113)))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 5321 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_5321 (u / 8192)).1.trans (meet19_5321 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 5401 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_5401 (u / 8192)).1.trans (meet19_5401 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1468))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 5593 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_5593 (u / 8192)).1.trans (meet19_5593 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 5723 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_5723 (u / 8192)).1.trans (meet19_5723 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 5872 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_5872 (u / 8192)).1.trans (meet19_5872 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1801)))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1881))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1980)))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 1998))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2083)))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2137))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 6282 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_6282 (u / 8192)).1.trans (meet19_6282 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2339)))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2393))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 2521)))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 6945 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_6945 (u / 8192)).1.trans (meet19_6945 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 7145 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_7145 (u / 8192)).1.trans (meet19_7145 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3107))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3161)))))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 7315 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_7315 (u / 8192)).1.trans (meet19_7315 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3297))))))))))))))))))))))
  rcases hu with h | hu
  ·
    have hu' : u = 7395 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_7395 (u / 8192)).1.trans (meet19_7395 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 7433 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_7433 (u / 8192)).1.trans (meet19_7433 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    have hu' : u = 7587 + 8192 * (u / 8192) := by omega
    have meet : shortcutStep^[19] (82 + 576 * u) =
        shortcutStep^[19] (9 * (82 + 576 * u) - 1) := by
      rw [hu']
      exact (meet19_7587 (u / 8192)).1.trans (meet19_7587 (u / 8192)).2.symm
    rw [invariant_iterate inv 19 (82 + 576 * u),
      invariant_iterate inv 19 (9 * (82 + 576 * u) - 1), meet]
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3502)))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3534))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3849)))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 3875))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 4028)))))))))))))))))))))))))))
  rcases hu with h | hu
  ·
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega : u % 4096 = 4046))))))))))))))))))))))))))))
  ·
    have h : u % 8192 = 8169 := hu
    exact q18_of_invariant inv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega : u % 4096 = 4073)))))))))))))))))))))))))))))

#print axioms q19_of_invariant

end CollatzConjecture.QBDirectMeeting19
