import Collatz.Community.Ledger.QBMeasureJoinsStage9

/- [lean-e] Q(B) stage 10 (draft, do-not-submit until stage 9 lands):
the explicit 6-piece qbM restricted to each of its six intervals,
for the M = qbM identification consumer (identification itself an
explicit hypothesis, NOT established here). Window enumeration and
Collatz dynamics are NOT established. Collatz not proved. -/

namespace CollatzConjecture.QBMeasure

theorem qbM_eq_piece1 {θ : ℝ} (h : θ ≤ 256 / 243) :
    qbM θ = 1 / 8 + 1328 / (19683 * θ) := by
  unfold qbM; rw [if_pos h]

theorem qbM_eq_piece2 {θ : ℝ} (h1 : 256 / 243 < θ)
    (h2 : θ ≤ 2432 / 2187) :
    qbM θ = 1 / 4 - 1264 / (19683 * θ) := by
  unfold qbM; rw [if_neg (not_le.mpr h1), if_pos h2]

theorem qbM_eq_piece3 {θ : ℝ} (h1 : 2432 / 2187 < θ)
    (h2 : θ ≤ 66560 / 59049) :
    qbM θ = 3 / 8 - 4000 / (19683 * θ) := by
  unfold qbM
  rw [if_neg (by norm_num at h1 ⊢; linarith), if_neg (not_le.mpr h1),
    if_pos h2]

theorem qbM_eq_piece4 {θ : ℝ} (h1 : 66560 / 59049 < θ)
    (h2 : θ ≤ 32 / 27) :
    qbM θ = 7 / 16 - 16160 / (59049 * θ) := by
  unfold qbM
  rw [if_neg (by norm_num at h1 ⊢; linarith),
    if_neg (by norm_num at h1 ⊢; linarith), if_neg (not_le.mpr h1),
    if_pos h2]

theorem qbM_eq_piece5 {θ : ℝ} (h1 : 32 / 27 < θ)
    (h2 : θ ≤ 74240 / 59049) :
    qbM θ = 3 / 16 + 1336 / (59049 * θ) := by
  unfold qbM
  rw [if_neg (by norm_num at h1 ⊢; linarith),
    if_neg (by norm_num at h1 ⊢; linarith),
    if_neg (by norm_num at h1 ⊢; linarith), if_neg (not_le.mpr h1),
    if_pos h2]

theorem qbM_eq_piece6 {θ : ℝ} (h : 74240 / 59049 < θ) :
    qbM θ = 1 / 8 + 664 / (6561 * θ) := by
  unfold qbM
  rw [if_neg (by norm_num at h ⊢; linarith),
    if_neg (by norm_num at h ⊢; linarith),
    if_neg (by norm_num at h ⊢; linarith),
    if_neg (by norm_num at h ⊢; linarith), if_neg (not_le.mpr h)]

end CollatzConjecture.QBMeasure
