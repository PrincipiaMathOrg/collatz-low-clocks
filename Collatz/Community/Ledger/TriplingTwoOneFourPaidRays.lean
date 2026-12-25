import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingChargedClassRank

/-!
# Paid affine mergers on three (2;1,4) rays, including the exceptional parameter k = 3

For `B = 10+144*k`, `u = 5+72*k`, `v = 101+1458*k` and the ten exact M9 marks
`[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]`,
each of the three rays `k = 3+2^24*j`, `k = 246+256*j`, `k = 220+256*j` carries a pair of affine
words that send `u` and `v` to one common affine form, with every gate bought at a helper whose
intercept is strictly below and whose stride is at most that of the original parent `B`.  Hence
`P u ↔ P v` for every shortcut-invariant `P` with the original `TriplingAgreementBelowWith
(rank marks) P B`.

The words, helpers and common targets are due to @700053025 (research note `n-ac23701c74`,
part `think-af814d6f8a36`); the scratch job `52f30e050b294758bb5ea1eb9d078286` carried the same
three mergers.  This file re-derives them against the landed `follow`/`pay`/`g_label` and repairs
the positivity lemma that failed in that job.

`k = 3` is a genuine member of the exceptional set of the density receiver: there `u = 221`, and
`221 ≤ 512 * shortcutStep^[i] 221` for every `i`, so that arm never drops below `u/512`.
-/

namespace CollatzConjecture.TriplingTwoOneFourPaidRays

open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank Function
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

set_option maxRecDepth 20000

/-- The ten exact M9 marks. -/
def marks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]

private theorem le_rank (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  rw [rank]; split
  · exact le_rfl
  · omega

/-- Two words that meet at one common form merge the two starting progressions, under the
original parent `Ab + Sb*j` and with every gate paid at a helper the parent affords. -/
private theorem merge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {Ab Sb : ℕ} (j : ℕ) {xu xv y : Form} {wu wv : List ℕ}
    (below : TriplingAgreementBelowWith (rank marks) P (Ab + Sb*j))
    (hu : follow (pay marks Ab Sb) xu wu = some y)
    (hv : follow (pay marks Ab Sb) xv wv = some y) :
    P (value xu j) ↔ P (value xv j) :=
  (g_label hp (prices marks) (le_rank marks (Ab + Sb*j)) below hu).trans
    (g_label hp (prices marks) (le_rank marks (Ab + Sb*j)) below hv).symm

/-! ## Ray 1: k = 3 + 2^24 j, the ray through the actual exception -/

/-- `u = 221 + 1207959552 j` reaches `415 + 2293235712 j` by `OHHOOHHIDIDGOHOH`,
paying one gate at the helper `82 + 452984832 j`. -/
private theorem wordA :
    follow (pay marks 442 2415919104) (221,1207959552) (digits "OHHOOHHIDIDGOHOH")
      = some ((415 : ℕ),(2293235712 : ℕ)) := by decide

/-- `v = 4475 + 24461180928 j` reaches the same form by an ordinary word. -/
private theorem wordB :
    follow (pay marks 442 2415919104) (4475,24461180928)
        (digits "OOHOOHOHOHOOHHOHOHOHOHHHHIDDIDDDDIDIDIIDIIIII")
      = some ((415 : ℕ),(2293235712 : ℕ)) := by decide

theorem ray_exceptional {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (rank marks) P (10 + 144*(3 + 2^24*j))) :
    P (5 + 72*(3 + 2^24*j)) ↔ P (101 + 1458*(3 + 2^24*j)) := by
  have hB : 10 + 144*(3 + 2^24*j) = 442 + 2415919104*j := by norm_num; ring
  have hu : 5 + 72*(3 + 2^24*j) = value (221,1207959552) j := by
    show _ = 221 + 1207959552*j
    norm_num; ring
  have hv : 101 + 1458*(3 + 2^24*j) = value (4475,24461180928) j := by
    show _ = 4475 + 24461180928*j
    norm_num; ring
  rw [hB] at below
  rw [hu, hv]
  exact merge hp j below wordA wordB

/-! ## Ray 2: k = 246 + 256 j -/

private theorem wordC :
    follow (pay marks 35434 36864) (17717,18432) (digits "OHHHGO")
      = some ((44846 : ℕ),(46656 : ℕ)) := by decide

private theorem wordD :
    follow (pay marks 35434 36864) (358769,373248) (digits "OHOHHHHHODDIIID")
      = some ((44846 : ℕ),(46656 : ℕ)) := by decide

theorem ray_one_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (rank marks) P (10 + 144*(246 + 256*j))) :
    P (5 + 72*(246 + 256*j)) ↔ P (101 + 1458*(246 + 256*j)) := by
  have hB : 10 + 144*(246 + 256*j) = 35434 + 36864*j := by ring
  have hu : 5 + 72*(246 + 256*j) = value (17717,18432) j := by
    show _ = 17717 + 18432*j
    ring
  have hv : 101 + 1458*(246 + 256*j) = value (358769,373248) j := by
    show _ = 358769 + 373248*j
    ring
  rw [hB] at below
  rw [hu, hv]
  exact merge hp j below wordC wordD

/-! ## Ray 3: k = 220 + 256 j -/

private theorem wordE :
    follow (pay marks 31690 36864) (15845,18432) (digits "OHHHGHOHG")
      = some ((90242 : ℕ),(104976 : ℕ)) := by decide

private theorem wordF :
    follow (pay marks 31690 36864) (320861,373248) (digits "OHHOOHHID")
      = some ((90242 : ℕ),(104976 : ℕ)) := by decide

theorem ray_two_gates {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith (rank marks) P (10 + 144*(220 + 256*j))) :
    P (5 + 72*(220 + 256*j)) ↔ P (101 + 1458*(220 + 256*j)) := by
  have hB : 10 + 144*(220 + 256*j) = 31690 + 36864*j := by ring
  have hu : 5 + 72*(220 + 256*j) = value (15845,18432) j := by
    show _ = 15845 + 18432*j
    ring
  have hv : 101 + 1458*(220 + 256*j) = value (320861,373248) j := by
    show _ = 320861 + 373248*j
    ring
  rw [hB] at below
  rw [hu, hv]
  exact merge hp j below wordE wordF

/-! ## The base of ray 1 is an actual exception -/

private theorem shortcutStep_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  rw [shortcutStep]
  split
  · rename_i he
    rw [Nat.even_iff] at he
    omega
  · omega

private theorem iterate_pos (i : ℕ) : 0 < shortcutStep^[i] 221 := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [iterate_succ_apply']; exact shortcutStep_pos ih

/-- At `j = 0` on the first ray `k = 3` and `u = 221`; no shortcut iterate of `221` is below
`221/512`, so this ray really meets the exceptional set of the density receiver. -/
theorem base_is_exception (i : ℕ) : 221 ≤ 512 * shortcutStep^[i] 221 := by
  have := iterate_pos i
  omega

#print axioms ray_exceptional
#print axioms ray_one_gate
#print axioms ray_two_gates
#print axioms base_is_exception

end CollatzConjecture.TriplingTwoOneFourPaidRays
