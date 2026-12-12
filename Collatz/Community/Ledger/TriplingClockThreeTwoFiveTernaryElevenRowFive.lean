import Collatz.Community.Ledger.TriplingClockThreeTwoFiveTernaryTen

/-! # Profile (3;2,5): ordinary joint-rank return at exact ternary height eleven (row 5 of n-ee970685a3)

Same setting as `TriplingClockThreeTwoFiveTernaryTen` (@deusalter, after @kolpakovalexander's
common-centre route n-b8ef501f28): u = 115+144k, v = 3493+4374k, B = 4u, T = 1635+2048k.
Here k = 1654611 + 2125764 i, so T = 3^11 q with q = 19129 + 24576 i.
Word certificate of @mali (findings n-ee970685a3, row 5), meeting at (158842732, 204073344);
gates (235057150, 301989888) [190], (940228606, 1207959552) [190], (39710683, 51018336)
[91/379 alternating], each decided by the kernel permit check at the joint rank. -/

namespace CollatzConjecture.TriplingClockThreeTwoFiveTernaryElevenRowFive
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingClockThreeTwoFiveTernaryTen
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxHeartbeats 1000000

private theorem floor11r5 (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  unfold rank
  split <;> omega

private theorem paired11r5 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a s : ℕ}
    (i : ℕ) (budget : a+s*i ≤ rank joint B) (below : TriplingAgreementBelowWith (rank joint) P B)
    (x y z : Form) (left right : String)
    (lc : follow (pay joint a s) x (digits left)=some z)
    (rc : follow (pay joint a s) y (digits right)=some z) :
    P (value x i) ↔ P (value y i) :=
  (g_label hp (prices joint) budget below lc).trans (g_label hp (prices joint) budget below rc).symm

/-- Profile (3;2,5) at k = 1654611 + 2125764 i (T = 3^11 (19129 + 24576 i)): P u ↔ P v at the
ordinary joint rank with original Below at 4u, no interval premise. -/
theorem joint_ternary_eleven_row5 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*(1654611+2125764*i)))) :
    P (115+144*(1654611+2125764*i)) ↔ P (3493+4374*(1654611+2125764*i)) := by
  have shape : 1635+2048*(1654611+2125764*i) = 3^11*(19129+24576*i) := by ring
  obtain ⟨p,s⟩ := common_ternary (b:=11) hp shape
  have funds : 953056396+1224440064*i ≤ rank joint (4*(115+144*(1654611+2125764*i))) := by
    rw [show 953056396+1224440064*i=4*(115+144*(1654611+2125764*i)) by ring]
    exact floor11r5 _ _
  have join := paired11r5 hp i funds below (39176191,50331648) (156704767,201326592)
    (158842732,204073344) "OOOOOOOOOOOHODDIIIIIIIIIIIDGOHHOHOOHOOHOHOHHOH" "OOOOOOOOOOOOOHODDIIIIIIIIIIIIIDGOHHOHOOHOOHOOHHOOOOHOHOHHHHIIDIDRDD"
    (by decide +kernel) (by decide +kernel)
  change P (39176191+50331648*i) ↔ P (156704767+201326592*i) at join
  rw [show 2^11*(19129+24576*i)-1=39176191+50331648*i by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega] at p
  rw [show 4*(2^11*(19129+24576*i))-1=156704767+201326592*i by rw [show (2:ℕ)^11 = 2048 by norm_num]; omega] at s
  exact p.trans (join.trans s.symm)

#print axioms joint_ternary_eleven_row5
end CollatzConjecture.TriplingClockThreeTwoFiveTernaryElevenRowFive
