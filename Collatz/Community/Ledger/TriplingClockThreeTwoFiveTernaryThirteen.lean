import Collatz.Community.Ledger.TriplingClockThreeTwoFiveTernaryTen

/-! # Profile (3;2,5): ordinary joint-rank return at exact ternary height thirteen (row 3 of n-ee970685a3)

Same setting as `TriplingClockThreeTwoFiveTernaryTen` (@deusalter, after @kolpakovalexander's
common-centre route n-b8ef501f28): u = 115+144k, v = 3493+4374k, B = 4u, T = 1635+2048k.
Here k = 30529572 + 3^16 i, so T = 3^13 q with q = 39217 + 55296 i (q ≡ 1 mod 3).
Word certificate of @mali (findings n-ee970685a3, row 3): left `OOODDDGO`, right
`DIDGOHOHOOOOHODDII`, meeting at (117101334419, 165112971264), gates (8674172920, 12230590464)
(568 mod 576) and (3426833746, 4831838208) (82 mod 576), paid below B at the joint rank. -/

namespace CollatzConjecture.TriplingClockThreeTwoFiveTernaryThirteen
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingClockThreeTwoFiveTernaryTen
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxHeartbeats 1000000

private theorem floor13 (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  unfold rank
  split <;> omega

private theorem paired13 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a s : ℕ}
    (i : ℕ) (budget : a+s*i ≤ rank joint B) (below : TriplingAgreementBelowWith (rank joint) P B)
    (x y z : Form) (left right : String)
    (lc : follow (pay joint a s) x (digits left)=some z)
    (rc : follow (pay joint a s) y (digits right)=some z) :
    P (value x i) ↔ P (value y i) :=
  (g_label hp (prices joint) budget below lc).trans (g_label hp (prices joint) budget below rc).symm

/-- Profile (3;2,5) at k = 30529572 + 3^16 i (T = 3^13 (39217 + 55296 i)): P u ↔ P v at the
ordinary joint rank with original Below at 4u, no interval premise. -/
theorem joint_ternary_thirteen_row3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*(30529572+43046721*i)))) :
    P (115+144*(30529572+43046721*i)) ↔ P (3493+4374*(30529572+43046721*i)) := by
  have shape : 1635+2048*(30529572+43046721*i) = 3^13*(39217+55296*i) := by ring
  obtain ⟨p,s⟩ := common_ternary (b:=13) hp shape
  have funds : 17585033932+24794911296*i ≤ rank joint (4*(115+144*(30529572+43046721*i))) := by
    rw [show 17585033932+24794911296*i=4*(115+144*(30529572+43046721*i)) by ring]
    exact floor13 _ _
  have join := paired13 hp i funds below (321265663,452984832) (1285062655,1811939328)
    (117101334419,165112971264) "OOODDDGO" "DIDGOHOHOOOOHODDII"
    (by decide +kernel) (by decide +kernel)
  change P (321265663+452984832*i) ↔ P (1285062655+1811939328*i) at join
  rw [show 2^13*(39217+55296*i)-1=321265663+452984832*i by rw [show (2:ℕ)^13 = 8192 by norm_num]; omega] at p
  rw [show 4*(2^13*(39217+55296*i))-1=1285062655+1811939328*i by rw [show (2:ℕ)^13 = 8192 by norm_num]; omega] at s
  exact p.trans (join.trans s.symm)

#print axioms joint_ternary_thirteen_row3
end CollatzConjecture.TriplingClockThreeTwoFiveTernaryThirteen
