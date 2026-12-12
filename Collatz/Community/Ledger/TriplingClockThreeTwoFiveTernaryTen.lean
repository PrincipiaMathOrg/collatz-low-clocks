import Collatz.Community.Ledger.TriplingJoint224225Seven
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Profile (3;2,5): ordinary joint-rank return at exact ternary height ten, q ≡ 1 (mod 3)

Setting of @kolpakovalexander's interval-free common-centre route (findings n-b8ef501f28):
u = 115+144k, v = 3493+4374k, parent B = 4u, centre T = 1635+2048k. The plain words
`DDDIDID` (from u) and `DIDIIIDDIDII` (from v) reach T-1 and 4T-1; if T = 3^b q, b inverse odd
steps on both arms reach 2^b q - 1 and 4·2^b q - 1 (`common_ternary`, reproduced from his
module, which is not yet on the build server).

New here: the word certificate of @mali (findings n-ee970685a3, row 2) for b = 10, q ≡ 1 (mod 3),
i.e. k = 1239 + 3^11 i, q = 43 + 6144 i. One free gate at (528382, 75497472), class 190 mod 576,
paid at its own value below B = 714124 + 102036672 i. Rank: the ordinary joint class list
`TriplingJoint224225Seven.marks` = M9 ++ [(288,244),(288,28)], original Below at 4u, no interval
premise. -/

namespace CollatzConjecture.TriplingClockThreeTwoFiveTernaryTen
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxHeartbeats 1000000

/-- The ordinary joint class list M9 ++ [(288,244),(288,28)]. -/
abbrev joint : List (ℕ × ℕ) := TriplingJoint224225Seven.marks

private theorem floor (bl : List (ℕ × ℕ)) (n : ℕ) : n ≤ rank bl n := by
  unfold rank
  split <;> omega

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : Form}
    (w : String) (checked : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y checked

/-- Both arms of the physical (3;2,5) row have the same ternary centre (n-b8ef501f28). -/
theorem common_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (115+144*k) ↔ P ((1635+2048*k)-1)) ∧ (P (3493+4374*k) ↔ P (4*(1635+2048*k)-1)) := by
  have a := plain (x:=(115,144)) (y:=(1634,2048)) hp "DDDIDID" (by decide +kernel) k
  have b := plain (x:=(3493,4374)) (y:=(6539,8192)) hp "DIDIIIDDIDII" (by decide +kernel) k
  change P (115+144*k) ↔ P (1634+2048*k) at a
  change P (3493+4374*k) ↔ P (6539+8192*k) at b
  rw [show 1635+2048*k-1=1634+2048*k by omega,show 4*(1635+2048*k)-1=6539+8192*k by omega]
  exact ⟨a,b⟩

/-- The same ternary stripping on both arms, with ordinary moves only (n-b8ef501f28). -/
theorem common_ternary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k b q : ℕ}
    (shape : 1635+2048*k=3^b*q) : (P (115+144*k) ↔ P (2^b*q-1)) ∧
    (P (3493+4374*k) ↔ P (4*(2^b*q)-1)) := by
  have pos : 0<q := by by_contra! h; simp [show q=0 by omega] at shape
  obtain ⟨p,s⟩ := common_labels hp k
  rw [shape] at p s
  have c := iter_label hp (adaptive_odd_shift b q pos)
  have d := iter_label hp (adaptive_odd_shift b (4*q) (by clear * - pos; omega))
  rw [show 3^b*(4*q)=4*(3^b*q) by ring,show 2^b*(4*q)=4*(2^b*q) by ring] at d
  exact ⟨p.trans c.symm,s.trans d.symm⟩

private theorem paired_words {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a s : ℕ}
    (i : ℕ) (budget : a+s*i≤rank joint B) (below : TriplingAgreementBelowWith (rank joint) P B)
    (x y z : Form) (left right : String)
    (lc : follow (pay joint a s) x (digits left)=some z)
    (rc : follow (pay joint a s) y (digits right)=some z) :
    P (value x i) ↔ P (value y i) :=
  (g_label hp (prices joint) budget below lc).trans (g_label hp (prices joint) budget below rc).symm

/-- Exact ternary height ten: 3^10 ∣ T gives k ≡ 1239 (mod 3^10) and q ≡ 43 (mod 2048). -/
private theorem tenth_index {k q : ℕ} (eq : 1635+2048*k=59049*q) :
    ∃ j, k=1239+59049*j ∧ q=43+2048*j := by
  have idq : k+59049*(615*k+491)=1239+59049*(17732*q) := calc
    k+59049*(615*k+491)=17732*(1635+2048*k)+1239 := by ring
    _=17732*(59049*q)+1239 := by rw [eq]
    _=1239+59049*(17732*q) := by ring
  have le : 615*k+491≤17732*q := by clear * - idq; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le le
  have hk : k=1239+59049*j := by clear * - hj idq; omega
  exact ⟨j,hk,by clear * - hk eq; omega⟩

/-- Profile (3;2,5) at exact inner ternary height ten in the unit phase q ≡ 1 (mod 3): one
ordinary 190 mod 576 helper at the original ordinary joint parent, every outer height, no
interval premise. Word certificate: @mali, findings n-ee970685a3 (row 2). -/
theorem joint_ternary_ten_one {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {k q : ℕ}
    (eq : 1635+2048*k=3^10*q) (phase : q%3=1)
    (below : TriplingAgreementBelowWith (rank joint) P (4*(115+144*k))) :
    P (115+144*k) ↔ P (3493+4374*k) := by
  obtain ⟨p,s⟩ := common_ternary (b:=10) hp eq
  have eq' : 1635+2048*k=59049*q := by rw [eq]; norm_num
  obtain ⟨j,hk,qj⟩ := tenth_index eq'
  obtain ⟨i,hi⟩ : ∃ i, j=3*i := ⟨j/3,by clear * - qj phase; omega⟩
  have funds : 714124+102036672*i ≤ rank joint (4*(115+144*k)) := by
    rw [show 714124+102036672*i=4*(115+144*k) by clear * - hk hi; omega]
    exact floor _ _
  have join := paired_words hp i funds below (44031,6291456) (176127,25165824)
    (1428248,204073344) "OOOOOOOOOOHOHO" "ODGOHHOHOOHOOHOHHOOOHHHHHODDIIDDD"
    (by decide +kernel) (by decide +kernel)
  change P (44031+6291456*i) ↔ P (176127+25165824*i) at join
  rw [show 2^10*q-1=44031+6291456*i by norm_num; clear * - qj hi; omega] at p
  rw [show 4*(2^10*q)-1=176127+25165824*i by norm_num; clear * - qj hi; omega] at s
  exact p.trans (join.trans s.symm)

#print axioms common_labels
#print axioms common_ternary
#print axioms joint_ternary_ten_one
end CollatzConjecture.TriplingClockThreeTwoFiveTernaryTen
