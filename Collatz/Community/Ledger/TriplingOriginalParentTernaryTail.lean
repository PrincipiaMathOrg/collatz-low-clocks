import Collatz.Community.Ledger.TriplingChargedClassRank

/-! A common ternary descent at the original parent, uniform across physical
profiles. The ordinary endpoints fit in the original 38-interval once
3^18 divides 32*B-5. This is a tail, not a whole-profile closure.

The specialized clock-(3;2,5) common-ternary argument in
TriplingClockThreeTwoFiveOrdinaryReturn reaches a stronger threshold on that
particular profile. The present statement uses one pair of ordinary words
for every admitted parent and does not use a selected valuation price. -/

namespace CollatzConjecture.TriplingOriginalParentTernaryTail
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem plain {P : ℕ → Prop} {x y : Form}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (word : String)
    (checked : follow (fun _ => false) x (digits word)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction)
    (digits word) x y checked

/-- No paid comparison: both original arms have one common ternary centre. -/
theorem ordinary_labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    (P (1+9*k) ↔ P ((3+32*k)-1)) ∧
    (P (9*(1+9*k)-1) ↔ P (9*(3+32*k)-1)) := by
  have left := plain (x:=(1,9)) (y:=(2,32)) hp "DIDID" (by decide +kernel) k
  have right := plain (x:=(8,81)) (y:=(26,288)) hp "IDDID" (by decide +kernel) k
  change P (1+9*k) ↔ P (2+32*k) at left
  change P (8+81*k) ↔ P (26+288*k) at right
  constructor
  · rw [show 3+32*k-1=2+32*k by omega]
    exact left
  · rw [show 9*(1+9*k)-1=8+81*k by omega,
        show 9*(3+32*k)-1=26+288*k by omega]
    exact right

/-- Any height is stripped on both arms, without moving the induction parent. -/
theorem common_ternary {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B a q : ℕ}
    (admit : B%9=1) (pos : 0<q) (shape : 32*B=3^(a+2)*q+5) :
    (P B ↔ P (2^a*q-1)) ∧ (P (9*B-1) ↔ P (4*(2^a*q)-1)) := by
  have base : B=1+9*(B/9) := by omega
  have cube : 3^(a+2)=9*3^a := by rw [pow_add]; norm_num; ring
  have square : 2^(a+2)=4*2^a := by rw [pow_add]; norm_num; ring
  have shape' : 32*B=9*(3^a*q)+5 := by
    calc
      32*B=3^(a+2)*q+5 := shape
      _=9*(3^a*q)+5 := by rw [cube]; ring
  have centre : 3+32*(B/9)=3^a*q := by rw [base] at shape'; omega
  obtain ⟨left,right⟩ := ordinary_labels hp (B/9)
  rw [←base,centre] at left right
  have lo := iter_label hp (adaptive_odd_shift a q pos)
  have hi := iter_label hp (adaptive_odd_shift (a+2) q pos)
  rw [cube,square] at hi
  rw [show 9*3^a*q=9*(3^a*q) by ring,
      show 4*2^a*q=4*(2^a*q) by ring] at hi
  exact ⟨left.trans lo.symm,right.trans hi.symm⟩

/-- The only analytic input is the interval at this SAME original parent B. -/
theorem agreement_of_original_interval {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (positive : 0<B) (admit : B%9=1) (height : 3^18 ∣ 32*B-5)
    (interval : ∀ n, 0<n → 38*n<B → (P n ↔ P 1)) :
    P B ↔ P (9*B-1) := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(16+2)*q+5 := by norm_num at hq ⊢; omega
  have pq : 0<q := by norm_num at shape; omega
  obtain ⟨lo,hi⟩ := common_ternary hp admit pq shape
  have lpos : 0<2^16*q-1 := by norm_num; omega
  have hpos : 0<4*(2^16*q)-1 := by norm_num; omega
  have lsmall : 38*(2^16*q-1)<B := by norm_num at shape ⊢; omega
  have hsmall : 38*(4*(2^16*q)-1)<B := by norm_num at shape ⊢; omega
  exact lo.trans ((interval _ lpos lsmall).trans ((interval _ hpos hsmall).symm.trans hi.symm))

/-- A rank-agnostic use of the certified interval and the unchanged Below(B). -/
theorem agreement_at_original_rank {P : ℕ → Prop} {V : ℕ → ℕ}
    {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (fees : Prices bl V)
    {B : ℕ} (positive : 0<B) (admit : B%9=1)
    (parent_price : B≤V B) (below : TriplingAgreementBelowWith V P B)
    (height : 3^18 ∣ 32*B-5) : P B ↔ P (9*B-1) := by
  apply agreement_of_original_interval hp positive admit height
  intro n pn small
  exact interval_of safe hp fees below pn (lt_of_lt_of_le small parent_price)

/-- In particular, no extra discount is needed at an ordinary free parent. -/
theorem agreement_at_free_parent {P : ℕ → Prop} {bl : List (ℕ × ℕ)}
    {tree : TriplingLowClockTree.NCover} (safe : gSafe bl 38 38 tree 2 1=true)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (positive : 0<B) (admit : B%9=1) (free : Free bl B)
    (below : TriplingAgreementBelowWith (rank bl) P B)
    (height : 3^18 ∣ 32*B-5) : P B ↔ P (9*B-1) :=
  agreement_at_original_rank safe hp (prices bl) positive admit
    (by rw [rank_free free]) below height

/-- At exact height17 this same two-endpoint interval test fails at q=41.
Thus18 is the smallest uniform exponent for this specific 38-interval test. -/
theorem preceding_height_does_not_fit :
    32*165460834=3^17*41+5 ∧ 165460834%9=1 ∧ 41%3≠0 ∧
    ¬38*(4*(2^15*41)-1)<165460834 := by decide +kernel

/-- A nonempty ordinary (3;0,3) residual: every cofactor on this full ray.
This conclusion is conditional only on the original rank's 38-certificate
and its own Below hypothesis, not on a selected valuation rank. -/
theorem ordinary_303_ray {P : ℕ → Prop} {V : ℕ → ℕ}
    {bl : List (ℕ × ℕ)} {tree : TriplingLowClockTree.NCover}
    (safe : gSafe bl 38 38 tree 2 1=true)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (fees : Prices bl V) (k : ℕ)
    (parent_price : 4685366539+6198727824*k≤V (4685366539+6198727824*k))
    (below : TriplingAgreementBelowWith V P (4685366539+6198727824*k)) :
    P (4685366539+6198727824*k) ↔ P (15813112069+20920706406*k) := by
  have height : 3^18 ∣ 32*(4685366539+6198727824*k)-5 := by
    refine ⟨387+512*k,?_⟩
    norm_num
    omega
  have compare := agreement_at_original_rank safe hp fees (B:=4685366539+6198727824*k)
    (by omega) (by omega) parent_price below height
  have upper := plain (x:=(818,1296)) (y:=(307,486)) hp "HOH" (by decide +kernel)
    (32537267+43046721*k)
  change P (818+1296*(32537267+43046721*k)) ↔
    P (307+486*(32537267+43046721*k)) at upper
  rw [show 818+1296*(32537267+43046721*k)=9*(4685366539+6198727824*k)-1 by omega,
      show 307+486*(32537267+43046721*k)=15813112069+20920706406*k by omega] at upper
  exact compare.trans upper

#print axioms common_ternary
#print axioms agreement_at_original_rank
#print axioms agreement_at_free_parent
#print axioms preceding_height_does_not_fit
#print axioms ordinary_303_ray
end CollatzConjecture.TriplingOriginalParentTernaryTail
