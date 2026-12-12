import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift

namespace CollatzConjecture.TriplingThirtyFiveLapExtension
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

private theorem lap_checked :
    follow (fun _ => false) (110569,110592) (digits "OHOOOOHOOOHHI") =
      some (118075,118098) := by decide +kernel

/-- A native lap lowers the binary height of r+1 by eleven. -/
theorem lap {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    P (54*(2047+2048*j)+31) ↔ P (54*(2186+2187*j)+31) := by
  have h := walk_label hp (afford:=(fun _ => false)) (k:=j) (by
    intro c positive admitted allowed
    cases allowed) (digits "OHOOOOHOOOHHI") (110569,110592) (118075,118098) lap_checked
  change P (110569+110592*j) ↔ P (118075+118098*j) at h
  rw [show 54*(2047+2048*j)+31=110569+110592*j by omega,
      show 54*(2186+2187*j)+31=118075+118098*j by omega]
  exact h

private theorem h7_checked :
    follow (pay marks 4826 19456) (6889,27648) (digits "OHOOOOHODDIIIRHHHIIII") =
      some (63,256) := by decide +kernel

/-- The uncharged half of the exact height-seven band, for all ternary cofactors. -/
theorem heightSevenFree {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 38*(127+512*j) ≤ V B) :
    P (54*(127+512*j)+31) ↔ P (63+256*j) := by
  have room : 4826+19456*j ≤ V B := by omega
  have h := g_label hp prices room below (k:=j) h7_checked
  change P (6889+27648*j) ↔ P (63+256*j) at h
  rw [show 54*(127+512*j)+31=6889+27648*j by omega]
  exact h

private theorem parameter_checked :
    follow (pay marks 6140 7776) (27625,34992) (digits "DRDI") =
      some (8185,10368) := by decide +kernel

/-- A one-purchase return to a smaller member of the same original chart. -/
theorem smallerParameter {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : 12*(511+648*j)+7 < V B) :
    P (54*(511+648*j)+31) ↔ P (54*(151+192*j)+31) := by
  have room : 6140+7776*j ≤ V B := by omega
  have h := g_label hp prices room below (k:=j) parameter_checked
  change P (27625+34992*j) ↔ P (8185+10368*j) at h
  rw [show 54*(511+648*j)+31=27625+34992*j by omega,
      show 54*(151+192*j)+31=8185+10368*j by omega]
  exact h

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def lapCount (h : ℕ) : ℕ := (h-31)/11
private def input (h : ℕ) : ℕ := 2^h-1
private def stride (h : ℕ) : ℕ := 2^(h+1)
private def landingStride (h : ℕ) : ℕ :=
  2^(h-11*lapCount h)*3^(7*lapCount h)
private def landing (h : ℕ) : ℕ := (landingStride h-2)/2

private def laps : ℕ → List ℕ
  | 0 => []
  | n+1 => digits "OHOOOOHOOOHHI" ++ laps n

private def returnWord (h : ℕ) : List ℕ :=
  laps (lapCount h) ++ digits "OHOOOOHODDIIIRHHHIIII"

private def validHeight (h : Fin 141) : Prop :=
  8 ≤ h.val →
    follow (pay marks (38*input h.val) (38*stride h.val))
      (54*input h.val+31,54*stride h.val) (returnWord h.val) =
        some (landing h.val, landingStride h.val) ∧
    0 < landing h.val ∧ landing h.val < input h.val ∧ landingStride h.val ≤ stride h.val

private instance (h : Fin 141) : Decidable (validHeight h) := by
  unfold validHeight
  infer_instance

private theorem height_table : ∀ h : Fin 141, validHeight h := by decide +kernel

/-- The literal M35 wallet funds the exact height shell and every odd cofactor. -/
theorem returnAtHeight {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (h k : ℕ)
    (lo : 8 ≤ h) (hi : h ≤ 140) (budget : 38*((2^h-1)+2^(h+1)*k) ≤ V B) :
    ∃ y, 0 < y ∧ y < (2^h-1)+2^(h+1)*k ∧
      (P (54*((2^h-1)+2^(h+1)*k)+31) ↔ P y) := by
  let a := input h
  let s := stride h
  let b := landing h
  let t := landingStride h
  obtain ⟨word, pos, small, slope⟩ := height_table ⟨h, by omega⟩ lo
  change follow (pay marks (38*a) (38*s)) (54*a+31,54*s) (returnWord h) =
    some (b,t) at word
  change 0 < b at pos
  change b < a at small
  change t ≤ s at slope
  change 38*(a+s*k) ≤ V B at budget
  have room : 38*a+(38*s)*k ≤ V B := by
    simpa only [Nat.mul_add, Nat.mul_assoc] using budget
  have label := g_label hp price room below (k:=k) word
  change (P ((54*a+31)+(54*s)*k) ↔ P (b+t*k)) at label
  change ∃ y, 0 < y ∧ y < a+s*k ∧ (P (54*(a+s*k)+31) ↔ P y)
  have scaled := Nat.mul_le_mul_right k slope
  refine ⟨b+t*k, by omega, by omega, ?_⟩
  rw [show 54*(a+s*k)+31=(54*a+31)+(54*s)*k by
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega]
  exact label

/-- A single theorem for the whole height-8-through-140 band and the original parent. -/
theorem returnOfHeight {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (lo : 8 ≤ h) (hi : h ≤ 140) (odd : Odd m) (shape : r+1=2^h*m)
    (budget : 38*r ≤ V B) :
    ∃ y, 0 < y ∧ y < r ∧ (P (54*r+31) ↔ P y) := by
  obtain ⟨k,hk⟩ := odd
  have pos : 0 < (2:ℕ)^h := by positivity
  have prod : (2:ℕ)^h*m=2^h+2^(h+1)*k := by
    rw [hk,pow_succ]
    ring
  have rform : r=(2^h-1)+2^(h+1)*k := by omega
  rw [rform] at budget ⊢
  exact returnAtHeight hp price below h k lo hi budget

theorem returnOfHeightLiteral {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B r h m : ℕ} (below : TriplingAgreementBelowWith (rank marks) P B)
    (lo : 8 ≤ h) (hi : h ≤ 140) (odd : Odd m) (shape : r+1=2^h*m)
    (budget : 38*r ≤ rank marks B) :
    ∃ y, 0 < y ∧ y < r ∧ (P (54*r+31) ↔ P y) :=
  returnOfHeight hp (prices marks) below lo hi odd shape budget

#print axioms lap
#print axioms heightSevenFree
#print axioms smallerParameter
#print axioms returnOfHeightLiteral

end CollatzConjecture.TriplingThirtyFiveLapExtension
