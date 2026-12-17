import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.ThreeRow303Closed

namespace CollatzConjecture.Row314PhysicalPool
open TriplingNineStackedThree (Bottom rank weight nonbottom_step_W)
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open ThreeHeightSixRank (W)
open ThreeRow224Price (Live live_of_cheap)
open private cap cap_bound off_price earlier_floor from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private retained from Collatz.Community.Ledger.ThreeLowPairRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
set_option maxRecDepth 68000
set_option maxHeartbeats 42000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {H b N : ℕ}

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
abbrev Stock (P : ℕ → Prop) (H : ℕ) :=
  ∀ c, Live c → 81*c < 2^68*H → Q P c
abbrev allowance (N : ℕ) := cap*weight 5*(196609*N)

theorem height5 (inv : Inv P) (stock : Stock P H)
    (row : b%576=523) (room : 81*b < 2^34*H) : Q P b := by
  obtain ⟨k,rfl⟩ : ∃ k, b=523+576*k := ⟨b/576,by omega⟩
  refine Row303HeightFiveFullCover.pay inv k ?_
  intro c cheap tag _ _ le
  apply stock c (live_of_cheap cheap tag)
  norm_num at le room ⊢
  omega

theorem five_or_live (inv : Inv P) (stock : Stock P H)
    (cheap : Cheap7 b) (six : ¬Height6 b) (away : b%288 ≠ 91)
    (room : 81*b < 2^34*H) : Q P b := by
  by_cases row : b%288=244 ∨ b%288=82
  · apply stock b (live_of_cheap cheap row)
    norm_num at room ⊢
    omega
  apply height5 inv stock _ room
  rcases cheap with ⟨r,_⟩ | ⟨r,u,_,_⟩ | ⟨r,_,_,_⟩
  · omega
  · by_contra h
    exact six ⟨r,by omega,u⟩
  · omega

theorem height4 (inv : Inv P) (stock : Stock P H)
    (row : b%288=91) (room : 81*b < H) : Q P b := by
  obtain ⟨k,rfl⟩ : ∃ k, b=91+288*k := ⟨b/288,by omega⟩
  refine ThreeHeightFourFullCoverage.pay_all inv k ?_
  intro c cheap six away _ _ le
  apply five_or_live inv stock cheap six away
  norm_num at le ⊢
  omega

theorem height45 (inv : Inv P) (stock : Stock P H)
    (row : b%288=91 ∨ b%576=523) (room : 81*b < H) : Q P b := by
  rcases row with r|r
  · exact height4 inv stock r room
  exact height5 inv stock r (by norm_num <;> omega)

theorem physical (inv : Inv P) (stock : Stock P H)
    (low : ThreeLowPairRank.Open b) (room : 81*b < H) : Q P b := by
  by_cases tag : b%288=244 ∨ b%288=82
  · apply stock b ⟨low,tag⟩
    norm_num
    omega
  apply height45 inv stock _ room
  rcases low with ⟨k,eq,_⟩ | ⟨i,eq,under,_,_⟩ | ⟨k,eq,_⟩
  · omega
  · change ¬64 ∣ 272+432*i at under
    omega
  · omega

theorem floor (bottom : Bottom b) : 81*b ≤ W b := by
  have h := earlier_floor b bottom
  unfold W
  split
  · exact h
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < ThreeCompanionSevenRank.K))

theorem no_markup (c : ℕ) : ThreeLowPairRank.W 0 c = W c := by
  classical
  unfold ThreeLowPairRank.W ThreeLowPairRank.factor ThreeLowPairRank.step
  split_ifs <;> simp

/-- Descend only inside the old height-six order. A retained comparison
uses the zero-budget instance. A physical cover pays each open one. -/
theorem local_step (inv : Inv P) (stock : Stock P H)
    (pos : 0 < b) (unit : b%9=1) (room : W b < H)
    (below : TriplingAgreementBelowWith W P b) : Q P b := by
  by_cases bottom : Bottom b
  · by_cases low : ThreeLowPairRank.Open b
    · exact physical inv stock low ((floor bottom).trans_lt room)
    apply retained (D:=0) inv bottom low
    intro c cp cu lt
    rw [no_markup,no_markup] at lt
    exact below c cp cu lt
  exact nonbottom_step_W inv (W:=W) (M:=cap) (by decide +kernel)
    (fun c _ _ => cap_bound c) (fun c _ _ off => off_price c off) pos unit bottom below

theorem inside (inv : Inv P) (stock : Stock P H)
    (pos : 0 < b) (unit : b%9=1) (room : W b < H) : Q P b := by
  suffices go : ∀ k c, W c=k → 0 < c → c%9=1 → k < H → Q P c from
    go _ b rfl pos unit room
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c eq cp cu ch
    subst k
    refine local_step inv stock cp cu ch ?_
    intro d dp du lt
    exact ih _ lt d rfl dp du (lt.trans ch)

theorem low (inv : Inv P) (stock : Stock P (allowance N)) (t : ℕ)
    (small : 10+288*t < 196609*N) : Q P (10+288*t) := by
  apply inside inv stock (by omega) (by omega)
  apply (cap_bound _).trans_lt
  rw [rank,ite_eq_left (Row314SharperInterval.low_free t)]
  unfold allowance
  rw [←Nat.mul_assoc cap]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left cap (rank_cap _))).trans_lt
    (Nat.mul_lt_mul_of_pos_left small (by decide +kernel))

theorem interval_of_live (inv : Inv P) (stock : Stock P (allowance N)) :
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) :=
  EvenCoverCert.invariant_below_of_low0 inv N (low inv stock)

#print axioms height5
#print axioms five_or_live
#print axioms height4
#print axioms height45
#print axioms physical
#print axioms floor
#print axioms no_markup
#print axioms local_step
#print axioms inside
#print axioms low
#print axioms interval_of_live
end CollatzConjecture.Row314PhysicalPool
