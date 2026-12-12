import Collatz.Community.Ledger.Zero81RankPurchases
namespace CollatzConjecture.NineSingleExample
open Original54HeightOneBook (pair)
open Zero81RankPurchases
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private cheap303_price from Collatz.Community.Ledger.ThreeHeightFourNineRank
open private shared_bottom_ge from Collatz.Community.Ledger.ThreeDeepShiftRank
open TriplingNineStackedThree
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000
def B (t : ℕ) := 893551348+918330048*t
def H (t : ℕ) := 18805855483+19327352832*t

theorem physical (t : ℕ) : B t=244+576*(1551304+1594323*t) := by unfold B;ring

theorem meetings (t : ℕ) : shortcutStep^[25] (H t)=B t ∧
    shortcutStep^[29] (9*H t-1)=shortcutStep^[4] (9*B t-1) := by
  have l:=lift (by decide +kernel : pair 25 0 18805855483 893551348 19327352832 918330048) t
  have h:=lift (by decide +kernel : pair 29 4 169252699346 8041962131 173946175488 8264970432) t
  change shortcutStep^[25] (H t)=B t at l
  have e1 : 9*H t-1=169252699346+173946175488*t := by unfold H;omega
  have e2 : 9*B t-1=8041962131+8264970432*t := by unfold B;omega
  exact ⟨l,e1 ▸ e2 ▸ h⟩

theorem price (t : ℕ) : ThreeHeightSixRank.W (H t)=81*H t := by
  let x:=H t
  change ThreeHeightSixRank.W x=81*x
  have p : x%1152=379 := by unfold x H;omega
  have safe : Safe x := by
    constructor
    · omega
    · unfold ThreeHeightFourNineRank.Nine
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  obtain ⟨m,nine⟩:=safe
  have row : x%144=91 := by omega
  have n64 : ¬64∣3*x-1 := by rintro ⟨i,e⟩;omega
  have n7 : ¬2^7∣3*x-1 := fun h=>n64 ((by decide : 64∣2^7).trans h)
  have n12 : ¬2^12∣3*x-1 := fun h=>n64 ((by decide : 64∣2^12).trans h)
  have n21 : ¬2^21∣3*x-1 := fun h=>n64 ((by decide : 64∣2^21).trans h)
  have h6 : ¬ThreeHeightSixGateCertificates.Height6 x := fun h=>n64 h.2.1
  have c7 : ThreeCompanionSevenRank.Cheap7 x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  have deep : ThreeDeepShiftRank.Cheap x := Or.inr (Or.inl ⟨row,n7,m,nine⟩)
  delta ThreeHeightSixRank.W
  rw [ite_eq_left ⟨c7,h6⟩]
  delta ThreeCompanionSevenRank.W
  rw [ite_eq_left c7]
  delta ThreeDeepShiftRank.W
  rw [ite_eq_left deep]
  delta ThreeAllRowsDropRank.W
  rw [ite_eq_left (Or.inr (Or.inl ⟨row,n12,m,nine⟩))]
  let i:=x/144
  have e : x=91+144*i := by unfold i;omega
  have lo : ¬2^21∣272+432*i := by
    have h : 272+432*i=3*x-1 := by omega
    rw [h];exact n21
  have fee : i%8≠5 := by unfold i;omega
  rw [e] at m nine ⊢
  exact cheap303_price i lo m nine fee

theorem budget57 (k : ℕ) : let b:=244+576*k
    81*(57*b) ≤ ThreeHeightSixRank.W b := by
  let b:=244+576*k
  have bot : Bottom b := Or.inl (by unfold b;omega)
  have non : b%144≠91 := by unfold b;omega
  have old : ThreeHeightFourTransferRank.W b=57*ThreeSharedEndpointRank.W b := by
    delta ThreeHeightFourTransferRank.W;apply ite_eq_right;exact fun h=>non h.1
  calc 81*(57*b)=57*(81*b) := by ring
       _ ≤ 57*ThreeSharedEndpointRank.W b := Nat.mul_le_mul_left 57 (shared_bottom_ge b bot)
       _ = ThreeHeightFourTransferRank.W b := old.symm
       _ ≤ ThreeHeightFourNineRank.W b := by delta ThreeHeightFourNineRank.W;split <;> omega
       _ ≤ ThreeAllRowsDropRank.W b := by delta ThreeAllRowsDropRank.W;split <;> omega
       _ ≤ ThreeDeepShiftRank.W b := by delta ThreeDeepShiftRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)
       _ ≤ ThreeCompanionSevenRank.W b := by delta ThreeCompanionSevenRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)
       _ ≤ ThreeHeightSixRank.W b := by delta ThreeHeightSixRank.W;split;exact le_rfl;exact Nat.le_mul_of_pos_left _ (by decide)


theorem strict (t : ℕ) : ThreeHeightSixRank.W (H t)<ThreeHeightSixRank.W (B t) := by
  rw [price]
  apply lt_of_lt_of_le _ (physical t ▸ budget57 (1551304+1594323*t))
  unfold B H
  omega

theorem paid (t : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B t)) :
    P (B t) ↔ P (9*B t-1) := by
  have visit (n k : ℕ) : P n↔P (shortcutStep^[k] n) := by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [Function.iterate_succ_apply'];exact ih.trans (inv _)
  obtain ⟨l,h⟩:=meetings t
  have lo:=visit (H t) 25
  rw [l] at lo
  have hi:=visit (9*H t-1) 29
  rw [h] at hi
  have purchased:=below (H t) (by unfold H;omega) (by unfold H;omega) (strict t)
  exact lo.symm.trans (purchased.trans (hi.trans (visit _ 4).symm))

#print axioms meetings
#print axioms price
#print axioms strict
#print axioms paid
end CollatzConjecture.NineSingleExample
