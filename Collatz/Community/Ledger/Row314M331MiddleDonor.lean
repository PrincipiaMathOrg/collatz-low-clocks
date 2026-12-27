import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.TwoHelperCatalogCarry
import Collatz.Community.Ledger.Row314M331OwnerLow

namespace CollatzConjecture.Row314M331MiddleDonor

open Row314CommonRank (Paid parent)
open Row314TwoFamilyIndependentPointed (fee)
open Row314TwoFamilyIndependentFootprints (CheapSix Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high fee
abbrev issuer (s : ℕ) := 80509935+127401984*s
abbrev owner (s : ℕ) := 23186861362+36691771392*s
abbrev helper (s : ℕ) := 293127726898+463856467968*s
abbrev binary (v : ℕ) := 863645+1048576*v
abbrev trit (n : ℕ) := 165714+531441*n

theorem parent_issuer (s : ℕ) : parent (issuer s) = owner s := by
  change 82+288*(80509935+127401984*s) = 23186861362+36691771392*s
  omega

theorem owner_off_floor (s : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (owner s) := by
  rintro (low | ⟨t,eqn,_⟩ | ⟨t,eqn,_⟩)
  · exact Row314M331OwnerLow.no_low s low
  · change 23186861362+36691771392*s=82+288*(127+288*t) at eqn
    omega
  · change 23186861362+36691771392*s=82+288*(1007+1728*t) at eqn
    omega

theorem owner_budget (s : ℕ) : 2^65 * owner s ≤ stock (owner s) := by
  apply TwoHelperCatalogCarry.at_five_off_floor (R:=CheapSix) (A:=LowDonors) (X:=Donors)
    grade ThreeRow224Closed.scale
  · dsimp [owner]; omega
  · unfold Row314OwnThreeFourFive.Raised; dsimp [owner]; omega
  · exact owner_off_floor s

abbrev ray (k : ℕ) := 7892904754 + 14693280768*k

/-- The full physical family uses Foot slot 16 at the natural book index 2*k. -/
private theorem ray_ticket (k : ℕ) : Row314PositiveFloor.Ticket (ray k) := by
  refine ⟨by dsimp [ray]; omega, by unfold Row314OwnThreeFourFive.Raised; dsimp [ray]; omega, ?_⟩
  apply Or.inr
  apply Or.inl
  refine ⟨95159+177147*k, ?_, ?_⟩
  · change ray k = 82+288*(127+288*(95159+177147*k))
    dsimp [ray]; omega
  · refine ⟨Row314FootRank.b729_54, .of729_54,
      Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (82+288*(226+512*(95159+177147*k))) % 13060694016 = 14031830674 % 13060694016
    omega

private theorem ray_stock (k : ℕ) : stock (ray k) = ray k := by
  have ht := ray_ticket k
  exact stock_floor ht.1 ht.2.1 ht.2.2

/-- The parameter of the registered Foot gate is twice the index on `ray`. -/
theorem helper_stock (n : ℕ) : stock (helper (binary (trit n))) = helper (binary (trit n)) := by
  have eqn : helper (binary (trit n)) = ray (5485624947517+17592186044416*n) := by
    dsimp [helper,binary,trit,ray]; omega
  rw [eqn,ray_stock]

private theorem segment (k a s d b e n : ℕ)
    (hs : s=2^k*d) (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,←Nat.mul_assoc,hd]

private theorem ownerLower (v : ℕ) : shortcutStep^[20] (owner (binary v)) = 594833800973273+722204136308736*v := by
  have origin : owner (binary v) = 31688688090705202+38474110879137792*v := by dsimp [owner,binary]; omega
  rw [origin]
  rw [show 20 = 2+18 by decide, Function.iterate_add_apply,
    segment 18 31688688090705202 38474110879137792 146767085568 2379335203893092 2888816545234944 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 2 2379335203893092 2888816545234944 722204136308736 594833800973273 722204136308736 v (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem helperLower (v : ℕ) : shortcutStep^[30] (helper (binary v)) = 594833800973273+722204136308736*v := by
  have origin : helper (binary v) = 400607612405950258+486388759756013568*v := by dsimp [helper,binary]; omega
  rw [origin]
  rw [show 30 = 12+18 by decide, Function.iterate_add_apply,
    segment 18 400607612405950258 486388759756013568 1855425871872 3342166322066549 4057816381784064 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 12 3342166322066549 4057816381784064 990677827584 594833800973273 722204136308736 v (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem ownerUpper (v : ℕ) : shortcutStep^[44] (9*owner (binary v)-1) = 508738451637149+617673396283947*v := by
  have origin : 9*owner (binary v)-1 = 285198192816346817+346266997912240128*v := by dsimp [owner,binary]; omega
  rw [origin]
  rw [show 44 = 26+18 by decide, Function.iterate_add_apply,
    segment 18 285198192816346817 346266997912240128 1320903770112 21414016835037823 25999348907114496 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 26 = 8+18 by decide, Function.iterate_add_apply,
    segment 18 21414016835037823 25999348907114496 99179645184 43412347873036714 52708129816230144 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 8 43412347873036714 52708129816230144 205891132094649 508738451637149 617673396283947 v (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem helperUpper (v : ℕ) : shortcutStep^[54] (9*helper (binary v)-1) = 508738451637149+617673396283947*v := by
  have origin : 9*helper (binary v)-1 = 3605468511653552321+4377498837804122112*v := by dsimp [helper,binary]; omega
  rw [origin]
  rw [show 54 = 36+18 by decide, Function.iterate_add_apply,
    segment 18 3605468511653552321 4377498837804122112 16698832846848 2436439248786513653 2958148142320582656 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 36 = 18+18 by decide, Function.iterate_add_apply,
    segment 18 2436439248786513653 2958148142320582656 11284439629824 60979758877900376 74037208411275264 v (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 18 60979758877900376 74037208411275264 282429536481 508738451637149 617673396283947 v (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Both straight contacts hold on the whole binary header, at the original two clock pairs. -/
theorem contacts (v : ℕ) :
    shortcutStep^[20] (owner (binary v)) = shortcutStep^[30] (helper (binary v)) ∧
    shortcutStep^[44] (9*owner (binary v)-1) = shortcutStep^[54] (9*helper (binary v)-1) :=
  ⟨(ownerLower v).trans (helperLower v).symm, (ownerUpper v).trans (helperUpper v).symm⟩

theorem cheaper (n : ℕ) :
    stock (helper (binary (trit n))) < stock (owner (binary (trit n))) := by
  rw [helper_stock]
  apply Nat.lt_of_lt_of_le _ (owner_budget _)
  dsimp [helper,owner,binary,trit]; omega

/-- Original stock pays the M331 owner on every natural point of the indicated binary/trit intersection. -/
theorem paid (n : ℕ) : Paid stock (issuer (binary (trit n))) := by
  obtain ⟨lo,hi⟩ := contacts (trit n)
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [parent_issuer]
  refine ⟨helper (binary (trit n)), by dsimp [helper]; omega,
    by dsimp [helper]; omega, cheaper n, ⟨20,30,lo⟩, ⟨44,54,hi⟩⟩

/-- Every original residual at this issuer requires the negation of the purchase above. -/
theorem not_residual (F Keep Extra : ℕ → Prop) (n : ℕ) :
    ¬Row314CostedPointed.Residual Row314FootRank.high fee F Keep Extra (issuer (binary (trit n))) :=
  fun residual => residual.2.2.2.1 (paid n)

end CollatzConjecture.Row314M331MiddleDonor
