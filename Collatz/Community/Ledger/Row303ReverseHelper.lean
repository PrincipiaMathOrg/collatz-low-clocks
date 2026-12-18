import Collatz.Community.Ledger.Ray40ShortReturnCandidate
import Collatz.Community.Ledger.ThreeHeightSixCallerWalletRank

/-! # Row-303 seven-step reverse helper on the exact selector-three ray (part lean-98c49503627d)

Formalizes n-a0dae9ba7f (tcejvan19). On the depth-8480 chart `3^4240 w = 1 + 2048 u` with
`u = 1801 + 2048 t`, the eleven-step return gives `X = 1 + 243 u`, `Y = 2 + 729 u`, and the helper
`a = 18235 + 20736 t` meets both arms (`clocks`):

* `T^10 X = T^7 a = 11540 + 13122 t`,
* `T^11 Y = T^8 (9a - 1) = 155783 + 177147 t`.

The helper is a row-303 (`a ≡ 91 mod 144`) `Cheap7`, non-height-six unit for every `t` (no `Nine`
residue occurs), so at the literal open price `old a ≤ (K·2^1119·step²·tariff)·a` (`helper_fee`). The
extra row-303 factor costs about 2^281, which still fits the depth-4240 wallet (`wallet_bound`).
The purchase (`Supports old (c v) (c v)`, `NewPurchase`, cofinality) is assembled in
`Row303ReverseHelperPurchase`. -/

namespace CollatzConjecture.Row303ReverseHelper
open Function
open Ray40IntervalCorePrice (old)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open ThreeCompanionSevenRank (Cheap7)
open ThreeHeightSixGateCertificates (Height6)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private roof bound3485 from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

/-- The reverse helper. -/
def helper (t : ℕ) : ℕ := 18235+20736*t
/-- The return parameter `u` on this chart. -/
def param (t : ℕ) : ℕ := 1801+2048*t

/-- Both full clock identities. -/
theorem clocks (t : ℕ) :
    shortcutStep^[10] (1+243*param t)=shortcutStep^[7] (helper t) ∧
    shortcutStep^[11] (2+729*param t)=shortcutStep^[8] (9*helper t-1) := by
  unfold param helper
  constructor
  · rw [show 1+243*(1801+2048*t)=437644+2^10*(486*t) by ring,
      show 18235+20736*t=18235+2^7*(162*t) by ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow]
    rw [show shortcutStep^[10] 437644=11540 by decide +kernel,
      show shortcutStep^[7] 18235=11540 by decide +kernel,
      show shortcutSlope 10 437644=27 by decide +kernel,
      show shortcutSlope 7 18235=81 by decide +kernel]
    ring
  · rw [show 2+729*(1801+2048*t)=1312931+2^11*(729*t) by ring,
      show 9*(18235+20736*t)-1=164114+2^8*(729*t) by omega,
      shortcutIterate_add_pow,shortcutIterate_add_pow]
    rw [show shortcutStep^[11] 1312931=155783 by decide +kernel,
      show shortcutStep^[8] 164114=155783 by decide +kernel,
      show shortcutSlope 11 1312931=243 by decide +kernel,
      show shortcutSlope 8 164114=243 by decide +kernel]

/-- The helper is a positive row-303 `Cheap7` unit of height below six, for every `t`. -/
theorem helper_cheap (t : ℕ) :
    Cheap7 (helper t) ∧ ¬Height6 (helper t) ∧ helper t%9=1 ∧ helper t%144=91 ∧ 0<helper t := by
  have h := ThreeHeightSixGateCertificates.safe_at
    (f := (⟨18235,20736⟩ : ThreeHeightSixGateCertificates.Form)) (by decide +kernel) t
  exact ⟨h.1,h.2.1,h.2.2,by unfold helper; omega,by unfold helper; omega⟩

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

/-- The row-303 surcharge `step² · tariff` of the common rank. -/
abbrev surcharge : ℕ :=
  (ThreeLowPairRank.step ThreeRow303Closed.budget*ThreeLowPairRank.step ThreeRow303Closed.budget)*
    ThreeLowPairRank.tariff

private theorem regroup {k p s r a h : ℕ} (hh : h ≤ r*a) : k*(p*(s*h)) ≤ (k*p*(s*r))*a :=
  calc k*(p*(s*h)) ≤ k*(p*(s*(r*a))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))
    _ = (k*p*(s*r))*a := by ring

/-- The literal old price of the helper. -/
theorem helper_fee (t : ℕ) : old (helper t) ≤ (K*2^1119*surcharge)*helper t := by
  classical
  obtain ⟨cheap,six,unit,row,pos⟩ := helper_cheap t
  have row288 : helper t%288=91 := by unfold helper; omega
  have off : ¬Mark (helper t) := fun hit => by have h := hit.1.1; omega
  have live : ¬ThreeRow224Price.Live (helper t) := by
    rintro ⟨_,r|r⟩ <;> omega
  have fac : ThreeLowPairRank.factor ThreeRow303Closed.budget (helper t)=
      ThreeLowPairRank.step ThreeRow303Closed.budget*ThreeLowPairRank.step ThreeRow303Closed.budget := by
    unfold ThreeLowPairRank.factor
    split_ifs with hc
    · exact absurd row288 hc.2.2
    · exact absurd row288 hc.2.2
    · rfl
  have tariffBound : ThreeHeightSixRank.W (helper t) ≤ ThreeLowPairRank.tariff*helper t :=
    ThreeHeightSixCallerWalletRank.tariff _ cheap six pos unit
  have stockEq : stock (helper t)=2^1119*(ThreeLowPairRank.factor ThreeRow303Closed.budget (helper t)*
      ThreeHeightSixRank.W (helper t)) := by
    change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) (helper t) = _
    rw [ThreeRow224Price.W,ite_eq_right live,roof]
    rfl
  have eq : old (helper t)=K*stock (helper t) := Row314CostlyTerminalLift.at_retained off
  rw [eq,stockEq,fac]
  exact regroup tariffBound

private theorem lift {D S x y p r : ℕ} (h : 9*D*(x+1) ≤ 32*y) (hs : S*p ≤ r) (hp : 0<p) :
    9*(D*S)*(p*x+1) ≤ 32*(r*y) := by
  have step : p*x+1 ≤ p*(x+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  calc 9*(D*S)*(p*x+1) ≤ 9*(D*S)*(p*(x+1)) := Nat.mul_le_mul_left _ step
    _ = (S*p)*(9*D*(x+1)) := by ring
    _ ≤ r*(32*y) := Nat.mul_le_mul hs h
    _ = 32*(r*y) := by ring

/-- The depth-4240 wallet bound for the row-303 surcharge. -/
theorem wallet_bound : 9*(K*2^1119*surcharge)*(3^4240+1) ≤ 32*4^4240 := by
  have base : 9*(K*2^1119)*(3^3485+1) ≤ 32*4^3485 := by
    simpa only [Nat.mul_assoc] using bound3485
  have hs : surcharge*3^755 ≤ 4^755 := by decide +kernel
  have lifted := lift base hs (Nat.pos_of_ne_zero (pow_ne_zero 755 (by norm_num)))
  rw [← pow_add, ← pow_add] at lifted
  have e : (755+3485 : ℕ)=4240 := rfl
  rw [e] at lifted
  exact lifted

#print axioms clocks
#print axioms helper_cheap
#print axioms helper_fee
#print axioms wallet_bound
end CollatzConjecture.Row303ReverseHelper
