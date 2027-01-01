import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314RebookCompSixCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314JointOwnOne
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314FShieldConstructor

/-!
# D56 Shield on the 818933 trit of B14 issuer 4244

Positive Shield certificate for `u = 818933 + 1594323*z`,
`D = 1381193018377701778 + 2^56 * 27 * u`, discharged through the landed
generic constructor `Row314FShieldConstructor.shield_F_of_gate_ticket`
with gate `b6561_858[12]` and ticket `tickets81_24[0]` (parameters from
findings n-0ab8449b19, exact-verified).  Chain: landed Row314 catalogue
+ generic constructor -> Shield D progression -> Guarded B14 owner 4244
Residual exclusion (price wrapper / owner payment not formalized here)
-> Remaining / `noDivergentOrbit`.  Necessity (other trits), the price
wrapper, and both open steps remain open; Collatz is not proved.
-/

namespace CollatzConjecture.Row314D56Shield818933
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem seeds_b6561_858 :
    Row314RebookCompSix.seeds Row314FootRank.b6561_858 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel

theorem gate_b6561_858_12 :
    (Row314FootRank.b6561_858[12]'(by decide)).form = ⟨6230707858, 5509980288⟩ ∧
      Row314FootRank.b6561_858[12]'(by decide) ∈ Row314FootRank.b6561_858 :=
  ⟨by decide +kernel, List.getElem_mem _⟩

theorem ticket_tickets81_24_0 :
    (Row314JointOwnOne.tickets81_24[0]'(by decide)).gate.form = ⟨6124978, 4718592⟩ ∧
      Row314JointOwnOne.tickets81_24[0]'(by decide) ∈ Row314JointOwnOne.tickets81_24 :=
  ⟨by decide +kernel, List.getElem_mem _⟩

/-- Shield on the whole 818933 trit progression, with the %576 address. -/
theorem shield_D56_818933 : ∀ z,
    Row314TwoFamilyIndependentFootprints.Shield
        (1593280605966104214833554 + 3101843146481947279097856 * z) ∧
      (1593280605966104214833554 + 3101843146481947279097856 * z) % 576 = 82 :=
  Row314FShieldConstructor.shield_F_of_gate_ticket
    (α := 289162668954742) (β := 562949953421312)
    (γ := 1852730733410223) (δ := 3606947894919168)
    .of6561_858 .b6561_858 seeds_b6561_858
    gate_b6561_858_12.2 gate_b6561_858_12.1
    .btickets81_24 ticket_tickets81_24_0.2 ticket_tickets81_24_0.1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- The same progression in the part's `u = 818933 + 1594323*z` coordinates. -/
theorem shield_D56_818933_u : ∀ z,
    Row314TwoFamilyIndependentFootprints.Shield
      (1381193018377701778 + 2^56 * 27 * (818933 + 1594323 * z)) := by
  intro z
  have h := (shield_D56_818933 z).1
  have e : 1381193018377701778 + 2^56 * 27 * (818933 + 1594323 * z)
      = 1593280605966104214833554 + 3101843146481947279097856 * z := by ring
  rw [e]; exact h

end CollatzConjecture.Row314D56Shield818933
