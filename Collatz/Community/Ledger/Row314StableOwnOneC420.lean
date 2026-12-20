import Collatz.Community.Ledger.Row314StableOwnOneCore
import Collatz.Community.Ledger.Row314C420OwnOneCore

namespace CollatzConjecture.Row314StableOwnOne
open ThreeHeightSixGateCertificates (Avoids)
set_option maxHeartbeats 72000000
set_option maxRecDepth 40000

private theorem avoids_released {rs} (keep : Retained rs) : Row314C420OwnOne.AvoidCell rs := by
  cases keep <;> decide +kernel

theorem donor_subset_c420 {b : ℕ} (hit : Donors b) : Row314C420OwnOne.Donors b := by
  refine ⟨donor_subset hit,?_⟩
  obtain ⟨_,list,keep,r,mem,eq⟩ := hit
  have abst : Avoids r.gate.form.constant r.gate.form.slope (2304*864) (2098+2304*420) :=
    of_decide_eq_true (List.all_eq_true.mp (avoids_released keep) r mem)
  intro inside
  have h1 : Nat.ModEq r.gate.form.slope b r.gate.form.constant := eq
  have h2 : Nat.ModEq (2304*864) b (2098+2304*420) := by
    change b%(2304*864)=(2098+2304*420)%(2304*864)
    rw [Nat.mod_eq_of_lt (by decide : 2098+2304*420 < 2304*864)]
    exact inside
  have l := Nat.ModEq.of_dvd (Nat.gcd_dvd_left r.gate.form.slope (2304*864)) h1
  have u := Nat.ModEq.of_dvd (Nat.gcd_dvd_right r.gate.form.slope (2304*864)) h2
  exact abst (l.symm.trans u)

#print axioms donor_subset_c420
end CollatzConjecture.Row314StableOwnOne
