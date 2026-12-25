import Collatz.Community.Ledger.Row314OwnerExclusion
import Collatz.Community.Ledger.Row314OwnerContact

namespace CollatzConjecture.Row314HardOwner
open Row314OwnerContact (r v payment)
open Row314OwnerExclusion (Stops exclude)
open WalletHardSharpSpine (a)
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 8192

variable {t : ℕ}

theorem address (cut : 2^115 ∣ a t) : ∃ n, t=r+2^115*n := by
  obtain ⟨w,eq⟩ := cut
  have e := WalletHardSharpSpine.affine 0 t
  rw [Nat.zero_add,eq] at e
  have known : a 0+3^44*r=2^115*v := by decide +kernel
  have cong : a 0+3^44*t ≡ a 0+3^44*r [MOD 2^115] := by
    rw [←e,known]
    change (2^115*w)%2^115=(2^115*v)%2^115
    simp
  have same : t ≡ r [MOD 2^115] :=
    (Nat.ModEq.add_left_cancel' (a 0) cong).cancel_left_of_coprime
      (by decide +kernel : Nat.Coprime (2^115) (3^44))
  have rem : t%2^115=r :=
    Eq.trans (show t%2^115=r%2^115 from same) (by decide +kernel)
  have val := Nat.mod_add_div t (2^115)
  rw [rem] at val
  exact ⟨t/2^115,val.symm⟩

theorem on_ray (n : ℕ) : Stops (r+2^115*n) := by
  obtain ⟨c,ticket,lt,l,u⟩ := payment n
  exact exclude ticket lt l u

theorem excluded (cut : 2^115 ∣ a t) : Stops t := by
  obtain ⟨n,rfl⟩ := address cut
  exact on_ray n

#print axioms address
#print axioms on_ray
#print axioms excluded
end CollatzConjecture.Row314HardOwner
