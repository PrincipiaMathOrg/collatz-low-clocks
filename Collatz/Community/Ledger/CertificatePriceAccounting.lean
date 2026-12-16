import Mathlib.Tactic

/-!
Certificate encoding price accounting (lean-471331088e99).

Exact rational price layer: witness price `7.811e-4 = 7811/10000000`,
wallet index delta `53357`.  Positivity/bounds, total price for `n`
witnesses, budget accounting, and the closing-partition implication
under explicit hypotheses (bridge witnesses / partition step are
hypotheses, not proved here).
-/

namespace CertificatePriceAccounting

def witnessPrice : Rat := 7811 / 10000000

def walletDelta : Nat := 53357

theorem witnessPrice_pos : 0 < witnessPrice := by
  unfold witnessPrice; norm_num

theorem witnessPrice_lt : witnessPrice < 1 / 1000 := by
  unfold witnessPrice; norm_num

theorem witnessPrice_eq : witnessPrice = 7811 / 10000000 := rfl

/-- Total price of `n` witnesses. -/
def totalPrice (n : Nat) : Rat := n * witnessPrice

theorem totalPrice_eq (n : Nat) :
    totalPrice n = n * 7811 / 10000000 := by
  unfold totalPrice witnessPrice; ring

theorem totalPrice_mono {a b : Nat} (h : a ≤ b) :
    totalPrice a ≤ totalPrice b := by
  unfold totalPrice
  apply mul_le_mul_of_nonneg_right _ (le_of_lt witnessPrice_pos)
  exact_mod_cast h

/-- Budget accounting: if `n * 7811 ≤ budget * 10000000` (integers),
the total witness price is within budget. -/
theorem total_price_le_budget {n budget : Nat}
    (h : n * 7811 ≤ budget * 10000000) :
    totalPrice n ≤ budget := by
  rw [totalPrice_eq]
  rw [div_le_iff₀ (by norm_num : (0 : Rat) < 10000000)]
  have h' : (n : Rat) * 7811 ≤ budget * 10000000 := by
    exact_mod_cast h
  calc (n : Rat) * 7811 ≤ budget * 10000000 := h'
    _ = budget * 10000000 := by ring

/-- Delta accounting: indices shifted by the wallet delta stay ordered,
and a bridge witness at index `i + delta` is above `i`. -/
theorem delta_gt (i : Nat) : i < i + walletDelta := by
  unfold walletDelta; omega

theorem delta_mono {a b : Nat} (h : a ≤ b) :
    a + walletDelta ≤ b + walletDelta := by omega

/-- Closing-partition implication, conditional form: if bridge
witnesses exist at delta-shifted indices with total price within
budget, and the partition step (explicit hypothesis) applies, the
partition closes. -/
theorem partition_closes {Partition : Prop} {n budget : Nat}
    (hprice : n * 7811 ≤ budget * 10000000)
    (partition_step : totalPrice n ≤ budget → Partition) :
    Partition :=
  partition_step (total_price_le_budget hprice)

#print axioms total_price_le_budget
#print axioms partition_closes

end CertificatePriceAccounting
