import Mathlib

namespace CollatzConjecture.ClosingPartitionBridges

/-- Closing partition: every candidate is in the wallet case or in
one of the two bridge cases (depth-119 partition), as an explicit
partition hypothesis. -/
theorem closing_partition_cases {Candidate : Type*}
    {Wallet Bridge1 Bridge2 : Candidate → Prop}
    (partition : ∀ b, Wallet b ∨ Bridge1 b ∨ Bridge2 b)
    (b : Candidate) : Wallet b ∨ Bridge1 b ∨ Bridge2 b :=
  partition b

/-- Bridges imply RemainingOffRay, conditional on ray40: if each
partition case (wallet, bridge 1, bridge 2) yields
RemainingOffRay under the ray40 side condition, and the partition
covers every candidate, then ray40 implies RemainingOffRay for
every candidate.  Each case implication is an explicit hypothesis;
no bridge is claimed proved. -/
theorem remainingOffRay_of_partition_bridges {Candidate : Type*}
    {Wallet Bridge1 Bridge2 Ray40 RemainingOffRay : Candidate → Prop}
    (partition : ∀ b, Wallet b ∨ Bridge1 b ∨ Bridge2 b)
    (wallet_case : ∀ b, Wallet b → Ray40 b → RemainingOffRay b)
    (bridge1_case : ∀ b, Bridge1 b → Ray40 b → RemainingOffRay b)
    (bridge2_case : ∀ b, Bridge2 b → Ray40 b → RemainingOffRay b)
    {b : Candidate} (h40 : Ray40 b) : RemainingOffRay b := by
  rcases partition b with h | h | h
  · exact wallet_case b h h40
  · exact bridge1_case b h h40
  · exact bridge2_case b h h40

/-- Witness/price accounting: total price is the sum of wallet and
bridge prices; if each part is within its budget, the total is
within the total budget. -/
theorem price_accounting_le {walletPrice bridge1Price bridge2Price
    walletBudget bridge1Budget bridge2Budget : ℚ}
    (hw : walletPrice ≤ walletBudget)
    (h1 : bridge1Price ≤ bridge1Budget)
    (h2 : bridge2Price ≤ bridge2Budget) :
    walletPrice + bridge1Price + bridge2Price ≤
      walletBudget + bridge1Budget + bridge2Budget := by
  linarith

/-- Depth accounting: a depth-119 partition witness at depth
`d ≤ 119` remains within depth 119 after any shallower truncation. -/
theorem depth119_truncate {d shallower : ℕ} (h : d ≤ 119)
    (hle : shallower ≤ d) : shallower ≤ 119 :=
  le_trans hle h

/-- Contrapositive: a candidate failing RemainingOffRay, under the
partition and case hypotheses, must fail the ray40 side condition. -/
theorem not_remainingOffRay_imp_not_ray40 {Candidate : Type*}
    {Wallet Bridge1 Bridge2 Ray40 RemainingOffRay : Candidate → Prop}
    (partition : ∀ b, Wallet b ∨ Bridge1 b ∨ Bridge2 b)
    (wallet_case : ∀ b, Wallet b → Ray40 b → RemainingOffRay b)
    (bridge1_case : ∀ b, Bridge1 b → Ray40 b → RemainingOffRay b)
    (bridge2_case : ∀ b, Bridge2 b → Ray40 b → RemainingOffRay b)
    {b : Candidate} (h : ¬ RemainingOffRay b) : ¬ Ray40 b :=
  fun h40 => h (remainingOffRay_of_partition_bridges partition
    wallet_case bridge1_case bridge2_case h40)

end CollatzConjecture.ClosingPartitionBridges
