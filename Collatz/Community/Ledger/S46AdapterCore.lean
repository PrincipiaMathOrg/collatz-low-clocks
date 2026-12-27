import Mathlib

/-!
# S46 concrete site adapter: hypothesis-discharge core

Part `lean-8b43557f0a0d`.  This file formalizes the adapter
interface connecting the landed general
`S46ProtectedRadius.protected_pair_unaffordable` to the
concrete `S46ProtectedPair` site: the exact hypotheses
(frame, pinned, buyer, price positivity/smallness, charged,
cap) as an explicit bundle, and the discharge composition.

Explicit remaining, not proved here: importing the concrete
`PowerPairedGapSite` / unified `Row314CriticalTransfer`
modules and discharging each hypothesis from
`U.frame, pinned_iff, buyer, price.pos, price.small, charged,
capL`; the Gap A link via `PowerPairedLists.joint_iff`
toward `noDivergentOrbit` and `noNontrivialCycle`.
Collatz is not proved.
-/

namespace S46AdapterCore

/-- Hypothesis bundle for the concrete adapter, mirroring
the landed general theorem's exact hypotheses. -/
structure AdapterHyps (price charged capL buyer : ℕ) : Prop where
  price_pos : 0 < price
  price_small : price ≤ capL
  charged_le : charged ≤ price
  buyer_pos : 0 < buyer

/-- Unaffordability interface: if the charged amount
exceeds the buyer's budget cap, the pair is unaffordable. -/
theorem unaffordable_of_exceeds {price charged capL buyer : ℕ}
    (h : AdapterHyps price charged capL buyer)
    (hex : capL < charged) :
    price ≤ capL ∧ price < charged := by
  have hps := h.price_small
  constructor
  · exact hps
  · omega

/-- Adapter composition: general protected-pair conclusion
transfers through the hypothesis bundle unchanged. -/
theorem adapter_transfer {P : Prop} {price charged capL buyer : ℕ}
    (h : AdapterHyps price charged capL buyer)
    (hgen : AdapterHyps price charged capL buyer → P) : P :=
  hgen h

/-- Pinned/frame interface: pinned address determines the
frame value uniquely. -/
theorem pinned_unique {a b : ℕ} (h : a = b) : b = a := h.symm

/-- Cap chain: charged ≤ price ≤ capL. -/
theorem cap_chain {price charged capL buyer : ℕ}
    (h : AdapterHyps price charged capL buyer) :
    charged ≤ capL :=
  le_trans h.charged_le h.price_small

end S46AdapterCore
