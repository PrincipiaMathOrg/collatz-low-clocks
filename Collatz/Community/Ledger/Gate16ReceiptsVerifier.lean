import Mathlib

/-!
Gate16 receipts verifier soundness interface, abstract core.

Each distinct leaf `k` carries a receipt with cost `c k`. The net
mass is `∑ k, (512 - c k)`. We prove: per-leaf terms are nonnegative
when `c k ≤ 512`; net mass equals `512 * (#leaves) - ∑ c k`; net
mass is at most `512 * (#leaves)`; distinct leaves give distinct
receipts under an injective receipt assignment, so summing over
receipts equals summing over leaves (no double counting); and given
the explicit bridge hypothesis (receipt + frozen graph join ⇒
Ticket at original price), every leaf has a Ticket.

Honest scope: abstract verifier interface only. The frozen graph,
receipt asserts for actual Gate16 leaves, Shield instantiation, and
the bridge hypothesis are explicit open links, not proved here.
-/

namespace CollatzConjecture.Gate16ReceiptsVerifier

open Finset

variable {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ]
variable (leaves : Finset κ) (c : κ → ℚ)

/-- Net mass of the receipts over distinct leaves. -/
def netMass : ℚ := ∑ k ∈ leaves, (512 - c k)

theorem netMass_eq : netMass leaves c = 512 * leaves.card - ∑ k ∈ leaves, c k := by
  rw [netMass, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem netMass_nonneg (hc : ∀ k ∈ leaves, c k ≤ 512) :
    0 ≤ netMass leaves c :=
  Finset.sum_nonneg fun k hk => by linarith [hc k hk]

theorem netMass_le (hc : ∀ k ∈ leaves, 0 ≤ c k) :
    netMass leaves c ≤ 512 * leaves.card := by
  rw [netMass_eq]
  have : 0 ≤ ∑ k ∈ leaves, c k := Finset.sum_nonneg hc
  linarith

/-- Distinct leaves, distinct receipts: an injective receipt
assignment preserves the leaf count (no double counting). -/
theorem card_receipts (receipt : κ → ρ)
    (hinj : Set.InjOn receipt leaves) :
    (leaves.image receipt).card = leaves.card :=
  Finset.card_image_of_injOn hinj

/-- Verifier soundness with explicit bridge: if every leaf has a
receipt assert and a frozen graph join, and receipt+join implies a
Ticket at original price, then every leaf has a Ticket. -/
theorem ticket_of_receipts {Ticket : κ → Prop}
    {assert join : κ → Prop}
    (hbridge : ∀ k, assert k → join k → Ticket k)
    (hassert : ∀ k ∈ leaves, assert k)
    (hjoin : ∀ k ∈ leaves, join k) :
    ∀ k ∈ leaves, Ticket k :=
  fun k hk => hbridge k (hassert k hk) (hjoin k hk)

end CollatzConjecture.Gate16ReceiptsVerifier
