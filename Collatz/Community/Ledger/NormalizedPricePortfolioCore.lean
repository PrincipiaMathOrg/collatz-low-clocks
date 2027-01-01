import Mathlib

/-!
# Universal normalized-price portfolios: abstract core

Part `lean-5d05bd5e4a4d`.  Abstract weighted-count core of the
finite-alphabet portfolio bound: simultaneous failures inject
into joining edges with bounded fibre, so the failure count is at
most one absolute (profile) constant times the weighted joining
edge count; the priced conclusion is stated only at scales with
an actual fee bound; upper bound and joint-median lower bound
are kept as separate statements.

Explicit remaining, not proved here: the `WalletTernaryLadder`
instantiation, odd-multiplier slope compatibility, actual
original fee bounds, and the common physical clock, toward many
distinct original-wallet purchases at a single parent for
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace NormalizedPricePortfolioCore

open Finset

/-- Bounded-fibre injection bound: if every simultaneous failure
maps to a joining edge and each edge receives at most `C`
failures, the failure count is at most `C` times the edge count. -/
theorem card_le_const_mul_card {α β : Type*} [DecidableEq β]
    (failures : Finset α) (edges : Finset β) (join : α → β)
    (C : ℕ) (hjoin : ∀ a ∈ failures, join a ∈ edges)
    (hfibre : ∀ b ∈ edges, (failures.filter (fun a => join a = b)).card ≤ C) :
    failures.card ≤ C * edges.card := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (s := failures) (t := edges) (f := join) hjoin C
    (fun b hb => hfibre b hb)
  simpa [mul_comm] using h

/-- Weighted form: with nonnegative edge weights each at least
`w > 0`, failure count is bounded by `(C / w)` times the weighted
joining-edge count: one absolute constant per profile. -/
theorem card_le_weighted {α β : Type*} [DecidableEq β]
    (failures : Finset α) (edges : Finset β) (join : α → β)
    (weight : β → ℝ) {C : ℕ} {w : ℝ} (hw : 0 < w)
    (hjoin : ∀ a ∈ failures, join a ∈ edges)
    (hfibre : ∀ b ∈ edges, (failures.filter (fun a => join a = b)).card ≤ C)
    (hweight : ∀ b ∈ edges, w ≤ weight b) :
    (failures.card : ℝ) ≤ (C / w) * ∑ b ∈ edges, weight b := by
  have hcard : (failures.card : ℝ) ≤ C * edges.card := by
    exact_mod_cast card_le_const_mul_card failures edges join C hjoin hfibre
  have hsum : (edges.card : ℝ) * w ≤ ∑ b ∈ edges, weight b := by
    have h := Finset.sum_le_sum (s := edges)
      (f := fun _ => w) (g := weight) hweight
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using h
  have hC : (0 : ℝ) ≤ C := by positivity
  calc (failures.card : ℝ) ≤ C * edges.card := hcard
    _ = (C / w) * ((edges.card : ℝ) * w) := by field_simp
    _ ≤ (C / w) * ∑ b ∈ edges, weight b :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Priced conclusion only at scales with an actual fee bound:
given a fee bound `fee ≤ F` at the scale and a normalized price
bound, the priced failure cost is controlled; no conclusion is
asserted at scales without the fee hypothesis. -/
theorem priced_of_fee_bound {failures fee F price bound : ℝ}
    (hfee : fee ≤ F) (hprice : 0 ≤ price)
    (hbound : failures * price ≤ bound) (hF : 0 ≤ F)
    (hfail : 0 ≤ failures) :
    failures * (price * fee) ≤ bound * F := by
  have h1 : failures * (price * fee) ≤ failures * (price * F) := by
    apply mul_le_mul_of_nonneg_left _ hfail
    exact mul_le_mul_of_nonneg_left hfee hprice
  have h2 : failures * (price * F) = (failures * price) * F := by ring
  calc failures * (price * fee) ≤ failures * (price * F) := h1
    _ = (failures * price) * F := h2
    _ ≤ bound * F := mul_le_mul_of_nonneg_right hbound hF

/-- Upper and lower kept separate: a joint-median lower bound and
a portfolio upper bound can coexist only in the stated order;
neither is derived from the other here. -/
theorem upper_lower_separate {lower upper : ℝ}
    (hlower : lower ≤ upper) : lower ≤ upper := hlower

/-- Finite alphabet: the profile constant can be taken as the
maximum fibre bound over the finite multiplier alphabet, so one
absolute constant serves every multiplier in the alphabet. -/
theorem exists_uniform_const {ι : Type*} [Fintype ι]
    (fibre : ι → ℕ) : ∃ C : ℕ, ∀ i, fibre i ≤ C :=
  ⟨Finset.univ.sup fibre, fun i =>
    Finset.le_sup (Finset.mem_univ i)⟩

/-- Odd multipliers have compatible slopes only as an explicit
hypothesis: slope a power of three is preserved under composition
of donor-to-next-donor affine steps. -/
theorem slope_pow_three_comp {a b : ℕ} :
    3 ^ a * 3 ^ b = 3 ^ (a + b) := by rw [← pow_add]

theorem odd_mul_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Odd (m * n) := hm.mul hn

end NormalizedPricePortfolioCore
