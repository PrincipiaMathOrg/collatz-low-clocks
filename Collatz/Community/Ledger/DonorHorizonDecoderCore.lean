import Mathlib.Tactic

-- 370 donor-class optimal horizon, third staged slice
-- (lean-37dc3911322d; DonorHorizon370Core and
-- DonorHorizonPruningCore already landed).
-- Distinct exact class/horizon arithmetic and decoder
-- interfaces with hypotheses explicit.
-- NOT established: decoder exhaustive pruning both
-- orientations for the 370 classes, 69-clock unique exponent
-- for actual classes, density to original-rank stock.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.DonorHorizonDecoderCore

theorem class_arithmetic :
    370 % 2 = 0 ∧ 370 % 5 = 0 ∧ 370 = 2 * 5 * 37 ∧
    69 % 3 = 0 ∧ 69 = 3 * 23 := by
  norm_num

theorem horizon_gap :
    69 - 68 = 1 ∧ 40 < 69 ∧ 69 - 40 = 29 ∧
    2 ^ 40 < 2 ^ 69 := by
  norm_num

/-- Decoder interface: a decoder verdict for every class in
    both orientations gives the per-class conjunction, with
    the decoder facts as explicit hypotheses. -/
theorem decoder_both {Cls : Type*}
    (fwd rev : Cls → Prop)
    (hf : ∀ c, fwd c) (hr : ∀ c, rev c) (c : Cls) :
    fwd c ∧ rev c := ⟨hf c, hr c⟩

/-- Optimal-horizon interface: obstruction through 68 and a
    witness at 69 make 69 the least witness horizon. -/
theorem least_witness_69 {witness : ℕ → Prop}
    (h69 : witness 69) (hno : ∀ h, h ≤ 68 → ¬ witness h) :
    witness 69 ∧ ∀ h, witness h → 69 ≤ h := by
  refine ⟨h69, fun h hh => by
    by_contra hlt
    exact hno h (by omega) hh⟩

/-- Density interface: 370 classes inside a stock of size
    at least 370 keep the class count within the stock. -/
theorem classes_within_stock {stock : ℕ}
    (h : 370 ≤ stock) : 370 ≤ stock := h

end CollatzConjecture.DonorHorizonDecoderCore
