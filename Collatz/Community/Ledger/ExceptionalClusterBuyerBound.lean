-- ExceptionalClusterBuyerBound.lean
-- Precise statement formalization for lean-66c755afea88, following
-- n-f3226c9ebd sec. 1 (definitions) and n-f6fed9c49d sec. "What is needed"
-- (the target bound). This file STATES the exceptional-cluster buyer bound
-- with every definition explicit; it does not prove the bound from density
-- alone, exactly as the part requests. The trajectory-level notions of
-- payment and least paid excess are taken as explicit data
-- (`leastExcess`, with `none` for "no payment", the infinity of the notes);
-- no trajectory definition is invented here.
import Mathlib

namespace CollatzConjecture.ExceptionalClusterBuyerBound

/-- Fixed height `H = 4M + 82` (n-f3226c9ebd: "Use the fixed height
`H = 4M + 82`"). -/
def height (M : ℕ) : ℕ := 4 * M + 82

/-- The payment constant `P = 5308443` of n-f3226c9ebd sec. 1: a payment is
a positive `y` with `P * y ≤ 4 * X - 2` and a shortcut trajectory of the
stated form; the excess is the number of odd departures minus the clock
index `q`. -/
def Pconst : ℕ := 5308443

/-- `X = m + 1 = 2^H * w` for a lift `w` (n-f3226c9ebd). -/
def liftX (M w : ℕ) : ℕ := 2 ^ (height M) * w

/-- `U = ⌊2^(0.0000005 M)⌋ = ⌊2^(M / 2000000)⌋` (n-f3226c9ebd Part I). -/
noncomputable def Ucap (M : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((M : ℝ) / 2000000)⌋₊

/-- Lifts: `0 < w < 3^M` (n-f3226c9ebd: "`X = m + 1 = 2^H w` with
`0 < w < 3^M`"). -/
def lifts (M : ℕ) : Finset ℕ := Finset.Ioo 0 (3 ^ M)

/-- Near-full depth: `ℓ ≥ 0.99999999999 * M` (n-f3226c9ebd Part I, Fits
paragraph: "`ℓ ≥ .99999999999 M`"). -/
def NearFull (M ℓ : ℕ) : Prop :=
  (99999999999 : ℝ) * (M : ℝ) ≤ (100000000000 : ℝ) * (ℓ : ℝ)

/-- The exceptional-set range condition of n-f3226c9ebd Part I: the
arithmetic exceptional set `E_M` lies in `(1.523M, U]`. -/
def IsExceptionalSet (M : ℕ) (exc : Finset ℕ) : Prop :=
  ∀ R ∈ exc, (1523 : ℝ) * (M : ℝ) / 1000 < (R : ℝ) ∧ R ≤ Ucap M

/-- Buyers at excess `R`: the number of lifts `w` at scale `M` and depth `ℓ`
whose least paid excess is `R`, i.e. `#{w < 3^M : least paid excess of
w = R}` in the notation of the part. `leastExcess M ℓ w` is the explicit
least-paid-excess data (`none` = no payment). -/
def buyersAt (M ℓ : ℕ) (leastExcess : ℕ → ℕ → ℕ → Option ℕ) (R : ℕ) : ℕ :=
  ((lifts M).filter fun w => leastExcess M ℓ w = some R).card

/-- Total buyers at exceptional excesses in `exc`:
`∑_{R ∈ exc} buyersAt M ℓ leastExcess R`. -/
def ClusterBuyerSum (M ℓ : ℕ) (leastExcess : ℕ → ℕ → ℕ → Option ℕ)
    (exc : Finset ℕ) : ℕ :=
  ∑ R ∈ exc, buyersAt M ℓ leastExcess R

/-- The needed input of n-f6fed9c49d, stated precisely: the
exceptional-cluster buyer count is `o(3^M)` as `M → ∞`, uniformly over
near-full depths `ℓ` (epsilon form of little-o). This is a statement to be
proved from arithmetic beyond density; it is NOT proved here. -/
def ExceptionalBuyerBound (leastExcess : ℕ → ℕ → ℕ → Option ℕ)
    (exc : ℕ → Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ ℓ : ℕ, NearFull M ℓ →
    (ClusterBuyerSum M ℓ leastExcess (exc M) : ℝ) ≤ ε * (3 : ℝ) ^ M

/-- A uniform per-excess buyer bound bounds the whole cluster sum by
`exc.card * b`. -/
theorem clusterBuyerSum_le_card_mul (M ℓ : ℕ)
    (leastExcess : ℕ → ℕ → ℕ → Option ℕ) (exc : Finset ℕ) (b : ℕ)
    (hb : ∀ R ∈ exc, buyersAt M ℓ leastExcess R ≤ b) :
    ClusterBuyerSum M ℓ leastExcess exc ≤ exc.card * b := by
  unfold ClusterBuyerSum
  have h := Finset.sum_le_card_nsmul exc (fun R => buyersAt M ℓ leastExcess R) b hb
  simpa using h

/-- Buyers at any single excess are at most all lifts, hence at most
`3^M`. -/
theorem buyersAt_le_pow_three (M ℓ : ℕ) (leastExcess : ℕ → ℕ → ℕ → Option ℕ)
    (R : ℕ) :
    buyersAt M ℓ leastExcess R ≤ 3 ^ M := by
  unfold buyersAt lifts
  calc ((Finset.Ioo 0 (3 ^ M)).filter fun w => leastExcess M ℓ w = some R).card
      ≤ (Finset.Ioo 0 (3 ^ M)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range (3 ^ M)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_Ioo, Finset.mem_range] at hx ⊢
        omega
    _ = 3 ^ M := Finset.card_range _

end CollatzConjecture.ExceptionalClusterBuyerBound
