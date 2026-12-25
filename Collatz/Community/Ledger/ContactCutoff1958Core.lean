import Collatz.Community.Ledger.NativeGradeSpectrumCore

/- Finite contact cutoff with the 1958 full-grade screen
   (lean-9feadf76c517), staged core. Depth/exponent arithmetic
   in r, the [P, 2P) representative interface, and the count
   composition. NOT established here: WalletContactTail.slope/
   lift instantiation, the negative upper-ports spectrum
   (n-1a10a2278b), the cofactor-to-v construction, or the
   distinctness count. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.ContactCutoff1958Core

/-- With K = 3r + 172 the native depth is 371 + 4r and the
    original depth is 397 + 4r, exactly 26 deeper. -/
theorem depths (r : ℕ) :
    199 + (3 * r + 172) + r = 371 + 4 * r ∧
    225 + (3 * r + 172) + r = 397 + 4 * r ∧
    (397 + 4 * r) - (371 + 4 * r) = 26 := by
  refine ⟨by ring, by ring, by omega⟩

/-- At the threshold r = 23: K = 241, depths 463 and 489. -/
theorem threshold : 3 * 23 + 172 = 241 ∧ 371 + 4 * 23 = 463 ∧
    397 + 4 * 23 = 489 := by
  norm_num

/-- For r ≥ 23 the window parameter K = 3r + 172 is at least
    241 and both depths grow without bound in r. -/
theorem window_growth {r : ℕ} (hr : 23 ≤ r) :
    241 ≤ 3 * r + 172 ∧ 463 ≤ 371 + 4 * r ∧ 489 ≤ 397 + 4 * r := by
  constructor <;> omega

/-- The P exponent pair: 2-adic exponent 371 + 4r, 3-adic
    exponent 2K + 1000 = 6r + 1344. -/
theorem p_exponents (r : ℕ) :
    2 * (3 * r + 172) + 1000 = 6 * r + 1344 := by ring

/-- Representative interface: if every failing cofactor yields
    a representative in [P, 2P) failing at both depths, then
    every failing cofactor has such a representative. The
    construction is a caller hypothesis. -/
theorem representative_exists {Cofactor : Type} {P : ℕ}
    {failing : Cofactor → Prop} {rep : Cofactor → ℕ}
    {failsNative failsOriginal : ℕ → Prop}
    (hrep : ∀ c, failing c →
      P ≤ rep c ∧ rep c < 2 * P ∧
      failsNative (rep c) ∧ failsOriginal (rep c)) :
    ∀ c, failing c → ∃ v, P ≤ v ∧ v < 2 * P ∧
      failsNative v ∧ failsOriginal v := by
  intro c hc
  exact ⟨rep c, hrep c hc⟩

/-- Count composition: an injective family indexed by a type
    with at least 2 * choose (r-1) ((r-1)/2) elements gives that
    many distinct representatives. Injectivity and the index
    count are caller hypotheses. -/
theorem count_lower {ι α : Type} [Fintype ι] {r : ℕ}
    {rep : ι → α} (hinj : Function.Injective rep)
    (hcard : 2 * Nat.choose (r - 1) ((r - 1) / 2) ≤ Fintype.card ι) :
    2 * Nat.choose (r - 1) ((r - 1) / 2) ≤
      Nat.card (Set.range rep) := by
  rw [← Nat.card_congr (Equiv.ofInjective rep hinj), Nat.card_eq_fintype_card]
  exact hcard

end CollatzConjecture.ContactCutoff1958Core
