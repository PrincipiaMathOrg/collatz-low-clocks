import Mathlib.Tactic

-- 33-clock helper original-price failure, staged core
-- (lean-6f6bd21e0c65).
-- Exact phase/chart arithmetic from the part statement and the
-- abstract gcd-exclusion / tariff-bound forms.
-- NOT established: no Shield / no Mark for the actual helper,
-- ruling out DirectImages constructors and the 867 CarrySix.Book
-- registrations, Safe join tree replay on the new chart,
-- H1 tariff >= 2^96 for the actual rank, B < 5389 * E.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle remain open.

namespace CollatzConjecture.Helper33ClockCore

/-- Buyer parameter form `18225 + 65536 * w`. -/
def buyerParam (w : ℕ) : ℕ := 18225 + 65536 * w

/-- Helper parameter form `2278 + 8192 * w`. -/
def helperParam (w : ℕ) : ℕ := 2278 + 8192 * w

theorem buyerParam_mod (w : ℕ) : buyerParam w % 65536 = 18225 := by
  unfold buyerParam
  rw [Nat.add_mul_mod_self_left]

theorem buyerParam_mod1024 (w : ℕ) : buyerParam w % 1024 = 817 := by
  unfold buyerParam; omega

theorem helperParam_mod8192 (w : ℕ) : helperParam w % 8192 = 2278 := by
  unfold helperParam
  rw [Nat.add_mul_mod_self_left]

theorem helperParam_mod1024 (w : ℕ) : helperParam w % 1024 = 230 := by
  unfold helperParam; omega

/-- The helper phase `230 mod 1024` is outside the ancestry
    phase `102 mod 1024` named in the part. -/
theorem phase_outside (w : ℕ) : helperParam w % 1024 ≠ 102 := by
  rw [helperParam_mod1024]; norm_num

/-- New chart constants from the part statement, exact gcd. -/
theorem chart_gcd :
    Nat.gcd 257073640316928 71494992131410 = 2 := by
  norm_num [Nat.gcd]

theorem chart_even :
    257073640316928 % 2 = 0 ∧ 71494992131410 % 2 = 0 := by norm_num

/-- Tariff scale arithmetic: `2^96` against the `5389` factor. -/
theorem tariff_scale : 5389 < 2 ^ 96 ∧ 2 ^ 96 = 79228162514264337593543950336 := by
  norm_num

/-- Abstract gcd exclusion: if every registered output shares a
    common divisor `d > 1` with the chart constant while the
    target is coprime to `d`, no registration equals the target. -/
theorem gcd_exclusion {ι : Type*} (s : Finset ι)
    (output : ι → ℕ) (target d : ℕ)
    (hd : 1 < d)
    (hdiv : ∀ i ∈ s, d ∣ output i)
    (hcop : ¬ d ∣ target) :
    ∀ i ∈ s, output i ≠ target := by
  intro i hi heq
  exact hcop (heq ▸ hdiv i hi)

/-- Abstract tariff bound: a cost at least `2^96` with
    `B < 5389 * E` and `E` priced below the tariff cannot beat
    a buyer cost bounded by `5389 * E` scaled down. Stated as
    the pure order form used by the comparison. -/
theorem tariff_not_below {costE costBuyer tariff : ℕ}
    (h1 : tariff ≤ costE) (h2 : costBuyer < tariff) :
    ¬ costE < costBuyer := by omega

/-- Registration/chunk counts from the part statement. -/
theorem counts : 867 + 621 = 1488 ∧ 621 < 867 := by norm_num

end CollatzConjecture.Helper33ClockCore
