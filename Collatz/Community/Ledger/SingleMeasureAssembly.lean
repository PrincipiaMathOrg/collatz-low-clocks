import Mathlib
import Collatz.Community.Ledger.FiniteNearestPowerGaps
import Collatz.Community.Ledger.SiblingExactRange

/-!
# Single-measure assembly for the sibling exact range

Adapter proving `(Hpos)` / `(Hneg)` from the single explicit measure
hypothesis

`(M) : ∀ a t, 119 ≤ a → (3 : ℤ)^a < 766102 * a^14 * |2^t - 3^a|`,

with the finite range `a < 119` discharged from the landed
`FiniteNearestPowerGaps.upper_gap` / `lower_gap`.  This replaces the
two `a ≥ 126` weak measure hypotheses plus the `LagariasJoin`
discharge of `LagariasWeakMeasureAssembly` by the one `a ≥ 119`
hypothesis `(M)`; neither `LagariasJoin` nor
`LagariasWeakMeasureAssembly` is imported.  `(M)` itself is an
explicit hypothesis here: it is not proved, and no logarithm or
Lagarias result is used in Lean.  Composing with
`SiblingExactRange.exact_range` gives the exact sibling range
conditional only on `(M)`.
-/

namespace SingleMeasureAssembly

/-- Polynomial step: `(a+1)^14 ≤ 2 * a^14` for `a ≥ 119`, via
`119 * (a+1)^2 ≤ 122 * a^2` raised to the seventh power and
`122^7 ≤ 2 * 119^7`. -/
theorem pow14_step {a : ℕ} (ha : 119 ≤ a) : (a + 1) ^ 14 ≤ 2 * a ^ 14 := by
  have hsq : 119 * (a + 1) ^ 2 ≤ 122 * a ^ 2 := by
    nlinarith [ha, Nat.mul_le_mul_right a ha]
  have h7 : (119 * (a + 1) ^ 2) ^ 7 ≤ (122 * a ^ 2) ^ 7 :=
    Nat.pow_le_pow_left hsq 7
  have hcoef : 122 ^ 7 ≤ 2 * 119 ^ 7 := by decide
  have hmain : 119 ^ 7 * (a + 1) ^ 14 ≤ 119 ^ 7 * (2 * a ^ 14) := by
    calc 119 ^ 7 * (a + 1) ^ 14 = (119 * (a + 1) ^ 2) ^ 7 := by ring
      _ ≤ (122 * a ^ 2) ^ 7 := h7
      _ = 122 ^ 7 * a ^ 14 := by ring
      _ ≤ (2 * 119 ^ 7) * a ^ 14 := Nat.mul_le_mul_right _ hcoef
      _ = 119 ^ 7 * (2 * a ^ 14) := by ring
  exact Nat.le_of_mul_le_mul_left hmain (by positivity)

/-- Exponential domination from a base case at `a = 119`:
`C * a^14 ≤ K * 2^a` for all `a ≥ 119`. -/
theorem grow {C K : ℕ} (hbase : C * 119 ^ 14 ≤ K * 2 ^ 119) :
    ∀ a : ℕ, 119 ≤ a → C * a ^ 14 ≤ K * 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => exact hbase
  | succ a ha ih =>
      calc C * (a + 1) ^ 14 ≤ C * (2 * a ^ 14) :=
            Nat.mul_le_mul_left C (pow14_step ha)
        _ = 2 * (C * a ^ 14) := by ring
        _ ≤ 2 * (K * 2 ^ a) := Nat.mul_le_mul_left 2 ih
        _ = K * 2 ^ (a + 1) := by ring

/-- Positive-side growth bound, base ratio `≈ 3.1227` at `a = 119`. -/
theorem grow_pos {a : ℕ} (ha : 119 ≤ a) :
    416 * 766102 * a ^ 14 ≤ 171 * 2 ^ a :=
  grow (C := 416 * 766102) (K := 171) (by decide) a ha

/-- Negative-side growth bound, base ratio `≈ 1.2568` at `a = 119`
(binding; it fails at `a = 118`). -/
theorem grow_neg {a : ℕ} (ha : 119 ≤ a) :
    272 * 766102 * a ^ 14 ≤ 45 * 2 ^ a :=
  grow (C := 272 * 766102) (K := 45) (by decide) a ha

/-- Combine `(M)` at `a ≥ 119` (natural-number form) with a growth
bound. -/
theorem combine {C K a D : ℕ} (hC : 0 < C)
    (hM : 3 ^ a < 766102 * a ^ 14 * D)
    (hg : C * 766102 * a ^ 14 ≤ K * 2 ^ a) :
    C * 3 ^ a < K * D * 2 ^ a := by
  calc C * 3 ^ a < C * (766102 * a ^ 14 * D) :=
        Nat.mul_lt_mul_of_pos_left hM hC
    _ = (C * 766102 * a ^ 14) * D := by ring
    _ ≤ (K * 2 ^ a) * D := Nat.mul_le_mul_right D hg
    _ = K * D * 2 ^ a := by ring

/-- `(Hpos)` for all `a ≥ 2`, `a ∉ {3, 5}`, conditional only on the
single measure hypothesis `(M)` for `a ≥ 119`. -/
theorem hpos_single
    (hM : ∀ a t : ℕ, 119 ≤ a →
      (3 : ℤ) ^ a < 766102 * (a : ℤ) ^ 14 * |(2 : ℤ) ^ t - 3 ^ a|)
    {a t : ℕ} (ha2 : 2 ≤ a) (h3 : a ≠ 3) (h5 : a ≠ 5)
    (h : 3 ^ a < 2 ^ t) :
    416 * 3 ^ a < 171 * (2 ^ t - 3 ^ a) * 2 ^ a := by
  by_cases h119 : a < 119
  · have hfin := FiniteNearestPowerGaps.upper_gap ha2 h119 h3 h5 h
    have hfin' : 5 * 3 ^ a < 2 * ((2 ^ t - 3 ^ a) * 2 ^ a) := by
      have heq : 2 * 2 ^ a * (2 ^ t - 3 ^ a) =
          2 * ((2 ^ t - 3 ^ a) * 2 ^ a) := by ring
      omega
    have heq2 : 171 * (2 ^ t - 3 ^ a) * 2 ^ a =
        171 * ((2 ^ t - 3 ^ a) * 2 ^ a) := by ring
    rw [heq2]
    omega
  · have hMnat : 3 ^ a < 766102 * a ^ 14 * (2 ^ t - 3 ^ a) := by
      have hint := hM a t (by omega)
      have hpos : (0 : ℤ) < (2 : ℤ) ^ t - 3 ^ a := by
        have hcast : ((3 ^ a : ℕ) : ℤ) < ((2 ^ t : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at hcast
        linarith
      rw [abs_of_pos hpos] at hint
      have hcast : ((3 ^ a : ℕ) : ℤ) <
          ((766102 * a ^ 14 * (2 ^ t - 3 ^ a) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (le_of_lt h)]
        push_cast
        exact hint
      exact_mod_cast hcast
    exact combine (by norm_num) hMnat (grow_pos (by omega))

/-- `(Hneg)` for all `a ≥ 2`, `a ∉ {2, 3, 4}`, conditional only on
the single measure hypothesis `(M)` for `a ≥ 119`. -/
theorem hneg_single
    (hM : ∀ a t : ℕ, 119 ≤ a →
      (3 : ℤ) ^ a < 766102 * (a : ℤ) ^ 14 * |(2 : ℤ) ^ t - 3 ^ a|)
    {a t : ℕ} (ha2 : 2 ≤ a) (h2 : a ≠ 2) (h3 : a ≠ 3) (h4 : a ≠ 4)
    (h : 2 ^ t < 3 ^ a) :
    272 * 3 ^ a < 45 * (3 ^ a - 2 ^ t) * 2 ^ a := by
  by_cases h119 : a < 119
  · have hfin := FiniteNearestPowerGaps.lower_gap ha2 h119 h2 h3 h4 h
    have hfin' : 13 * 3 ^ a < 2 * ((3 ^ a - 2 ^ t) * 2 ^ a) := by
      have heq : 2 * 2 ^ a * (3 ^ a - 2 ^ t) =
          2 * ((3 ^ a - 2 ^ t) * 2 ^ a) := by ring
      omega
    have heq2 : 45 * (3 ^ a - 2 ^ t) * 2 ^ a =
        45 * ((3 ^ a - 2 ^ t) * 2 ^ a) := by ring
    rw [heq2]
    omega
  · have hMnat : 3 ^ a < 766102 * a ^ 14 * (3 ^ a - 2 ^ t) := by
      have hint := hM a t (by omega)
      have hneg : (2 : ℤ) ^ t - 3 ^ a < 0 := by
        have hcast : ((2 ^ t : ℕ) : ℤ) < ((3 ^ a : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at hcast
        linarith
      rw [abs_of_neg hneg] at hint
      have hcast : ((3 ^ a : ℕ) : ℤ) <
          ((766102 * a ^ 14 * (3 ^ a - 2 ^ t) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (le_of_lt h)]
        push_cast
        linarith [hint]
      exact_mod_cast hcast
    exact combine (by norm_num) hMnat (grow_neg (by omega))

/-- Exact sibling range conditional only on the single measure
hypothesis `(M)`, by composition with
`SiblingExactRange.exact_range`. -/
theorem exact_range_single
    (hM : ∀ a t : ℕ, 119 ≤ a →
      (3 : ℤ) ^ a < 766102 * (a : ℤ) ^ 14 * |(2 : ℤ) ^ t - 3 ^ a|)
    (P h m d p q : ℕ) (B w : ℤ) (hP : 8 ≤ P)
    (htuple : SiblingClockParametric.SiblingClockTuple P h m d p q B w) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w ∧
      w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) :=
  SiblingExactRange.exact_range P h m d p q B w hP htuple
    (fun a t ha2 h3 h5 hlt => hpos_single hM ha2 h3 h5 hlt)
    (fun a t ha2 h2 h3 h4 hlt => hneg_single hM ha2 h2 h3 h4 hlt)

end SingleMeasureAssembly
