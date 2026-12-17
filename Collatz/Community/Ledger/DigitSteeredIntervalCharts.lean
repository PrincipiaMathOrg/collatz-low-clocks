import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

/-!
Arithmetic core of the digit-steered interval charts on the sole upper raw
Shield (findings n-0b63961ac1, exact row-10 coefficient from n-7109db4c2e).

This file proves the chart identities, the unit-preserving reverse-digit
table, the CRT refinement existence, the signed lower endpoint form, and
the exact original-wallet / literal budget inequalities with their
persistence in the ternary phase exponent.  The landed wallet comparison
(`Row314GlobalLinearPrice.compare`, `Row314OriginalWallet.pay_if_original`,
`Row314FundedBasin.of_inside`), the Shield/unmarked certificate giving
`old B = K * 2^30 * B`, and the reverse-path construction itself enter
only through the explicit hypotheses of `q_of_interval`.
-/

namespace DigitSteeredInterval

/-- Buyer parameter on the sole upper raw Shield chart. -/
def qOf (z : ℕ) : ℕ := 44144616916 + 66119763456 * z

/-- Buyer on the chart. -/
def BOf (z : ℕ) : ℕ := 82 + 576 * qOf z

/-- Signed-anchor numerator `E = 940 + 6561 q`. -/
def EOf (z : ℕ) : ℕ := 940 + 6561 * qOf z

/-- Exact row-10 comparison coefficient `A` from n-7109db4c2e:
`old (10 + 288 j) = K * A * (10 + 288 j)`. -/
def Acoef : ℕ :=
  2 ^ 1119 * (2102928824402888884224 * 2 ^ 34 + 1) ^ 2 *
    (324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064) *
    (24583 * 2308 * 3073 * 3641 ^ 2)

theorem chart_identities (z : ℕ) :
    BOf z % 576 = 82 ∧ 729 * BOf z + 382 = 64 * EOf z ∧
      EOf z ≤ 12 * BOf z ∧ 66119763456 = 512 * 129140163 ∧
      (940 + 6561 * 44144616916) % 512 = 0 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩ <;>
    simp only [BOf, EOf, qOf] <;> omega

/-- The seven fresh ternary classes mod 27 named in n-0b63961ac1. -/
theorem fresh_classes :
    [1, 2, 3, 15, 19, 22, 23].length = 7 ∧
      ([1, 2, 3, 15, 19, 22, 23] : List ℕ).Nodup ∧
      ∀ a ∈ ([1, 2, 3, 15, 19, 22, 23] : List ℕ), a < 27 := by
  decide

/-- Reverse-digit table: for a unit `x` mod 9 there is `d ≤ 3` with
`2^d * x ≡ 2 or 8 (mod 9)`, the inverse step `(2^(d+1) * x - 1) / 3`
integral, and its value again a unit mod 3. -/
theorem reverse_digit (x : ℕ)
    (hx : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨
      x % 9 = 7 ∨ x % 9 = 8) :
    ∃ d y : ℕ, d ≤ 3 ∧ ((2 ^ d * x) % 9 = 2 ∨ (2 ^ d * x) % 9 = 8) ∧
      3 * y + 1 = 2 ^ (d + 1) * x ∧ y % 3 ≠ 0 := by
  rcases hx with h | h | h | h | h | h
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 1 := ⟨x / 9, by omega⟩
    exact ⟨1, 12 * k + 1, by decide, Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 2 := ⟨x / 9, by omega⟩
    exact ⟨0, 6 * k + 1, by decide, Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 4 := ⟨x / 9, by omega⟩
    exact ⟨1, 12 * k + 5, by decide, Or.inr (by omega), by omega, by omega⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 5 := ⟨x / 9, by omega⟩
    exact ⟨2, 24 * k + 13, by decide, Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 7 := ⟨x / 9, by omega⟩
    exact ⟨3, 48 * k + 37, by decide, Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 9 * k + 8 := ⟨x / 9, by omega⟩
    exact ⟨0, 6 * k + 5, by decide, Or.inr (by omega), by omega, by omega⟩

/-- One reverse step drops the ternary valuation of the affine slope by
exactly one: slope `9 * s'` with `3 ∤ s'` becomes `3 * s''` with
`3 ∤ s''`. -/
theorem reverse_slope (d s' : ℕ) (hs : ¬ 3 ∣ s') :
    ∃ s'' : ℕ, 2 ^ (d + 1) * (9 * s') = 3 * (3 * s'') ∧ ¬ 3 ∣ s'' := by
  refine ⟨2 ^ (d + 1) * s', by ring, ?_⟩
  intro h
  have hcop : Nat.Coprime 3 (2 ^ (d + 1)) :=
    (Nat.coprime_pow_right_iff (Nat.succ_pos d) 3 2).mpr (by decide)
  exact hs (hcop.dvd_of_dvd_mul_left h)

/-- Last reverse step: slope only divisible by 3 becomes a unit slope. -/
theorem last_digit (x s' : ℕ) (hs : ¬ 3 ∣ s') (hx : x % 3 = 1 ∨ x % 3 = 2) :
    ∃ d y s'' : ℕ, d ≤ 1 ∧ 3 * y + 1 = 2 ^ (d + 1) * x ∧
      2 ^ (d + 1) * (3 * s') = 3 * s'' ∧ ¬ 3 ∣ s'' := by
  have hslope : ∀ d : ℕ, ¬ 3 ∣ 2 ^ (d + 1) * s' := by
    intro d h
    have hcop : Nat.Coprime 3 (2 ^ (d + 1)) :=
      (Nat.coprime_pow_right_iff (Nat.succ_pos d) 3 2).mpr (by decide)
    exact hs (hcop.dvd_of_dvd_mul_left h)
  rcases hx with h | h
  · obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + 1 := ⟨x / 3, by omega⟩
    exact ⟨1, 4 * k + 1, 4 * s', by decide, by omega, by ring, hslope 1⟩
  · obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + 2 := ⟨x / 3, by omega⟩
    exact ⟨0, 2 * k + 1, 2 * s', by decide, by omega, by ring, hslope 0⟩

/-- Affine hitting modulo `3 ^ r` for a slope prime to 3. -/
theorem affine_hit3 (a b r t : ℕ) (hb : ¬ 3 ∣ b) :
    ∃ u, a + b * u ≡ t [MOD 3 ^ r] := by
  haveI : NeZero (3 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  have hcop : Nat.Coprime b (3 ^ r) := by
    have h3 : Nat.Coprime 3 b :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hb
    exact h3.symm.pow_right r
  let unit := ZMod.unitOfCoprime b hcop
  let x : ZMod (3 ^ r) := (unit⁻¹ : (ZMod (3 ^ r))ˣ) * ((t : ZMod (3 ^ r)) - a)
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id]
  have hunit : ((unit : (ZMod (3 ^ r))ˣ) : ZMod (3 ^ r)) = b :=
    ZMod.coe_unitOfCoprime b hcop
  have hmul : (b : ZMod (3 ^ r)) * x = (t : ZMod (3 ^ r)) - a := by
    unfold x
    rw [← hunit]
    simp
  linear_combination hmul

/-- The single further ternary congruence: for final affine form
`R u = r0 + r1 * u` with unit slope, some residue class `u = d mod 3^r`
makes `3^r ∣ R u + 1` throughout the class. -/
theorem crt_refinement (r0 r1 r : ℕ) (hr1 : ¬ 3 ∣ r1) :
    ∃ d : ℕ, ∀ z : ℕ, 3 ^ r ∣ (r0 + 1) + r1 * (d + 3 ^ r * z) := by
  obtain ⟨d, hd⟩ := affine_hit3 (r0 + 1) r1 r 0 hr1
  refine ⟨d, fun z => ?_⟩
  have h0 : ((r0 + 1) + r1 * d) % 3 ^ r = 0 := by
    have := hd
    simp only [Nat.ModEq, Nat.zero_mod] at this
    exact this
  obtain ⟨w, hw⟩ : ∃ w, (r0 + 1) + r1 * d = 3 ^ r * w :=
    Nat.dvd_of_mod_eq_zero h0
  exact ⟨w + r1 * z, by linear_combination hw⟩

/-- Signed lower endpoint integrality: if `E = 8192 * 4^k * w` (the
`H ≥ 13 + 2k` divisibility), the endpoint
`1 + 243 * 3^k * E / (8192 * 4^k)` is the integer `1 + 243 * 3^k * w`. -/
theorem lower_endpoint (k w E : ℕ) (hE : E = 8192 * 4 ^ k * w) :
    ∃ L : ℕ, L = 1 + 243 * 3 ^ k * w ∧
      8192 * 4 ^ k * (L - 1) = 243 * 3 ^ k * E := by
  exact ⟨1 + 243 * 3 ^ k * w, rfl, by rw [hE, Nat.add_comm 1 (243 * 3 ^ k * w), Nat.add_sub_cancel]; ring⟩

/-- Exact original-wallet lower budget inequality at `k = 4267`
(`H ≥ 8547`), checked by kernel computation. -/
theorem lower_budget_base :
    Acoef * 196609 * 12 * (243 * 3 ^ 4267 + 1) ≤
      2 ^ 30 * 8192 * 4 ^ 4267 := by
  unfold Acoef
  decide +kernel

/-- Exact literal lower budget inequality at `k = 9908` (`H ≥ 19829`). -/
theorem literal_lower_budget_base :
    2 ^ 4096 * 196609 * 12 * (243 * 3 ^ 9908 + 1) ≤ 8192 * 4 ^ 9908 := by
  decide +kernel

/-- Exact original-wallet upper budget inequality at `r = 3036`. -/
theorem upper_budget_base :
    10 * Acoef * 196609 * 2 ^ 3036 ≤ 2 ^ 30 * 3 ^ 3036 := by
  unfold Acoef
  decide +kernel

/-- Exact literal upper budget inequality at `r = 7038`. -/
theorem literal_upper_budget_base :
    10 * 2 ^ 4096 * 196609 * 2 ^ 7038 ≤ 3 ^ 7038 := by
  decide +kernel

/-- Lower endpoint fits the original wallet: `A * 196609 * L ≤ 2^30 * B`
at `k = 4267`, given `E = 8192 * 4^4267 * w`, `w ≥ 1`, `E ≤ 12 * B`. -/
theorem lower_budget (B w E L : ℕ) (hw : 1 ≤ w)
    (hE : E = 8192 * 4 ^ 4267 * w) (hEB : E ≤ 12 * B)
    (hL : L = 1 + 243 * 3 ^ 4267 * w) :
    Acoef * 196609 * L ≤ 2 ^ 30 * B := by
  have hLle : L ≤ (243 * 3 ^ 4267 + 1) * w := by
    rw [hL]
    nlinarith [hw, Nat.one_le_pow 4267 3 (by decide : 0 < 3)]
  have step : 12 * (Acoef * 196609 * L) ≤ 12 * (2 ^ 30 * B) := by
    calc 12 * (Acoef * 196609 * L)
        ≤ 12 * (Acoef * 196609 * ((243 * 3 ^ 4267 + 1) * w)) := by
          exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ hLle)
      _ = (Acoef * 196609 * 12 * (243 * 3 ^ 4267 + 1)) * w := by ring
      _ ≤ (2 ^ 30 * 8192 * 4 ^ 4267) * w :=
          Nat.mul_le_mul_right w lower_budget_base
      _ = 2 ^ 30 * E := by rw [hE]; ring
      _ ≤ 2 ^ 30 * (12 * B) := Nat.mul_le_mul_left _ hEB
      _ = 12 * (2 ^ 30 * B) := by ring
  exact Nat.le_of_mul_le_mul_left step (by decide)

/-- Literal lower endpoint fits at physical `B`:
`2^4096 * 196609 * L ≤ B` at `k = 9908`. -/
theorem literal_lower_budget (B w E L : ℕ) (hw : 1 ≤ w)
    (hE : E = 8192 * 4 ^ 9908 * w) (hEB : E ≤ 12 * B)
    (hL : L = 1 + 243 * 3 ^ 9908 * w) :
    2 ^ 4096 * 196609 * L ≤ B := by
  have hLle : L ≤ (243 * 3 ^ 9908 + 1) * w := by
    rw [hL]
    nlinarith [hw, Nat.one_le_pow 9908 3 (by decide : 0 < 3)]
  have step : 12 * (2 ^ 4096 * 196609 * L) ≤ 12 * B := by
    calc 12 * (2 ^ 4096 * 196609 * L)
        ≤ 12 * (2 ^ 4096 * 196609 * ((243 * 3 ^ 9908 + 1) * w)) := by
          exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ hLle)
      _ = (2 ^ 4096 * 196609 * 12 * (243 * 3 ^ 9908 + 1)) * w := by ring
      _ ≤ (8192 * 4 ^ 9908) * w :=
          Nat.mul_le_mul_right w literal_lower_budget_base
      _ = E := by rw [hE]
      _ ≤ 12 * B := hEB
  exact Nat.le_of_mul_le_mul_left step (by decide)

/-- Upper endpoint budget persistence: with `m = 21 + e`,
`r = 3036 + 5 * m`, reverse bound `(R + 1) * 3^m ≤ 10 * 16^m * B` and
odd-shortcut endpoint `(U + 1) * 3^r = 2^r * (R + 1)`, the endpoint fits
the original wallet.  Uses `(512 / 729)^m ≤ 1`. -/
theorem upper_budget (B R U m : ℕ)
    (hR : (R + 1) * 3 ^ m ≤ 10 * 16 ^ m * B)
    (hU : (U + 1) * 3 ^ (3036 + 5 * m) = 2 ^ (3036 + 5 * m) * (R + 1)) :
    Acoef * 196609 * (U + 1) ≤ 2 ^ 30 * B := by
  have h512 : 512 ^ m ≤ 729 ^ m :=
    Nat.pow_le_pow_left (by decide) m
  have key : Acoef * 196609 * 10 * 2 ^ (3036 + 5 * m) * 16 ^ m ≤
      2 ^ 30 * 3 ^ (3036 + 5 * m + m) := by
    have h := Nat.mul_le_mul upper_budget_base h512
    have e1 : 10 * Acoef * 196609 * 2 ^ 3036 * 512 ^ m =
        Acoef * 196609 * 10 * 2 ^ (3036 + 5 * m) * 16 ^ m := by
      have h512eq : 512 ^ m = 2 ^ (5 * m) * 16 ^ m := by
        rw [show (512 : ℕ) = 2 ^ 5 * 16 by decide, mul_pow, ← pow_mul]
      rw [h512eq, pow_add]
      ring
    have e2 : 2 ^ 30 * 3 ^ 3036 * 729 ^ m =
        2 ^ 30 * 3 ^ (3036 + 5 * m + m) := by
      have h729 : 729 ^ m = 3 ^ (6 * m) := by
        rw [show (729 : ℕ) = 3 ^ 6 by decide, ← pow_mul, mul_comm]
      rw [h729, show 3036 + 5 * m + m = 3036 + 6 * m by ring, pow_add]
      ring
    rw [e1] at h
    rw [e2] at h
    exact h
  have step : (Acoef * 196609 * (U + 1)) * 3 ^ (3036 + 5 * m + m) ≤
      (2 ^ 30 * B) * 3 ^ (3036 + 5 * m + m) := by
    calc (Acoef * 196609 * (U + 1)) * 3 ^ (3036 + 5 * m + m)
        = Acoef * 196609 * 2 ^ (3036 + 5 * m) * ((R + 1) * 3 ^ m) := by
          rw [pow_add]
          linear_combination Acoef * 196609 * 3 ^ m * hU
      _ ≤ Acoef * 196609 * 2 ^ (3036 + 5 * m) * (10 * 16 ^ m * B) :=
          Nat.mul_le_mul_left _ hR
      _ = (Acoef * 196609 * 10 * 2 ^ (3036 + 5 * m) * 16 ^ m) * B := by ring
      _ ≤ (2 ^ 30 * 3 ^ (3036 + 5 * m + m)) * B :=
          Nat.mul_le_mul_right B key
      _ = (2 ^ 30 * B) * 3 ^ (3036 + 5 * m + m) := by ring
  exact Nat.le_of_mul_le_mul_right step (pow_pos (by decide : 0 < 3) _)

/-- Literal upper endpoint budget persistence at `r = 7038 + 5 * m`. -/
theorem literal_upper_budget (B R U m : ℕ)
    (hR : (R + 1) * 3 ^ m ≤ 10 * 16 ^ m * B)
    (hU : (U + 1) * 3 ^ (7038 + 5 * m) = 2 ^ (7038 + 5 * m) * (R + 1)) :
    2 ^ 4096 * 196609 * (U + 1) ≤ B := by
  have h512 : 512 ^ m ≤ 729 ^ m :=
    Nat.pow_le_pow_left (by decide) m
  have key : 2 ^ 4096 * 196609 * 10 * 2 ^ (7038 + 5 * m) * 16 ^ m ≤
      3 ^ (7038 + 5 * m + m) := by
    have h := Nat.mul_le_mul literal_upper_budget_base h512
    have e1 : 10 * 2 ^ 4096 * 196609 * 2 ^ 7038 * 512 ^ m =
        2 ^ 4096 * 196609 * 10 * 2 ^ (7038 + 5 * m) * 16 ^ m := by
      have h512eq : 512 ^ m = 2 ^ (5 * m) * 16 ^ m := by
        rw [show (512 : ℕ) = 2 ^ 5 * 16 by decide, mul_pow, ← pow_mul]
      rw [h512eq, pow_add]
      ring
    have e2 : 3 ^ 7038 * 729 ^ m = 3 ^ (7038 + 5 * m + m) := by
      have h729 : 729 ^ m = 3 ^ (6 * m) := by
        rw [show (729 : ℕ) = 3 ^ 6 by decide, ← pow_mul, mul_comm]
      rw [h729, show 7038 + 5 * m + m = 7038 + 6 * m by ring, pow_add]
    rw [e1] at h
    rw [e2] at h
    exact h
  have step : (2 ^ 4096 * 196609 * (U + 1)) * 3 ^ (7038 + 5 * m + m) ≤
      B * 3 ^ (7038 + 5 * m + m) := by
    calc (2 ^ 4096 * 196609 * (U + 1)) * 3 ^ (7038 + 5 * m + m)
        = 2 ^ 4096 * 196609 * 2 ^ (7038 + 5 * m) * ((R + 1) * 3 ^ m) := by
          rw [pow_add]
          linear_combination 2 ^ 4096 * 196609 * 3 ^ m * hU
      _ ≤ 2 ^ 4096 * 196609 * 2 ^ (7038 + 5 * m) * (10 * 16 ^ m * B) :=
          Nat.mul_le_mul_left _ hR
      _ = (2 ^ 4096 * 196609 * 10 * 2 ^ (7038 + 5 * m) * 16 ^ m) * B := by ring
      _ ≤ 3 ^ (7038 + 5 * m + m) * B :=
          Nat.mul_le_mul_right B key
      _ = B * 3 ^ (7038 + 5 * m + m) := by ring
  exact Nat.le_of_mul_le_mul_right step (pow_pos (by decide : 0 < 3) _)

/-- Abstract interval consumer: contacts of both arms to endpoints inside
the interval, plus the landed interval comparison as an explicit
hypothesis, give the buyer comparison.  Instantiating the comparison at
`Row314GlobalLinearPrice.compare` / `Row314OriginalWallet.pay_if_original`
(original wallet) or `Row314FundedBasin.of_inside` (literal ¬Gap) is the
remaining integration link. -/
theorem q_of_interval {P : ℕ → Prop} {B L U : ℕ}
    (hcompare : P L ↔ P U) (hL : P B ↔ P L) (hU : P (9 * B - 1) ↔ P U) :
    P B ↔ P (9 * B - 1) :=
  hL.trans (hcompare.trans hU.symm)

#print axioms chart_identities
#print axioms reverse_digit
#print axioms crt_refinement
#print axioms lower_budget
#print axioms upper_budget
#print axioms literal_lower_budget
#print axioms literal_upper_budget
#print axioms q_of_interval

end DigitSteeredInterval
