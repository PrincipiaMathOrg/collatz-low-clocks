import Collatz.Community.Ledger.UniversalAffineMerger
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock
import Collatz.Community.Ledger.TriplingRankWall

/-! # Unconditional 2-Adic Nowhere-Density of Remaining Open Callbacks (`E3` & Row 314)

Proves two completely unconditional, zero-search 2-adic nowhere-density theorems built on
`UniversalAffineMerger`:

1. **`E3_nowhere_dense_2adic`**: `ForwardOddTwinDescent.E3` is **2-adically nowhere dense in `ℕ`**!
   For EVERY `u0, D : ℕ`, the 2-adic ball `u ≡ u0 (mod 2^D)` contains an explicit full sub-ball
   `u ≡ r (mod 2^(D + K))` and cutoff `U0` such that EVERY `u ≥ U0` in that sub-ball satisfies
   `OddTwinDescends u` (hence `¬ ForwardOddTwinDescent.E3 u`).

2. **`row314_unpaid_nowhere_dense_2adic`**: On **EVERY** positive `2^P`-periodic
   `ThreeRow314Price.weight L price mult` common rank attaining its minimum price at ANY live
   helper `f0` (`f0 % 8 = 7` or `f0 % 2 = 0`, e.g., any Floor cell with `price = 1` on
   `Row314TwoFamilyFootprints`, `Row314TwoFamilyIndependentFootprints`, or `Row314StratifiedPrice`),
   the set of unpaid companion-five (`h ≡ 7 mod 8`) and own-height-one (`h ≡ 0 mod 2`) indices is
   **2-adically nowhere dense**: EVERY 2-adic ball `h ≡ h0 (mod 2^D)` (`h0 % 8 = 7, D ≥ 3` or
   `h0 % 2 = 0, D ≥ 1`) contains an explicit full sub-ball `h ≡ r (mod 2^(D + K))` and cutoff `H0`
   on which `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h` holds **unconditionally**!
-/

namespace CollatzConjecture.TwoAdicNowhereDensity

open Function
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open ThreeRow224Price (Live)
open TriplingRankWall (Uniform uniform_of_meets)
open Row314CompFiveTwinAutomaton (comp5_live)
open Row314OwnOneTwinVariableClock (own1_live)
open ForwardOddTwinDescent (OddTwinDescends E3)
open UniversalAffineMerger
  (exists_mul_add_mod_pow2 strip_pow2_slope pow3_merges_mod_pow2 universal_dyadic_triadic_merges)

/-! ## Section 1: Elementary arithmetic helpers -/

private theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  simp [shortcutStep]

private theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  simp [shortcutStep]; omega

private theorem shortcutStep_pow2_mul : ∀ (v n : ℕ), shortcutStep^[v] (2 ^ v * n) = n
  | 0, n => by simp
  | v + 1, n => by
    rw [Function.iterate_succ_apply, show 2 ^ (v + 1) * n = 2 * (2 ^ v * n) by ring,
      shortcutStep_two_mul]
    exact shortcutStep_pow2_mul v n

private theorem pow3_odd (m : ℕ) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem three_pow_le_two_pow_double (n : ℕ) : 3 ^ n ≤ 2 ^ (2 * n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_succ, pow_add]
    have h22 : 2 ^ 2 = 4 := by decide
    rw [h22]; omega

private theorem pow2_six_mul_mod9 (m : ℕ) : 2 ^ (6 * m) % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 * m + 6 by omega, pow_add, Nat.mul_mod, ih]
    decide

private theorem exists_pow2_mod9 (B minM : ℕ) (hB : B % 3 = 2) :
    ∃ M, minM ≤ M ∧ 2 ^ M % 9 = B % 9 := by
  set m := minM / 6 + 1
  have hm : minM ≤ 6 * m := by omega
  have h6 := pow2_six_mul_mod9 m
  have hcases : B % 9 = 2 ∨ B % 9 = 5 ∨ B % 9 = 8 := by omega
  rcases hcases with h2 | h5 | h8
  · refine ⟨6 * m + 1, by omega, ?_⟩
    rw [pow_add, Nat.mul_mod, h6, h2]; decide
  · refine ⟨6 * m + 5, by omega, ?_⟩
    rw [pow_add, Nat.mul_mod, h6, h5]; decide
  · refine ⟨6 * m + 3, by omega, ?_⟩
    rw [pow_add, Nat.mul_mod, h6, h8]; decide

/-! ## Section 2: Unconditional 2-Adic Nowhere-Density of `ForwardOddTwinDescent.E3` -/

/-- **Unconditional 2-Adic Nowhere-Density of `E3`**: EVERY 2-adic ball `u ≡ u0 (mod 2^D)`
contains an explicit full sub-ball `u ≡ r (mod 2^(D + K))` and cutoff `U0` such that EVERY
`u ≥ U0` with `u % 2^(D + K) = r` satisfies `OddTwinDescends u` (and hence `¬ E3 u`). -/
theorem E3_nowhere_dense_2adic (u0 D : ℕ) :
    ∃ K r U0 : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = u0 % 2 ^ D ∧
      ∀ u, U0 ≤ u → u % 2 ^ (D + K) = r →
        OddTwinDescends u ∧ ¬ E3 u := by
  set r0 := u0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  set uBase := r0 + 2 ^ D
  have huBase_pos : 1 ≤ uBase := by
    have : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by decide)
    omega
  obtain ⟨A, o, hstrip⟩ := strip_pow2_slope (4 * uBase - 1) (D + 2) 1
  set M := 2 * o + 1
  have h3_lt_2M : 3 ^ o < 2 ^ M := by
    have h1 := three_pow_le_two_pow_double o
    have h2 : 2 ^ M = 2 * 2 ^ (2 * o) := by dsimp only [M]; rw [pow_succ]; ring
    have h3 : 1 ≤ 2 ^ (2 * o) := Nat.one_le_pow _ 2 (by decide)
    omega
  obtain ⟨r1, hr1_lt, hr1_mod⟩ :=
    exists_mul_add_mod_pow2 (3 ^ o) A (2 ^ M * 3) (M + 2) (pow3_odd o)
  set r1' := r1 + 2 ^ (M + 2)
  have hmod_r1' : (A + 3 ^ o * r1') % 2 ^ (M + 2) = 2 ^ M * 3 := by
    have hpow : 2 ^ (M + 2) = 2 ^ M * 4 := by rw [pow_add]; ring
    have hlt3 : 2 ^ M * 3 < 2 ^ (M + 2) := by
      rw [hpow]; have : 1 ≤ 2 ^ M := Nat.one_le_pow _ 2 (by decide); omega
    have h1 : A + 3 ^ o * r1' = (3 ^ o * r1 + A) + 2 ^ (M + 2) * 3 ^ o := by
      dsimp only [r1']; ring
    rw [h1, Nat.add_mul_mod_self_left, hr1_mod, Nat.mod_eq_of_lt hlt3]
  have hge_val : 2 ^ M * 3 ≤ A + 3 ^ o * r1' := by
    have h1 : 1 ≤ 3 ^ o := Nat.one_le_pow _ 3 (by decide)
    have h2 : 2 ^ (M + 2) = 2 ^ M * 4 := by rw [pow_add]; ring
    have h3 : 2 ^ (M + 2) ≤ r1' := by dsimp only [r1']; omega
    have h4 : 1 * (2 ^ M * 4) ≤ 3 ^ o * r1' := Nat.mul_le_mul h1 (by rw [← h2]; exact h3)
    omega
  set Q := (A + 3 ^ o * r1') / 2 ^ M
  have hpowM2 : 2 ^ (M + 2) = 2 ^ M * 4 := by rw [pow_add]; ring
  have hQ_eq : A + 3 ^ o * r1' = 2 ^ M * Q := by
    have hdvd : 2 ^ M ∣ A + 3 ^ o * r1' := by
      have hdiv := (Nat.div_add_mod (A + 3 ^ o * r1') (2 ^ (M + 2))).symm
      rw [hmod_r1', hpowM2] at hdiv
      refine ⟨4 * ((A + 3 ^ o * r1') / (2 ^ M * 4)) + 3, ?_⟩
      calc A + 3 ^ o * r1' = 2 ^ M * 4 * ((A + 3 ^ o * r1') / (2 ^ M * 4)) + 2 ^ M * 3 := hdiv
        _ = 2 ^ M * (4 * ((A + 3 ^ o * r1') / (2 ^ M * 4)) + 3) := by ring
    exact (Nat.mul_div_cancel' hdvd).symm
  have hQ_mod4 : Q % 4 = 3 := by
    have hdiv := (Nat.div_add_mod (A + 3 ^ o * r1') (2 ^ (M + 2))).symm
    rw [hmod_r1', hpowM2] at hdiv
    have hQ_rw : 2 ^ M * Q = 2 ^ M * (4 * ((A + 3 ^ o * r1') / (2 ^ M * 4)) + 3) := by
      rw [← hQ_eq]; linarith
    have hQ_val : Q = 4 * ((A + 3 ^ o * r1') / (2 ^ M * 4)) + 3 :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ M) hQ_rw
    omega
  have hQ_ge3 : 3 ≤ Q := by
    have h1 : 2 ^ M * 3 ≤ 2 ^ M * Q := by rw [← hQ_eq]; exact hge_val
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  set v0 := (Q + 1) / 4
  have hv0_pos : 1 ≤ v0 := by omega
  have hQ_v0 : Q = 4 * v0 - 1 := by omega
  set u1 := uBase + 2 ^ D * r1'
  have hu1_pos : 1 ≤ u1 := by omega
  obtain ⟨K1, rw1, W0, k1, k2, hrw1_lt, hup_all⟩ :=
    universal_dyadic_triadic_merges
      (64 * u1 - 1) (64 * v0 - 1) 1 (D + M + 8) 6 0 o (by decide)
  set K := M + 2 + K1
  set baseU := u1 + 2 ^ (D + M + 2) * rw1
  set r := baseU % 2 ^ (D + K)
  set W1 := max W0 (v0 + 1)
  set U0 := u1 + 2 ^ (D + M + 2) * (rw1 + 2 ^ K1 * W1)
  have hr_lt : r < 2 ^ (D + K) := Nat.mod_lt _ (by positivity)
  have hr_modD : r % 2 ^ D = u0 % 2 ^ D := by
    have hdvd : 2 ^ D ∣ 2 ^ (D + K) := by rw [pow_add]; exact dvd_mul_right _ _
    have h1 : r % 2 ^ D = baseU % 2 ^ D := Nat.mod_mod_of_dvd baseU hdvd
    rw [h1]
    have h2 : baseU = r0 + 2 ^ D * (1 + r1' + 2 ^ (M + 2) * rw1) := by
      dsimp only [baseU, u1, uBase]; rw [pow_add]; ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, U0, hr_lt, hr_modD, fun u huU0 huMod => ?_⟩
  have hpowDK : 2 ^ (D + K) = 2 ^ (D + M + 2) * 2 ^ K1 := by
    rw [show D + K = (D + M + 2) + K1 by omega, pow_add]
  have hu_ge_base : baseU ≤ u := by
    have hle1 : baseU ≤ U0 := by
      dsimp only [baseU, U0]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
    omega
  have hdvd_diff : 2 ^ (D + K) ∣ (u - baseU) := by
    have hmod_eq : u % 2 ^ (D + K) = baseU % 2 ^ (D + K) := huMod
    have h1 := (Nat.div_add_mod u (2 ^ (D + K))).symm
    have h2 := (Nat.div_add_mod baseU (2 ^ (D + K))).symm
    have hq_le : baseU / 2 ^ (D + K) ≤ u / 2 ^ (D + K) := Nat.div_le_div_right hu_ge_base
    refine ⟨u / 2 ^ (D + K) - baseU / 2 ^ (D + K), ?_⟩
    have hsub : 2 ^ (D + K) * (u / 2 ^ (D + K) - baseU / 2 ^ (D + K)) =
        2 ^ (D + K) * (u / 2 ^ (D + K)) - 2 ^ (D + K) * (baseU / 2 ^ (D + K)) :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  obtain ⟨qW, hqW⟩ := hdvd_diff
  set w := rw1 + 2 ^ K1 * qW
  have hu_eq : u = u1 + 2 ^ (D + M + 2) * w := by
    have h1 : u = baseU + 2 ^ (D + K) * qW := by omega
    calc u = (u1 + 2 ^ (D + M + 2) * rw1) + (2 ^ (D + M + 2) * 2 ^ K1) * qW := by
            rw [h1, hpowDK]
      _ = u1 + 2 ^ (D + M + 2) * (rw1 + 2 ^ K1 * qW) := by ring
  have hw_ge_W1 : W1 ≤ w := by
    have hle : u1 + 2 ^ (D + M + 2) * (rw1 + 2 ^ K1 * W1) ≤ u1 + 2 ^ (D + M + 2) * w := by
      rw [← hu_eq]; exact huU0
    have hle2 := Nat.le_of_mul_le_mul_left (by omega : 2 ^ (D + M + 2) * (rw1 + 2 ^ K1 * W1) ≤ 2 ^ (D + M + 2) * w)
      (by positivity : 0 < 2 ^ (D + M + 2))
    have h1 : 1 ≤ 2 ^ K1 := Nat.one_le_pow _ 2 (by decide)
    have h2 : 1 * W1 ≤ 2 ^ K1 * W1 := Nat.mul_le_mul_right W1 h1
    omega
  have hw_mod : w % 2 ^ K1 = rw1 := by
    dsimp only [w]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrw1_lt]
  have hw_W0 : W0 ≤ w := le_trans (le_max_left _ _) hw_ge_W1
  have hw_v0 : v0 + 1 ≤ w := le_trans (le_max_right _ _) hw_ge_W1
  set v := v0 + 3 ^ o * w
  have hv_lt_u : v < u := by
    have hpow_le : 2 ^ M ≤ 2 ^ (D + M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hslope_lt : 3 ^ o + 1 ≤ 2 ^ (D + M + 2) := by omega
    have hmul : (3 ^ o + 1) * w ≤ 2 ^ (D + M + 2) * w := Nat.mul_le_mul_right w hslope_lt
    have hdist : (3 ^ o + 1) * w = 3 ^ o * w + w := by ring
    dsimp only [v]
    rw [hu_eq]
    omega
  have hlo : Meets (4 * u - 1) (4 * v - 1) := by
    refine ⟨M + (D + 2), 0, ?_⟩
    rw [Function.iterate_add_apply shortcutStep M (D + 2), Function.iterate_zero_apply]
    have harg : 4 * u - 1 = (4 * uBase - 1) + 2 ^ (D + 2) * 1 * (r1' + 2 ^ (M + 2) * w) := by
      have hmul : 4 * u = 4 * uBase + 2 ^ (D + 2) * (r1' + 2 ^ (M + 2) * w) := by
        rw [hu_eq]; dsimp only [u1]; rw [pow_add, pow_add, pow_add]; ring
      rw [mul_one]; omega
    rw [harg, hstrip]
    have hfac : A + 3 ^ o * 1 * (r1' + 2 ^ (M + 2) * w) = 2 ^ M * (4 * v - 1) := by
      have h1 : A + 3 ^ o * 1 * (r1' + 2 ^ (M + 2) * w) =
          (A + 3 ^ o * r1') + 2 ^ M * (4 * (3 ^ o * w)) := by
        rw [pow_add]; ring
      rw [h1, hQ_eq, hQ_v0, ← Nat.mul_add]
      congr 1
      dsimp only [v]; omega
    rw [hfac, shortcutStep_pow2_mul]
  have hup : Meets (64 * u - 1) (64 * v - 1) := by
    refine ⟨k1, k2, ?_⟩
    have hstep := hup_all w hw_W0 hw_mod
    have hL : 64 * u1 - 1 + 2 ^ (D + M + 8) * 3 ^ 0 * 1 * w = 64 * u - 1 := by
      have : 2 ^ (D + M + 8) * 3 ^ 0 * 1 * w = 64 * (2 ^ (D + M + 2) * w) := by
        rw [show D + M + 8 = (D + M + 2) + 6 by omega, pow_add]; ring
      rw [this, hu_eq]; omega
    have hR : 64 * v0 - 1 + 2 ^ 6 * 3 ^ o * 1 * w = 64 * v - 1 := by
      have : 2 ^ 6 * 3 ^ o * 1 * w = 64 * (3 ^ o * w) := by ring
      rw [this]; dsimp only [v]; omega
    rw [← hL, ← hR]
    exact hstep
  have hdesc : OddTwinDescends u := ⟨v, by dsimp only [v]; omega, hv_lt_u, hlo, hup⟩
  exact ⟨hdesc, fun hE3 => hE3.2 hdesc⟩

/-! ## Section 3: Unconditional 2-Adic Nowhere-Density of Unpaid Row 314 Indices -/

private theorem live_of_mod8_or_even {h : ℕ} (hh : h % 8 = 7 ∨ h % 2 = 0) : Live (parent h) := by
  rcases hh with h7 | h2
  · exact comp5_live h7
  · exact own1_live h2

/-- **Unconditional 2-Adic Nowhere-Density on Row 314 (General Floor-Cylinder Form)**:
For **ANY** positive price function `price : ℕ → ℕ` (not even required to be periodic!) that has
at least one live Floor 2-adic cylinder `(f0, P)` (`f0 % 8 = 7` or `f0 % 2 = 0`, such that
`price (parent hC) ≤ price (parent hB)` whenever `hC % 2^P = f0 % 2^P`), EVERY companion-five
2-adic ball (`h0 % 8 = 7, D ≥ 3`) and EVERY own-height-one 2-adic ball (`h0 % 2 = 0, D ≥ 1`)
contains an explicit full sub-ball `h ≡ r (mod 2^(D + K))` and cutoff `H0` on which
`Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) h` holds **unconditionally**! -/
theorem row314_unpaid_nowhere_dense_of_floor_cylinder {L mult P : ℕ} {price : ℕ → ℕ}
    (hpos : ∀ n, 0 < price n)
    (f0 : ℕ) (hf0_live : f0 % 8 = 7 ∨ f0 % 2 = 0)
    (hfloor : ∀ hC hB, hC % 2 ^ P = f0 % 2 ^ P → price (parent hC) ≤ price (parent hB))
    (h0 D : ℕ) (hB_live : (h0 % 8 = 7 ∧ 3 ≤ D) ∨ (h0 % 2 = 0 ∧ 1 ≤ D)) :
    ∃ K r H0 : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = h0 % 2 ^ D ∧
      ∀ h, H0 ≤ h → h % 2 ^ (D + K) = r →
        Paid (ThreeRow314Price.weight L price mult) h := by
  set r0 := h0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  -- Strip D + 5 powers of 2 from parent(r0 + 2^D * s) = (82 + 288 * r0) + 2^(D+5) * 9 * s
  obtain ⟨A, o, hstrip⟩ := strip_pow2_slope (82 + 288 * r0) (D + 5) 9
  -- Pick b0 ∈ {0, 1} so A + 3^(o+2) * b0 is odd, then take 1 odd step so B % 3 = 2
  set b0 := if A % 2 = 0 then 1 else 0
  have hA1_odd : (A + 3 ^ (o + 2) * b0) % 2 = 1 := by
    have hp3 := pow3_odd (o + 2)
    by_cases hA : A % 2 = 0
    · dsimp only [b0]; simp only [hA, ↓reduceIte]; omega
    · dsimp only [b0]; simp only [hA, ↓reduceIte]; omega
  set A1 := A + 3 ^ (o + 2) * b0
  set B := 3 * (A1 / 2) + 2
  have hB_mod3 : B % 3 = 2 := by dsimp only [B]; omega
  -- Pick M ≥ 2*(o+1) + 4 so 2^M % 9 = B % 9 AND 2^(P+3) * 3^(o+1) < 2^(D + M + P + 9)
  obtain ⟨M, hM_ge, hM_mod9⟩ := exists_pow2_mod9 B (2 * (o + 1) + 4) hB_mod3
  have h3_lt_2M : 3 ^ (o + 1) < 2 ^ M := by
    have h1 := three_pow_le_two_pow_double (o + 1)
    have h2 : 2 ^ (2 * (o + 1)) < 2 ^ M := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  -- Solve 3^(o+3) * r1 + B ≡ 2^M * parent(f0) (mod 2^(M + P + 8))
  obtain ⟨r1, hr1_lt, hr1_mod⟩ :=
    exists_mul_add_mod_pow2 (3 ^ (o + 3)) B (2 ^ M * parent f0) (M + P + 8) (pow3_odd (o + 3))
  set r1' := r1 + 2 ^ (M + P + 8)
  have hpowMP8 : 2 ^ (M + P + 8) = 2 ^ M * 2 ^ (P + 8) := by
    rw [show M + P + 8 = M + (P + 8) by omega, pow_add]
  have hmod_r1' : (B + 3 ^ (o + 3) * r1') % 2 ^ (M + P + 8) = (2 ^ M * parent f0) % 2 ^ (M + P + 8) := by
    have h1 : B + 3 ^ (o + 3) * r1' = (3 ^ (o + 3) * r1 + B) + 2 ^ (M + P + 8) * 3 ^ (o + 3) := by
      dsimp only [r1']; ring
    rw [h1, Nat.add_mul_mod_self_left, hr1_mod]
  set Q := (B + 3 ^ (o + 3) * r1') / 2 ^ M
  have hQ_eq : B + 3 ^ (o + 3) * r1' = 2 ^ M * Q := by
    have hdvd : 2 ^ M ∣ B + 3 ^ (o + 3) * r1' := by
      have hdiv1 := (Nat.div_add_mod (B + 3 ^ (o + 3) * r1') (2 ^ (M + P + 8))).symm
      rw [hmod_r1'] at hdiv1
      have hdvd1 : 2 ^ M ∣ 2 ^ (M + P + 8) := by rw [hpowMP8]; exact dvd_mul_right _ _
      have hdvd2 : 2 ^ M ∣ (2 ^ M * parent f0) % 2 ^ (M + P + 8) := by
        have hdiv2 := (Nat.div_add_mod (2 ^ M * parent f0) (2 ^ (M + P + 8))).symm
        have hA : 2 ^ M ∣ 2 ^ M * parent f0 := dvd_mul_right _ _
        have hB' : 2 ^ M ∣ 2 ^ (M + P + 8) * ((2 ^ M * parent f0) / 2 ^ (M + P + 8)) :=
          dvd_mul_of_dvd_left hdvd1 _
        have hsub : (2 ^ M * parent f0) % 2 ^ (M + P + 8) =
            2 ^ M * parent f0 - 2 ^ (M + P + 8) * ((2 ^ M * parent f0) / 2 ^ (M + P + 8)) := by omega
        rw [hsub]
        exact Nat.dvd_sub hA hB'
      rw [hdiv1]
      exact dvd_add (dvd_mul_of_dvd_left hdvd1 _) hdvd2
    exact (Nat.mul_div_cancel' hdvd).symm
  have hQ_ge82 : 82 ≤ Q := by
    have h1 : 2 ^ M * 82 ≤ B + 3 ^ (o + 3) * r1' := by
      have hp1 : 27 ≤ 3 ^ (o + 3) := by
        have h3o : 1 ≤ 3 ^ o := Nat.one_le_pow _ 3 (by decide)
        have h33 : 3 ^ 3 = 27 := by decide
        rw [pow_add, h33]; omega
      have hp2 : 256 ≤ 2 ^ (P + 8) := by
        have h2p : 1 ≤ 2 ^ P := Nat.one_le_pow _ 2 (by decide)
        have h28 : 2 ^ 8 = 256 := by decide
        rw [pow_add, h28]; omega
      have hp3 : 2 ^ M * 256 ≤ 2 ^ (M + P + 8) := by
        rw [hpowMP8]; exact Nat.mul_le_mul_left _ hp2
      have hp4 : 1 * (2 ^ M * 256) ≤ 3 ^ (o + 3) * r1' :=
        Nat.mul_le_mul (by omega) (by dsimp only [r1']; omega)
      omega
    have h2 : 2 ^ M * 82 ≤ 2 ^ M * Q := by rw [← hQ_eq]; exact h1
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hQ_mod_pow2 : Q % 2 ^ (P + 8) = parent f0 % 2 ^ (P + 8) := by
    have h1 : (2 ^ M * Q) % (2 ^ M * 2 ^ (P + 8)) = (2 ^ M * parent f0) % (2 ^ M * 2 ^ (P + 8)) := by
      rw [← hQ_eq, ← hpowMP8]; exact hmod_r1'
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ M) h1
  have hQ_mod9 : Q % 9 = 1 := by
    have h9dvd : 9 ∣ 3 ^ (o + 3) := by
      rw [show o + 3 = 2 + (o + 1) by omega, pow_add]; exact dvd_mul_right 9 _
    obtain ⟨c9, hc9⟩ := h9dvd
    have h1 : (2 ^ M * Q) % 9 = B % 9 := by
      rw [← hQ_eq, hc9, show 9 * c9 * r1' = 9 * (c9 * r1') by ring, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, hM_mod9] at h1
    have hcases : B % 9 = 2 ∨ B % 9 = 5 ∨ B % 9 = 8 := by omega
    rcases hcases with h2 | h5 | h8
    · rw [h2] at h1; omega
    · rw [h5] at h1; omega
    · rw [h8] at h1; omega
  have h288_dvd : 288 ∣ (Q - 82) := by
    have h9 : 9 ∣ (Q - 82) := by omega
    have h32 : 32 ∣ (Q - 82) := by
      have hdvd32 : 32 ∣ 2 ^ (P + 8) := by
        rw [show P + 8 = 5 + (P + 3) by omega, pow_add]; exact dvd_mul_right 32 _
      have hmod32 : Q % 32 = parent f0 % 32 := by
        have h1 := Nat.mod_mod_of_dvd Q hdvd32
        have h2 := Nat.mod_mod_of_dvd (parent f0) hdvd32
        rw [← h1, ← h2, hQ_mod_pow2]
      have hf32 : parent f0 % 32 = 18 := by unfold parent; omega
      omega
    omega
  set hC0 := (Q - 82) / 288
  have hQ_parent : parent hC0 = Q := by
    dsimp only [parent, hC0]
    have := Nat.mul_div_cancel' h288_dvd
    omega
  -- Prove hC0 ≡ f0 (mod 2^(P+3)) from parent hC0 ≡ parent f0 (mod 2^(P+8))
  have hhC0_mod : hC0 % 2 ^ (P + 3) = f0 % 2 ^ (P + 3) := by
    have h1 : (82 + 288 * hC0) % 2 ^ (P + 8) = (82 + 288 * f0) % 2 ^ (P + 8) := by
      change parent hC0 % 2 ^ (P + 8) = parent f0 % 2 ^ (P + 8)
      rw [hQ_parent]; exact hQ_mod_pow2
    have hpow5 : 2 ^ (P + 8) = 32 * 2 ^ (P + 3) := by
      rw [show P + 8 = 5 + (P + 3) by omega, pow_add]; ring
    have h2 : (288 * hC0) % (32 * 2 ^ (P + 3)) = (288 * f0) % (32 * 2 ^ (P + 3)) := by
      rw [hpow5] at h1
      have hlt82 : 82 < 32 * 2 ^ (P + 3) := by
        have h8 : 8 ≤ 2 ^ (P + 3) := by
          have h2p : 1 ≤ 2 ^ P := Nat.one_le_pow _ 2 (by decide)
          have h23 : 2 ^ 3 = 8 := by decide
          rw [pow_add, h23]; omega
        omega
      have hsub := congrArg (fun x => (x + (32 * 2 ^ (P + 3) - 82)) % (32 * 2 ^ (P + 3))) h1
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hsub
      have hL : 82 + 288 * hC0 + (32 * 2 ^ (P + 3) - 82) = 288 * hC0 + 32 * 2 ^ (P + 3) := by omega
      have hR : 82 + 288 * f0 + (32 * 2 ^ (P + 3) - 82) = 288 * f0 + 32 * 2 ^ (P + 3) := by omega
      rw [hL, hR, Nat.add_mod_right, Nat.add_mod_right] at hsub
      exact hsub
    have h3 : (9 * hC0) % 2 ^ (P + 3) = (9 * f0) % 2 ^ (P + 3) := by
      rw [show 288 * hC0 = 32 * (9 * hC0) by ring, show 288 * f0 = 32 * (9 * f0) by ring,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 32) h2
    -- Since gcd(9, 2^(P+3)) = 1, 9 * (hC0 % m) ≡ 9 * (f0 % m) (mod m) implies hC0 % m = f0 % m
    set m := 2 ^ (P + 3)
    have hcop : Nat.Coprime 9 m := Nat.Coprime.pow_right (P + 3) (by decide : Nat.Coprime 9 2)
    have h4 : (9 * (hC0 % m)) % m = (9 * (f0 % m)) % m := by
      simp only [Nat.mul_mod, Nat.mod_mod] at h3 ⊢; exact h3
    by_cases hle : f0 % m ≤ hC0 % m
    · have hdvd : m ∣ 9 * (hC0 % m - f0 % m) := by
        have hda := (Nat.div_add_mod (9 * (f0 % m)) m).symm
        have hdb := (Nat.div_add_mod (9 * (hC0 % m)) m).symm
        have hq : 9 * (f0 % m) / m ≤ 9 * (hC0 % m) / m :=
          Nat.div_le_div_right (Nat.mul_le_mul_left 9 hle)
        refine ⟨9 * (hC0 % m) / m - 9 * (f0 % m) / m, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd2 : m ∣ (hC0 % m - f0 % m) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hlt : hC0 % m - f0 % m < m := by
        have := Nat.mod_lt hC0 (by positivity : 0 < m); omega
      have hzero : hC0 % m - f0 % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    · have hdvd : m ∣ 9 * (f0 % m - hC0 % m) := by
        have hda := (Nat.div_add_mod (9 * (hC0 % m)) m).symm
        have hdb := (Nat.div_add_mod (9 * (f0 % m)) m).symm
        have hq : 9 * (hC0 % m) / m ≤ 9 * (f0 % m) / m :=
          Nat.div_le_div_right (Nat.mul_le_mul_left 9 (by omega))
        refine ⟨9 * (f0 % m) / m - 9 * (hC0 % m) / m, ?_⟩
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        omega
      have hdvd2 : m ∣ (f0 % m - hC0 % m) := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hlt : f0 % m - hC0 % m < m := by
        have := Nat.mod_lt f0 (by positivity : 0 < m); omega
      have hzero : f0 % m - hC0 % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
  -- Now hB(w) = hB1 + 2^(D + M + P + 9) * w, hC(w) = hC0 + 2^(P+3) * 3^(o+1) * w
  set hB1 := r0 + 2 ^ D * (b0 + 2 * r1')
  -- Apply UniversalAffineMerger on the UPPER arms 9*parent(hB(w)) - 1 vs 9*parent(hC(w)) - 1
  -- 9*parent(h0 + hs*w) - 1 = (737 + 2592*h0) + 2592*hs*w, 2592 = 2^5 * 3^4
  obtain ⟨K1, rw1, W0, k1, k2, hrw1_lt, hup_all⟩ :=
    universal_dyadic_triadic_merges
      (737 + 2592 * hB1) (737 + 2592 * hC0) 1 (D + M + P + 14) (P + 8) 4 (o + 5) (by decide)
  set K := M + P + 9 + K1
  set baseH := hB1 + 2 ^ (D + M + P + 9) * rw1
  set r := baseH % 2 ^ (D + K)
  set W1 := max W0 (hC0 + 1)
  set H0 := hB1 + 2 ^ (D + M + P + 9) * (rw1 + 2 ^ K1 * W1)
  have hr_lt : r < 2 ^ (D + K) := Nat.mod_lt _ (by positivity)
  have hr_modD : r % 2 ^ D = h0 % 2 ^ D := by
    have hdvd : 2 ^ D ∣ 2 ^ (D + K) := by rw [pow_add]; exact dvd_mul_right _ _
    have h1 : r % 2 ^ D = baseH % 2 ^ D := Nat.mod_mod_of_dvd baseH hdvd
    rw [h1]
    have h2 : baseH = r0 + 2 ^ D * (b0 + 2 * r1' + 2 ^ (M + P + 9) * rw1) := by
      dsimp only [baseH, hB1]; rw [show D + M + P + 9 = D + (M + P + 9) by omega, pow_add]; ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, H0, hr_lt, hr_modD, fun h hhH0 hhMod => ?_⟩
  have hpowDK : 2 ^ (D + K) = 2 ^ (D + M + P + 9) * 2 ^ K1 := by
    rw [show D + K = (D + M + P + 9) + K1 by omega, pow_add]
  have hh_ge_base : baseH ≤ h := by
    have hle1 : baseH ≤ H0 := by
      dsimp only [baseH, H0]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
    omega
  have hdvd_diff : 2 ^ (D + K) ∣ (h - baseH) := by
    have h1 := (Nat.div_add_mod h (2 ^ (D + K))).symm
    have h2 := (Nat.div_add_mod baseH (2 ^ (D + K))).symm
    have hq_le : baseH / 2 ^ (D + K) ≤ h / 2 ^ (D + K) := Nat.div_le_div_right hh_ge_base
    refine ⟨h / 2 ^ (D + K) - baseH / 2 ^ (D + K), ?_⟩
    have hsub : 2 ^ (D + K) * (h / 2 ^ (D + K) - baseH / 2 ^ (D + K)) =
        2 ^ (D + K) * (h / 2 ^ (D + K)) - 2 ^ (D + K) * (baseH / 2 ^ (D + K)) :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  obtain ⟨qW, hqW⟩ := hdvd_diff
  set w := rw1 + 2 ^ K1 * qW
  have hh_eq : h = hB1 + 2 ^ (D + M + P + 9) * w := by
    have h1 : h = baseH + 2 ^ (D + K) * qW := by omega
    calc h = (hB1 + 2 ^ (D + M + P + 9) * rw1) + (2 ^ (D + M + P + 9) * 2 ^ K1) * qW := by
            rw [h1, hpowDK]
      _ = hB1 + 2 ^ (D + M + P + 9) * (rw1 + 2 ^ K1 * qW) := by ring
  have hw_ge_W1 : W1 ≤ w := by
    have hle : hB1 + 2 ^ (D + M + P + 9) * (rw1 + 2 ^ K1 * W1) ≤ hB1 + 2 ^ (D + M + P + 9) * w := by
      rw [← hh_eq]; exact hhH0
    have hle2 := Nat.le_of_mul_le_mul_left
      (by omega : 2 ^ (D + M + P + 9) * (rw1 + 2 ^ K1 * W1) ≤ 2 ^ (D + M + P + 9) * w)
      (by positivity : 0 < 2 ^ (D + M + P + 9))
    have h1 : 1 ≤ 2 ^ K1 := Nat.one_le_pow _ 2 (by decide)
    have h2 : 1 * W1 ≤ 2 ^ K1 * W1 := Nat.mul_le_mul_right W1 h1
    omega
  have hw_mod : w % 2 ^ K1 = rw1 := by
    dsimp only [w]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrw1_lt]
  have hw_W0 : W0 ≤ w := le_trans (le_max_left _ _) hw_ge_W1
  have hw_hC0 : hC0 + 1 ≤ w := le_trans (le_max_right _ _) hw_ge_W1
  set hC := hC0 + 2 ^ (P + 3) * 3 ^ (o + 1) * w
  -- 1. Live (parent h) and Live (parent hC)
  have hh_modD : h % 2 ^ D = h0 % 2 ^ D := by
    have hdvd : 2 ^ D ∣ 2 ^ (D + K) := by rw [pow_add]; exact dvd_mul_right _ _
    have := Nat.mod_mod_of_dvd h hdvd
    rw [hhMod, hr_modD] at this
    exact this.symm
  have liveB : Live (parent h) := by
    apply live_of_mod8_or_even
    rcases hB_live with ⟨h7, hD3⟩ | ⟨h2, hD1⟩
    · left
      have hdvd : 8 ∣ 2 ^ D := by
        have hEq : 2 ^ D = 8 * 2 ^ (D - 3) := by
          calc 2 ^ D = 2 ^ (3 + (D - 3)) := congrArg (2 ^ ·) (by omega)
            _ = 8 * 2 ^ (D - 3) := by rw [pow_add]; ring
        rw [hEq]; exact dvd_mul_right 8 _
      have h1 := Nat.mod_mod_of_dvd h hdvd
      have h2' := Nat.mod_mod_of_dvd h0 hdvd
      have hmod8 : h % 8 = h0 % 8 := by rw [← h1, ← h2', hh_modD]
      omega
    · right
      have hdvd : 2 ∣ 2 ^ D := by
        have hEq : 2 ^ D = 2 * 2 ^ (D - 1) := by
          calc 2 ^ D = 2 ^ (1 + (D - 1)) := congrArg (2 ^ ·) (by omega)
            _ = 2 * 2 ^ (D - 1) := by rw [pow_add]; ring
        rw [hEq]; exact dvd_mul_right 2 _
      have h1 := Nat.mod_mod_of_dvd h hdvd
      have h2' := Nat.mod_mod_of_dvd h0 hdvd
      have hmod2 : h % 2 = h0 % 2 := by rw [← h1, ← h2', hh_modD]
      omega
  have hhC_mod : hC % 2 ^ (P + 3) = f0 % 2 ^ (P + 3) := by
    dsimp only [hC]
    rw [show 2 ^ (P + 3) * 3 ^ (o + 1) * w = 2 ^ (P + 3) * (3 ^ (o + 1) * w) by ring,
      Nat.add_mul_mod_self_left, hhC0_mod]
  have liveC : Live (parent hC) := by
    apply live_of_mod8_or_even
    have hdvd8 : 8 ∣ 2 ^ (P + 3) := by
      rw [show P + 3 = 3 + P by omega, pow_add]; exact dvd_mul_right 8 _
    have hmod8 : hC % 8 = f0 % 8 := by
      have h1 := Nat.mod_mod_of_dvd hC hdvd8
      have h2 := Nat.mod_mod_of_dvd f0 hdvd8
      rw [← h1, ← h2, hhC_mod]
    rcases hf0_live with hf7 | hf2
    · left; omega
    · right; omega
  -- 2. hC < h
  have hhC_lt_h : hC < h := by
    have hpow_split : 2 ^ (D + M + P + 9) = 2 ^ (P + 3) * 2 ^ M * 2 ^ (D + 6) := by
      rw [show D + M + P + 9 = (P + 3) + M + (D + 6) by omega, pow_add, pow_add]
    have h1 : 1 ≤ 2 ^ (P + 3) := Nat.one_le_pow _ 2 (by decide)
    have h2 : 64 ≤ 2 ^ (D + 6) := by
      have h2d : 1 ≤ 2 ^ D := Nat.one_le_pow _ 2 (by decide)
      have h26 : 2 ^ 6 = 64 := by decide
      rw [pow_add, h26]; omega
    have hmul1 : 2 ^ (P + 3) * 3 ^ (o + 1) ≤ 2 ^ (P + 3) * 2 ^ M :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul2 : (2 ^ (P + 3) * 2 ^ M) * 2 ≤ 2 ^ (D + M + P + 9) := by
      rw [hpow_split]; exact Nat.mul_le_mul_left _ (by omega)
    have hpos_pm : 1 ≤ 2 ^ (P + 3) * 2 ^ M :=
      Nat.mul_pos h1 (by positivity)
    have hslope_lt : 2 ^ (P + 3) * 3 ^ (o + 1) + 1 ≤ 2 ^ (D + M + P + 9) := by omega
    have hmul3 : (2 ^ (P + 3) * 3 ^ (o + 1) + 1) * w ≤ 2 ^ (D + M + P + 9) * w :=
      Nat.mul_le_mul_right w hslope_lt
    have hdist : (2 ^ (P + 3) * 3 ^ (o + 1) + 1) * w = 2 ^ (P + 3) * 3 ^ (o + 1) * w + w := by ring
    dsimp only [hC]
    rw [hh_eq]
    omega
  -- 3. Price inequality: hC % 2^P = f0 % 2^P implies price (parent hC) ≤ price (parent h)
  have hhC_modP : hC % 2 ^ P = f0 % 2 ^ P := by
    have hdvdP : 2 ^ P ∣ 2 ^ (P + 3) := by rw [pow_add]; exact dvd_mul_right _ _
    have h1 := Nat.mod_mod_of_dvd hC hdvdP
    have h2 := Nat.mod_mod_of_dvd f0 hdvdP
    rw [← h1, ← h2, hhC_mod]
  have hweight_lt : price (parent hC) * parent hC < price (parent h) * parent h := by
    calc price (parent hC) * parent hC
        ≤ price (parent h) * parent hC := Nat.mul_le_mul_right _ (hfloor hC h hhC_modP)
      _ < price (parent h) * parent h :=
          Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) (hpos (parent h))
  -- 4. Lower arm Meets (parent h) (parent hC)
  have hlo : Meets (parent h) (parent hC) := by
    refine ⟨M + 1 + (D + 5), 0, ?_⟩
    rw [Function.iterate_zero_apply,
      Function.iterate_add_apply shortcutStep (M + 1) (D + 5)]
    have harg : parent h = (82 + 288 * r0) + 2 ^ (D + 5) * 9 * (b0 + 2 * (r1' + 2 ^ (M + P + 8) * w)) := by
      dsimp only [parent]; rw [hh_eq]; dsimp only [hB1]
      have hp1 : 2 ^ (D + M + P + 9) = 2 ^ D * 2 ^ (M + P + 8) * 2 := by
        calc 2 ^ (D + M + P + 9) = 2 ^ ((D + (M + P + 8)) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 ^ D * 2 ^ (M + P + 8) * 2 := by rw [pow_add, pow_add]; ring
      have hp2 : 2 ^ (D + 5) = 2 ^ D * 32 := by rw [pow_add]; ring
      rw [hp1, hp2]; ring
    rw [harg, hstrip]
    rw [Function.iterate_add_apply shortcutStep M 1, Function.iterate_one]
    have hodd_arg : A + 3 ^ o * 9 * (b0 + 2 * (r1' + 2 ^ (M + P + 8) * w)) =
        2 * (A1 / 2 + 3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) + 1 := by
      set qA1 := A1 / 2
      have hA1_eq : A1 = 2 * qA1 + 1 := by omega
      have h9 : 3 ^ o * 9 = 3 ^ (o + 2) := by rw [pow_add]; ring
      rw [h9]
      calc A + 3 ^ (o + 2) * (b0 + 2 * (r1' + 2 ^ (M + P + 8) * w))
          = A1 + 2 * (3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) := by dsimp only [A1]; ring
        _ = (2 * qA1 + 1) + 2 * (3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) := by rw [hA1_eq]
        _ = 2 * (qA1 + 3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) + 1 := by ring
    rw [hodd_arg, shortcutStep_two_mul_add_one]
    have hfac : 3 * (A1 / 2 + 3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) + 2 = 2 ^ M * parent hC := by
      have h1 : 3 * (A1 / 2 + 3 ^ (o + 2) * (r1' + 2 ^ (M + P + 8) * w)) + 2 =
          (B + 3 ^ (o + 3) * r1') + 2 ^ M * (2 ^ (P + 8) * 3 ^ (o + 3) * w) := by
        dsimp only [B]; rw [pow_succ, hpowMP8]; ring
      rw [h1, hQ_eq, ← hQ_parent, ← Nat.mul_add]
      congr 1
      dsimp only [parent, hC]
      rw [show P + 8 = (P + 3) + 5 by omega, show o + 3 = (o + 1) + 2 by omega, pow_add, pow_add]
      ring
    rw [hfac, shortcutStep_pow2_mul]
  -- 5. Upper arm Meets (9 * parent h - 1) (9 * parent hC - 1)
  have hup : Meets (9 * parent h - 1) (9 * parent hC - 1) := by
    refine ⟨k1, k2, ?_⟩
    have hstep := hup_all w hw_W0 hw_mod
    have hL : 737 + 2592 * hB1 + 2 ^ (D + M + P + 14) * 3 ^ 4 * 1 * w = 9 * parent h - 1 := by
      dsimp only [parent]; rw [hh_eq]
      have : 2 ^ (D + M + P + 14) * 3 ^ 4 * 1 * w = 2592 * (2 ^ (D + M + P + 9) * w) := by
        rw [show D + M + P + 14 = (D + M + P + 9) + 5 by omega, pow_add]; ring
      rw [this]; omega
    have hR : 737 + 2592 * hC0 + 2 ^ (P + 8) * 3 ^ (o + 5) * 1 * w = 9 * parent hC - 1 := by
      dsimp only [parent, hC]
      have : 2 ^ (P + 8) * 3 ^ (o + 5) * 1 * w = 2592 * (2 ^ (P + 3) * 3 ^ (o + 1) * w) := by
        rw [show P + 8 = (P + 3) + 5 by omega, show o + 5 = (o + 1) + 4 by omega, pow_add, pow_add]
        ring
      rw [this]; omega
    rw [← hL, ← hR]
    exact hstep
  -- 6. Combine into Row314CommonRank.Paid
  refine Or.inr (Or.inr (Or.inl ⟨parent hC, by unfold parent; omega, by unfold parent; omega, ?_, hlo, hup⟩))
  rw [ThreeRow314Price.at_open314 liveC (by unfold parent; omega),
      ThreeRow314Price.at_open314 liveB (by unfold parent; omega)]
  exact hweight_lt

/-- **2^P-Periodic Price Corollary**: On ANY positive `2^P`-periodic `ThreeRow314Price.weight L price mult`
common rank attaining its minimum price at some live helper `f0`, the unpaid companion-five and
own-height-one indices are 2-adically nowhere dense. -/
theorem row314_unpaid_nowhere_dense_2adic {L mult P : ℕ} {price : ℕ → ℕ}
    (hper : ∀ n, price (n + 2 ^ P) = price n)
    (hpos : ∀ n, 0 < price n)
    (f0 : ℕ) (hf0_live : f0 % 8 = 7 ∨ f0 % 2 = 0)
    (hmin : ∀ h, price (parent f0) ≤ price (parent h))
    (h0 D : ℕ) (hB_live : (h0 % 8 = 7 ∧ 3 ≤ D) ∨ (h0 % 2 = 0 ∧ 1 ≤ D)) :
    ∃ K r H0 : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = h0 % 2 ^ D ∧
      ∀ h, H0 ≤ h → h % 2 ^ (D + K) = r →
        Paid (ThreeRow314Price.weight L price mult) h := by
  have hper_mul : ∀ n q, price (n + q * 2 ^ P) = price n := by
    intro n q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hper_mod : ∀ x y, x % 2 ^ P = y % 2 ^ P → price x = price y := by
    intro x y hxy
    have hx : x = x % 2 ^ P + (x / 2 ^ P) * 2 ^ P := by
      have := (Nat.div_add_mod x (2 ^ P)).symm; linarith
    have hy : y = y % 2 ^ P + (y / 2 ^ P) * 2 ^ P := by
      have := (Nat.div_add_mod y (2 ^ P)).symm; linarith
    rw [hx, hy, hper_mul, hper_mul, hxy]
  refine row314_unpaid_nowhere_dense_of_floor_cylinder (P := P) hpos f0 hf0_live ?_ h0 D hB_live
  intro hC hB hmod
  have hEq : price (parent hC) = price (parent f0) := by
    apply hper_mod
    dsimp only [parent]
    rw [Nat.add_mod, Nat.add_mod 82, Nat.mul_mod, Nat.mul_mod 288, hmod]
  rw [hEq]
  exact hmin hB

/-! ## Section 4: Rank-Independent Equal-Clock Zero-Gate Self-Meetings (Open-Dense on EVERY Rank `W`!) -/

/-- When both affine progressions share the same dyadic exponent `v`, `UniversalAffineMerger`
produces an **equal-clock** (`k` steps on BOTH arms) merger on a full 2-adic residue class. -/
theorem universal_equal_v_merges (A B d v p q : ℕ) (hd : d % 2 = 1) :
    ∃ K r S0 k : ℕ, r < 2 ^ K ∧
      ∀ s, S0 ≤ s → s % 2 ^ K = r →
        shortcutStep^[k] (A + 2 ^ v * 3 ^ p * d * s) =
        shortcutStep^[k] (B + 2 ^ v * 3 ^ q * d * s) := by
  obtain ⟨A', o1, hA⟩ := strip_pow2_slope A v (3 ^ p * d)
  obtain ⟨B', o2, hB⟩ := strip_pow2_slope B v (3 ^ q * d)
  have hA' : ∀ s, shortcutStep^[v] (A + 2 ^ v * 3 ^ p * d * s) = A' + 3 ^ (o1 + p) * d * s := by
    intro s
    rw [show 2 ^ v * 3 ^ p * d * s = 2 ^ v * (3 ^ p * d) * s by ring, hA s, pow_add]; ring
  have hB' : ∀ s, shortcutStep^[v] (B + 2 ^ v * 3 ^ q * d * s) = B' + 3 ^ (o2 + q) * d * s := by
    intro s
    rw [show 2 ^ v * 3 ^ q * d * s = 2 ^ v * (3 ^ q * d) * s by ring, hB s, pow_add]; ring
  by_cases hle : o2 + q ≤ o1 + p
  · set m := (o1 + p) - (o2 + q)
    set rOff : ℤ := (A' : ℤ) - (3 ^ m : ℤ) * (B' : ℤ)
    obtain ⟨K, c, M, k, hc, hall⟩ := pow3_merges_mod_pow2 m rOff
    have hmul_odd : (3 ^ (o2 + q) * d) % 2 = 1 := by
      have hp3 := pow3_odd (o2 + q); rw [Nat.mul_mod, hp3, hd]
    obtain ⟨r, hr_lt, hr_mod⟩ := exists_mul_add_mod_pow2 (3 ^ (o2 + q) * d) B' c K hmul_odd
    rw [Nat.mod_eq_of_lt hc] at hr_mod
    refine ⟨K, r, M, k + v, hr_lt, fun s hsM hsMod => ?_⟩
    set Y := B' + 3 ^ (o2 + q) * d * s
    have hYM : M ≤ Y := by
      have h1 : 1 ≤ 3 ^ (o2 + q) := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ d := by omega
      have hpos : 1 ≤ 3 ^ (o2 + q) * d := Nat.mul_pos h1 h2
      dsimp only [Y]; nlinarith
    have hYmod : Y % 2 ^ K = c := by
      set qs := s / 2 ^ K
      have hsd : s = 2 ^ K * qs + r := by rw [← hsMod]; exact (Nat.div_add_mod s (2 ^ K)).symm
      have hY_rw : Y = 2 ^ K * (3 ^ (o2 + q) * d * qs) + (3 ^ (o2 + q) * d * r + B') := by
        dsimp only [Y]; rw [hsd]; ring
      rw [hY_rw, Nat.mul_add_mod, hr_mod]
    obtain ⟨_, heq⟩ := hall Y hYM hYmod
    have hX_eq : ((3 ^ m : ℤ) * Y + rOff).toNat = A' + 3 ^ (o1 + p) * d * s := by
      have hp_eq : o1 + p = m + (o2 + q) := by omega
      have hInt : ((A' + 3 ^ (o1 + p) * d * s : ℕ) : ℤ) = (3 ^ m : ℤ) * Y + rOff := by
        dsimp only [Y, rOff]; rw [hp_eq, pow_add]; push_cast; ring
      rw [← hInt, Int.toNat_natCast]
    rw [Function.iterate_add_apply shortcutStep k v,
      Function.iterate_add_apply shortcutStep k v, hA' s, hB' s, ← hX_eq]
    exact heq
  · set m := (o2 + q) - (o1 + p)
    set rOff : ℤ := (B' : ℤ) - (3 ^ m : ℤ) * (A' : ℤ)
    obtain ⟨K, c, M, k, hc, hall⟩ := pow3_merges_mod_pow2 m rOff
    have hmul_odd : (3 ^ (o1 + p) * d) % 2 = 1 := by
      have hp3 := pow3_odd (o1 + p); rw [Nat.mul_mod, hp3, hd]
    obtain ⟨r, hr_lt, hr_mod⟩ := exists_mul_add_mod_pow2 (3 ^ (o1 + p) * d) A' c K hmul_odd
    rw [Nat.mod_eq_of_lt hc] at hr_mod
    refine ⟨K, r, M, k + v, hr_lt, fun s hsM hsMod => ?_⟩
    set Y := A' + 3 ^ (o1 + p) * d * s
    have hYM : M ≤ Y := by
      have h1 : 1 ≤ 3 ^ (o1 + p) := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ d := by omega
      have hpos : 1 ≤ 3 ^ (o1 + p) * d := Nat.mul_pos h1 h2
      dsimp only [Y]; nlinarith
    have hYmod : Y % 2 ^ K = c := by
      set qs := s / 2 ^ K
      have hsd : s = 2 ^ K * qs + r := by rw [← hsMod]; exact (Nat.div_add_mod s (2 ^ K)).symm
      have hY_rw : Y = 2 ^ K * (3 ^ (o1 + p) * d * qs) + (3 ^ (o1 + p) * d * r + A') := by
        dsimp only [Y]; rw [hsd]; ring
      rw [hY_rw, Nat.mul_add_mod, hr_mod]
    obtain ⟨_, heq⟩ := hall Y hYM hYmod
    have hX_eq : ((3 ^ m : ℤ) * Y + rOff).toNat = B' + 3 ^ (o2 + q) * d * s := by
      have hp_eq : o2 + q = m + (o1 + p) := by omega
      have hInt : ((B' + 3 ^ (o2 + q) * d * s : ℕ) : ℤ) = (3 ^ m : ℤ) * Y + rOff := by
        dsimp only [Y, rOff]; rw [hp_eq, pow_add]; push_cast; ring
      rw [← hInt, Int.toNat_natCast]
    rw [Function.iterate_add_apply shortcutStep k v,
      Function.iterate_add_apply shortcutStep k v, hA' s, hB' s, ← hX_eq]
    exact heq.symm

/-- **Rank-Independent Open-Dense Zero-Gate `Merged` Theorem on Row 314**:
For **EVERY** 2-adic ball `h ≡ h0 (mod 2^D)`, there is an explicit full sub-ball `h ≡ r (mod 2^(D+K))`
and cutoff `H0` on which `parent h` and `9 * parent h - 1` merge at an **equal clock `k`**, hence
`OriginalPaidRayResidual.Merged (parent h)` holds and **`Row314CommonRank.Paid W h` holds on EVERY
rank `W : ℕ → ℕ` simultaneously** (zero helpers, zero price table, zero exceptions)! -/
theorem row314_merged_open_dense_every_rank (h0 D : ℕ) :
    ∃ K r H0 k : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = h0 % 2 ^ D ∧
      ∀ h, H0 ≤ h → h % 2 ^ (D + K) = r →
        shortcutStep^[k] (parent h) = shortcutStep^[k] (9 * parent h - 1) ∧
        Merged (parent h) ∧
        (∀ W : ℕ → ℕ, Paid W h) ∧
        (∀ W : ℕ → ℕ, Uniform W (parent h)) := by
  set r0 := h0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  obtain ⟨K, rs, S0, k, hrs_lt, hmerge⟩ :=
    universal_equal_v_merges (82 + 288 * r0) (737 + 2592 * r0) 1 (D + 5) 2 4 (by decide)
  set r := r0 + 2 ^ D * rs
  set H0 := r0 + 2 ^ D * S0
  have hr_lt : r < 2 ^ (D + K) := by
    dsimp only [r]; rw [pow_add]
    have h1 : r0 + 2 ^ D * rs < 2 ^ D * (rs + 1) := by rw [Nat.mul_succ]; omega
    have h2 : 2 ^ D * (rs + 1) ≤ 2 ^ D * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
    omega
  have hr_modD : r % 2 ^ D = h0 % 2 ^ D := by
    dsimp only [r]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, H0, k, hr_lt, hr_modD, fun h hhH0 hhMod => ?_⟩
  set qh := h / 2 ^ (D + K)
  set s := 2 ^ K * qh + rs
  have hh_eq : h = r0 + 2 ^ D * s := by
    have hd : h = 2 ^ (D + K) * qh + h % 2 ^ (D + K) := (Nat.div_add_mod h (2 ^ (D + K))).symm
    rw [hhMod, pow_add] at hd
    dsimp only [r] at hd
    calc h = 2 ^ D * 2 ^ K * qh + (r0 + 2 ^ D * rs) := hd
      _ = r0 + 2 ^ D * (2 ^ K * qh + rs) := by ring
  have hs_S0 : S0 ≤ s := by
    have h1 : r0 + 2 ^ D * S0 ≤ r0 + 2 ^ D * s := by rw [← hh_eq]; exact hhH0
    exact Nat.le_of_mul_le_mul_left (by omega : 2 ^ D * S0 ≤ 2 ^ D * s) (by positivity : 0 < 2 ^ D)
  have hs_mod : s % 2 ^ K = rs := by
    dsimp only [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs_lt]
  have hstep := hmerge s hs_S0 hs_mod
  have hL : 82 + 288 * r0 + 2 ^ (D + 5) * 3 ^ 2 * 1 * s = parent h := by
    dsimp only [parent]; rw [hh_eq, pow_add]; ring
  have hR : 737 + 2592 * r0 + 2 ^ (D + 5) * 3 ^ 4 * 1 * s = 9 * parent h - 1 := by
    dsimp only [parent]; rw [hh_eq]
    have : 2 ^ (D + 5) * 3 ^ 4 * 1 * s = 2592 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this]; omega
  rw [hL, hR] at hstep
  have hm : Merged (parent h) := ⟨k, hstep⟩
  exact ⟨hstep, hm, fun _ => Or.inl hm, fun _ => uniform_of_meets ⟨k, k, hstep⟩⟩

/-- **Rank-Independent Open-Dense Zero-Gate `Merged` Theorem on Row 224 (`244 + 576*t`)**:
For **EVERY** 2-adic ball `t ≡ t0 (mod 2^D)`, there is an explicit full sub-ball `t ≡ r (mod 2^(D+K))`
and cutoff `T0` on which `244 + 576*t` and `9*(244 + 576*t) - 1` merge at an **equal clock `k`**,
hence `Merged (244 + 576*t)` and `TriplingRankWall.Uniform W (244 + 576*t)` hold on **EVERY** rank `W`! -/
theorem row224_merged_open_dense_every_rank (t0 D : ℕ) :
    ∃ K r T0 k : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = t0 % 2 ^ D ∧
      ∀ t, T0 ≤ t → t % 2 ^ (D + K) = r →
        shortcutStep^[k] (244 + 576 * t) = shortcutStep^[k] (9 * (244 + 576 * t) - 1) ∧
        Merged (244 + 576 * t) ∧
        (∀ W : ℕ → ℕ, Uniform W (244 + 576 * t)) := by
  set r0 := t0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  obtain ⟨K, rs, S0, k, hrs_lt, hmerge⟩ :=
    universal_equal_v_merges (244 + 576 * r0) (2195 + 5184 * r0) 1 (D + 6) 2 4 (by decide)
  set r := r0 + 2 ^ D * rs
  set T0 := r0 + 2 ^ D * S0
  have hr_lt : r < 2 ^ (D + K) := by
    dsimp only [r]; rw [pow_add]
    have h1 : r0 + 2 ^ D * rs < 2 ^ D * (rs + 1) := by rw [Nat.mul_succ]; omega
    have h2 : 2 ^ D * (rs + 1) ≤ 2 ^ D * 2 ^ K := Nat.mul_le_mul_left _ (by omega)
    omega
  have hr_modD : r % 2 ^ D = t0 % 2 ^ D := by
    dsimp only [r]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, T0, k, hr_lt, hr_modD, fun t htT0 htMod => ?_⟩
  set qt := t / 2 ^ (D + K)
  set s := 2 ^ K * qt + rs
  have ht_eq : t = r0 + 2 ^ D * s := by
    have hd : t = 2 ^ (D + K) * qt + t % 2 ^ (D + K) := (Nat.div_add_mod t (2 ^ (D + K))).symm
    rw [htMod, pow_add] at hd
    dsimp only [r] at hd
    calc t = 2 ^ D * 2 ^ K * qt + (r0 + 2 ^ D * rs) := hd
      _ = r0 + 2 ^ D * (2 ^ K * qt + rs) := by ring
  have hs_S0 : S0 ≤ s := by
    have h1 : r0 + 2 ^ D * S0 ≤ r0 + 2 ^ D * s := by rw [← ht_eq]; exact htT0
    exact Nat.le_of_mul_le_mul_left (by omega : 2 ^ D * S0 ≤ 2 ^ D * s) (by positivity : 0 < 2 ^ D)
  have hs_mod : s % 2 ^ K = rs := by
    dsimp only [s]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs_lt]
  have hstep := hmerge s hs_S0 hs_mod
  have hL : 244 + 576 * r0 + 2 ^ (D + 6) * 3 ^ 2 * 1 * s = 244 + 576 * t := by
    rw [ht_eq, pow_add]; ring
  have hR : 2195 + 5184 * r0 + 2 ^ (D + 6) * 3 ^ 4 * 1 * s = 9 * (244 + 576 * t) - 1 := by
    rw [ht_eq]
    have : 2 ^ (D + 6) * 3 ^ 4 * 1 * s = 5184 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this]; omega
  rw [hL, hR] at hstep
  have hm : Merged (244 + 576 * t) := ⟨k, hstep⟩
  exact ⟨hstep, hm, fun _ => uniform_of_meets ⟨k, k, hstep⟩⟩

/-- **Direct Open-Dense Self-Merger on `ForwardFreeHalving`**:
For **EVERY** 2-adic ball `u ≡ u0 (mod 2^D)`, there is an explicit full sub-ball `u ≡ r (mod 2^(D+K))`
and cutoff `U0` on which `4 * u - 1` and `64 * u - 1` merge directly (`Meets (4*u - 1) (64*u - 1)`),
without needing any smaller `v < u` or induction! -/
theorem forward_self_merge_open_dense (u0 D : ℕ) :
    ∃ K r U0 k1 k2 : ℕ, r < 2 ^ (D + K) ∧ r % 2 ^ D = u0 % 2 ^ D ∧
      ∀ u, U0 ≤ u → u % 2 ^ (D + K) = r →
        shortcutStep^[k1] (4 * u - 1) = shortcutStep^[k2] (64 * u - 1) ∧
        Meets (4 * u - 1) (64 * u - 1) := by
  set r0 := u0 % 2 ^ D
  have hr0_lt : r0 < 2 ^ D := Nat.mod_lt _ (by positivity)
  set uBase := r0 + 2 ^ D
  have huBase_pos : 1 ≤ uBase := by
    have : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by decide); omega
  obtain ⟨K, rs, S0, k1, k2, hrs_lt, hmerge⟩ :=
    universal_dyadic_triadic_merges (4 * uBase - 1) (64 * uBase - 1) 1 (D + 2) (D + 6) 0 0 (by decide)
  set baseU := uBase + 2 ^ D * rs
  set r := baseU % 2 ^ (D + K)
  set U0 := uBase + 2 ^ D * (rs + 2 ^ K * S0)
  have hr_lt : r < 2 ^ (D + K) := Nat.mod_lt _ (by positivity)
  have hr_modD : r % 2 ^ D = u0 % 2 ^ D := by
    have hdvd : 2 ^ D ∣ 2 ^ (D + K) := by rw [pow_add]; exact dvd_mul_right _ _
    have h1 : r % 2 ^ D = baseU % 2 ^ D := Nat.mod_mod_of_dvd baseU hdvd
    rw [h1]
    have h2 : baseU = r0 + 2 ^ D * (1 + rs) := by dsimp only [baseU, uBase]; ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  refine ⟨K, r, U0, k1, k2, hr_lt, hr_modD, fun u huU0 huMod => ?_⟩
  have hu_ge_base : baseU ≤ u := by
    have hle1 : baseU ≤ U0 := by
      dsimp only [baseU, U0]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
    omega
  have hdvd_diff : 2 ^ (D + K) ∣ (u - baseU) := by
    have h1 := (Nat.div_add_mod u (2 ^ (D + K))).symm
    have h2 := (Nat.div_add_mod baseU (2 ^ (D + K))).symm
    have hq_le : baseU / 2 ^ (D + K) ≤ u / 2 ^ (D + K) := Nat.div_le_div_right hu_ge_base
    refine ⟨u / 2 ^ (D + K) - baseU / 2 ^ (D + K), ?_⟩
    have hsub : 2 ^ (D + K) * (u / 2 ^ (D + K) - baseU / 2 ^ (D + K)) =
        2 ^ (D + K) * (u / 2 ^ (D + K)) - 2 ^ (D + K) * (baseU / 2 ^ (D + K)) :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  obtain ⟨qs, hqs⟩ := hdvd_diff
  set s := rs + 2 ^ K * qs
  have hu_eq : u = uBase + 2 ^ D * s := by
    have h1 : u = baseU + 2 ^ (D + K) * qs := by omega
    calc u = (uBase + 2 ^ D * rs) + (2 ^ D * 2 ^ K) * qs := by rw [h1, pow_add]
      _ = uBase + 2 ^ D * (rs + 2 ^ K * qs) := by ring
  have hs_S0 : S0 ≤ s := by
    have h1 : uBase + 2 ^ D * (rs + 2 ^ K * S0) ≤ uBase + 2 ^ D * s := by rw [← hu_eq]; exact huU0
    have h2 := Nat.le_of_mul_le_mul_left
      (by omega : 2 ^ D * (rs + 2 ^ K * S0) ≤ 2 ^ D * s) (by positivity : 0 < 2 ^ D)
    have h3 : 1 ≤ 2 ^ K := Nat.one_le_pow _ 2 (by decide)
    have h4 : 1 * S0 ≤ 2 ^ K * S0 := Nat.mul_le_mul_right S0 h3
    omega
  have hs_mod : s % 2 ^ K = rs := by
    dsimp only [s]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrs_lt]
  have hstep := hmerge s hs_S0 hs_mod
  have hL : 4 * uBase - 1 + 2 ^ (D + 2) * 3 ^ 0 * 1 * s = 4 * u - 1 := by
    have : 2 ^ (D + 2) * 3 ^ 0 * 1 * s = 4 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this, hu_eq]; omega
  have hR : 64 * uBase - 1 + 2 ^ (D + 6) * 3 ^ 0 * 1 * s = 64 * u - 1 := by
    have : 2 ^ (D + 6) * 3 ^ 0 * 1 * s = 64 * (2 ^ D * s) := by rw [pow_add]; ring
    rw [this, hu_eq]; omega
  rw [hL, hR] at hstep
  exact ⟨hstep, ⟨k1, k2, hstep⟩⟩

#print axioms E3_nowhere_dense_2adic
#print axioms row314_unpaid_nowhere_dense_of_floor_cylinder
#print axioms row314_unpaid_nowhere_dense_2adic
#print axioms universal_equal_v_merges
#print axioms row314_merged_open_dense_every_rank
#print axioms row224_merged_open_dense_every_rank
#print axioms forward_self_merge_open_dense

end CollatzConjecture.TwoAdicNowhereDensity
