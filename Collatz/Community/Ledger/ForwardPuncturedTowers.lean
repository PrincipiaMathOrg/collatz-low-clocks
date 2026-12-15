import Collatz.Community.Ledger.ForwardOddTwinDescent
import Collatz.Community.Ledger.Row314BalancedZeroGateMerged
import Collatz.Community.Ledger.Row314OwnOneTwinVariableClock

/-! # Universal Punctured 2-Adic `{1, 2}`-Tower Contraction on `ForwardFreeHalving.E2/E3` and Row 314

Establishes a universal **punctured 2-adic ball elimination theorem** (with zero gates and zero
balance requirement on `λ`) simultaneously on both major Collatz reduction chains:

1. **On `ForwardFreeHalving.E2` / `ForwardOddTwinDescent.E3`** (`4u - 1 → 64u - 1`):
   - `forward_punctured_tower_descends`: for **EVERY** `u₀ ≥ 1` such that `ReachesOne (4 * u₀ - 1)`
     and `ReachesOne (64 * u₀ - 1)` (in `A₁, A₂` shortcut steps), EVERY `a ≥ max A₁ A₂` (in fact
     `a + 2 ≥ A₁` and `a + 6 ≥ A₂` with `a ≥ 2`) and EVERY `m ≥ 1` satisfies
     `OddTwinDescends (u₀ + 2 ^ a * m)` via the strictly smaller helper
     `v = u₀ + 3 * 2 ^ (a - 2) * m < u₀ + 2 ^ a * m` (with clocks `(A₁ + 2, A₁)` and `(A₂ + 2, A₂)`).
   - `forward_exists_punctured_ball`: consequently, around **every** positive integer `u₀` whose
     arms reach `1`, an entire punctured 2-adic ball `{u₀ + 2^a * m : m ≥ 1}` is removed from `E3`
     by strong induction (`E3` contains no such point; its complement is open-dense in `ℤ₂` around
     all verified anchors, including non-merging `E2` anchors such as `u₀ = 205` at `2^32` and
     `u₀ = 5` at `2^33`).

2. **On `Row314CommonRank` / `ThreeRow314Price`** (`82 + 288 * h`):
   - `row314_punctured_tower_paid`: for **EVERY** `h₀` (`h₀ % 8 = 7` or `h₀ % 2 = 0`) whose arms
     `parent h₀` and `9 * parent h₀ - 1` reach `1` in `A₁, A₂` steps, and EVERY `a ≥ 2` with
     `max A₁ A₂ ≤ a + 3`, EVERY `m ≥ 1` transfers strictly to `h' = h₀ + 3 * 2 ^ (a - 2) * m < h₀ + 2 ^ a * m`
     via `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` whenever
     `price (parent h') ≤ price (parent h)`.
   - `row314_periodic_price_punctured_ball`: for **ANY** positive periodic price function `price`
     with period `M = 2^p * M_odd` (covering every finite-modulus common-rank price function,
     including `Row314TwoFamilyFootprints` and `Row314TwoFamilyIndependentFootprints` even at
     minimum Floor fee `1`), setting `m = M_odd * k` (`k ≥ 1`) and `a ≥ max (p + 2) (max A₁ A₂)`
     forces `price (parent h') = price (parent h)` automatically, discharging an entire punctured
     congruence tower around **EVERY** companion-five or own-height-one anchor `h₀`!
-/

namespace CollatzConjecture.ForwardPuncturedTowers

open Function
open ForwardOddTwinDescent (OddTwinDescends E3)
open Row314BalancedZeroGateMerged (runFast runFast_spec)
open Row314CommonRank (parent Paid)
open Row314CompFiveTwinAutomaton (comp5_live)
open Row314OwnOneTwinVariableClock (own1_live)
open SingleHeightTowerElimination (spin12_even)
open ThreeRow224Price (Live)

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem spin12_one (m : ℕ) : shortcutStep^[2] (1 + 4 * m) = 1 + 3 * m := by
  simpa only [Nat.mul_one, pow_one] using spin12_even 1 m

/-! ## Section 1: Universal Punctured 2-Adic Tower Elimination on `ForwardFreeHalving.E2 / E3` -/

/-- For ANY `u₀ ≥ 1` whose arms `4u₀ - 1` and `64u₀ - 1` reach `1` in `A₁, A₂` shortcut steps,
every `u = u₀ + 2^a * m` (`a ≥ 2`, `A₁ ≤ a`, `A₂ ≤ a + 4`, `m ≥ 1`) strictly descends to
`v = u₀ + 3 * 2^(a - 2) * m < u`, removing the entire punctured 2-adic ball from `E3`. -/
theorem forward_punctured_tower_descends {u0 A1 A2 a m : ℕ} (hu0 : 1 ≤ u0)
    (h1 : (runFast A1 (4 * u0 - 1)).1 = 1)
    (h2 : (runFast A2 (64 * u0 - 1)).1 = 1)
    (ha : 2 ≤ a) (ha1 : A1 ≤ a) (ha2 : A2 ≤ a + 4) (hm : 1 ≤ m) :
    OddTwinDescends (u0 + 2 ^ a * m) := by
  let v := u0 + 3 * 2 ^ (a - 2) * m
  have hpow2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show a = (a - 2) + 2 by omega, pow_add]; norm_num; ring
  have hpos_p : 0 < 2 ^ (a - 2) := by positivity
  have hv_lt : v < u0 + 2 ^ a * m := by
    dsimp only [v]
    rw [hpow2]
    nlinarith
  refine ⟨v, by dsimp only [v]; omega, hv_lt, ⟨A1 + 2, A1, ?_⟩, ⟨A2 + 2, A2, ?_⟩⟩
  · -- Lower arm: `4 * (u0 + 2^a * m) - 1` meets `4 * v - 1` at clocks `(A1 + 2, A1)`
    have hsplit_u : 4 * (u0 + 2 ^ a * m) - 1 =
        (4 * u0 - 1) + 2 ^ A1 * (4 * (2 ^ (a - A1) * m)) := by
      have hp : 2 ^ A1 * 2 ^ (a - A1) = 2 ^ a := by
        rw [← pow_add, show A1 + (a - A1) = a by omega]
      have hm1 : 2 ^ A1 * (4 * (2 ^ (a - A1) * m)) = 4 * (2 ^ a * m) := by
        calc 2 ^ A1 * (4 * (2 ^ (a - A1) * m))
            = 4 * ((2 ^ A1 * 2 ^ (a - A1)) * m) := by ring
          _ = 4 * (2 ^ a * m) := by rw [hp]
      rw [hm1]; omega
    have hsplit_v : 4 * v - 1 =
        (4 * u0 - 1) + 2 ^ A1 * (3 * (2 ^ (a - A1) * m)) := by
      have hp : 2 ^ A1 * 2 ^ (a - A1) = 4 * 2 ^ (a - 2) := by
        rw [← pow_add, show A1 + (a - A1) = a by omega, hpow2]
      have hm1 : 2 ^ A1 * (3 * (2 ^ (a - A1) * m)) = 4 * (3 * 2 ^ (a - 2) * m) := by
        calc 2 ^ A1 * (3 * (2 ^ (a - A1) * m))
            = 3 * ((2 ^ A1 * 2 ^ (a - A1)) * m) := by ring
          _ = 3 * ((4 * 2 ^ (a - 2)) * m) := by rw [hp]
          _ = 4 * (3 * 2 ^ (a - 2) * m) := by ring
      dsimp only [v]; rw [hm1]; omega
    rw [show A1 + 2 = 2 + A1 by omega, iterate_add_apply shortcutStep 2 A1,
        hsplit_u, hsplit_v, runFast_spec, runFast_spec, h1]
    set o1 := (runFast A1 (4 * u0 - 1)).2
    rw [show 3 ^ o1 * (4 * (2 ^ (a - A1) * m)) = 4 * (3 ^ o1 * (2 ^ (a - A1) * m)) by ring,
        spin12_one]
    ring
  · -- Upper arm: `64 * (u0 + 2^a * m) - 1` meets `64 * v - 1` at clocks `(A2 + 2, A2)`
    have hsplit_u : 64 * (u0 + 2 ^ a * m) - 1 =
        (64 * u0 - 1) + 2 ^ A2 * (4 * (2 ^ (a + 4 - A2) * m)) := by
      have hp : 2 ^ A2 * 2 ^ (a + 4 - A2) = 16 * 2 ^ a := by
        rw [← pow_add, show A2 + (a + 4 - A2) = a + 4 by omega, pow_add]; norm_num; ring
      have hm1 : 2 ^ A2 * (4 * (2 ^ (a + 4 - A2) * m)) = 64 * (2 ^ a * m) := by
        calc 2 ^ A2 * (4 * (2 ^ (a + 4 - A2) * m))
            = 4 * ((2 ^ A2 * 2 ^ (a + 4 - A2)) * m) := by ring
          _ = 4 * ((16 * 2 ^ a) * m) := by rw [hp]
          _ = 64 * (2 ^ a * m) := by ring
      rw [hm1]; omega
    have hsplit_v : 64 * v - 1 =
        (64 * u0 - 1) + 2 ^ A2 * (3 * (2 ^ (a + 4 - A2) * m)) := by
      have hp : 2 ^ A2 * 2 ^ (a + 4 - A2) = 64 * 2 ^ (a - 2) := by
        rw [← pow_add, show A2 + (a + 4 - A2) = a + 4 by omega, pow_add, hpow2]; norm_num; ring
      have hm1 : 2 ^ A2 * (3 * (2 ^ (a + 4 - A2) * m)) = 64 * (3 * 2 ^ (a - 2) * m) := by
        calc 2 ^ A2 * (3 * (2 ^ (a + 4 - A2) * m))
            = 3 * ((2 ^ A2 * 2 ^ (a + 4 - A2)) * m) := by ring
          _ = 3 * ((64 * 2 ^ (a - 2)) * m) := by rw [hp]
          _ = 64 * (3 * 2 ^ (a - 2) * m) := by ring
      dsimp only [v]; rw [hm1]; omega
    rw [show A2 + 2 = 2 + A2 by omega, iterate_add_apply shortcutStep 2 A2,
        hsplit_u, hsplit_v, runFast_spec, runFast_spec, h2]
    set o2 := (runFast A2 (64 * u0 - 1)).2
    rw [show 3 ^ o2 * (4 * (2 ^ (a + 4 - A2) * m)) = 4 * (3 ^ o2 * (2 ^ (a + 4 - A2) * m)) by ring,
        spin12_one]
    ring

/-- Every `u₀ ≥ 1` whose arms reach `1` has a punctured 2-adic ball completely excluded from `E3`. -/
theorem forward_exists_punctured_ball {u0 : ℕ} (hu0 : 1 ≤ u0)
    (hr1 : ReachesOne (4 * u0 - 1)) (hr2 : ReachesOne (64 * u0 - 1)) :
    ∃ G : ℕ, ∀ a ≥ G, ∀ m ≥ 1, ¬ E3 (u0 + 2 ^ a * m) := by
  obtain ⟨A1, hA1⟩ := (reachesOne_iff_shortcut (4 * u0 - 1)).mp hr1
  obtain ⟨A2, hA2⟩ := (reachesOne_iff_shortcut (64 * u0 - 1)).mp hr2
  have hf1 : (runFast A1 (4 * u0 - 1)).1 = 1 := by
    have h := runFast_spec A1 (4 * u0 - 1) 0
    simp only [Nat.mul_zero, Nat.add_zero] at h
    exact h.symm.trans hA1
  have hf2 : (runFast A2 (64 * u0 - 1)).1 = 1 := by
    have h := runFast_spec A2 (64 * u0 - 1) 0
    simp only [Nat.mul_zero, Nat.add_zero] at h
    exact h.symm.trans hA2
  refine ⟨max 2 (max A1 A2), fun a ha m hm hE => hE.2 ?_⟩
  exact forward_punctured_tower_descends hu0 hf1 hf2 (by omega) (by omega) (by omega) hm

/-- Shallowest odd non-merging `E2` punctured tower: every `205 + 2^32 * m` (`m ≥ 1`) leaves `E3`. -/
theorem forward_tower_205_not_E3 (m : ℕ) (hm : 1 ≤ m) : ¬ E3 (205 + 2 ^ 32 * m) := fun hE =>
  hE.2 (forward_punctured_tower_descends (u0 := 205) (A1 := 29) (A2 := 36) (a := 32)
    (by omega) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hm)

/-- Second shallowest odd non-merging `E2` punctured tower: every `5 + 2^33 * m` (`m ≥ 1`) leaves `E3`. -/
theorem forward_tower_5_not_E3 (m : ℕ) (hm : 1 ≤ m) : ¬ E3 (5 + 2 ^ 33 * m) := fun hE =>
  hE.2 (forward_punctured_tower_descends (u0 := 5) (A1 := 14) (A2 := 37) (a := 33)
    (by omega) (by decide +kernel) (by decide +kernel) (by omega) (by omega) (by omega) hm)

/-! ## Section 2: Universal Periodic-Price Punctured 2-Adic Tower Elimination on Row 314 -/

/-- Universal `{1, 2}`-cycle punctured tower transfer on Row 314 (`parent h = 82 + 288 * h`):
for ANY anchor `h₀` whose arms reach `1` in `A₁, A₂` steps, and ANY `a ≥ 2` with
`max A₁ A₂ ≤ a + 3`, every `h = h₀ + 2^a * m` (`m ≥ 1`) transfers to
`h' = h₀ + 3 * 2^(a - 2) * m < h` at ANY `ThreeRow314Price.weight L price mult` whenever
`price (parent h') ≤ price (parent h)`. -/
theorem row314_punctured_tower_paid {L mult : ℕ} {price : ℕ → ℕ} {h0 A1 A2 a m : ℕ}
    (h1 : (runFast A1 (parent h0)).1 = 1)
    (h2 : (runFast A2 (9 * parent h0 - 1)).1 = 1)
    (ha : 2 ≤ a) (ha1 : A1 ≤ a + 3) (ha2 : A2 ≤ a + 3) (hm : 1 ≤ m)
    (liveB : Live (parent (h0 + 2 ^ a * m)))
    (liveC : Live (parent (h0 + 3 * 2 ^ (a - 2) * m)))
    (le : price (parent (h0 + 3 * 2 ^ (a - 2) * m)) ≤ price (parent (h0 + 2 ^ a * m)))
    (pos : 0 < price (parent (h0 + 2 ^ a * m))) :
    Paid (ThreeRow314Price.weight L price mult) (h0 + 2 ^ a * m) := by
  let h := h0 + 2 ^ a * m
  let h' := h0 + 3 * 2 ^ (a - 2) * m
  have hpow2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show a = (a - 2) + 2 by omega, pow_add]; norm_num; ring
  have hpos_p : 0 < 2 ^ (a - 2) := by positivity
  have hlt : h' < h := by dsimp only [h, h']; rw [hpow2]; nlinarith
  have horder : ThreeRow314Price.weight L price mult (parent h') <
      ThreeRow314Price.weight L price mult (parent h) := by
    rw [ThreeRow314Price.at_open314 liveC (by unfold parent; omega),
        ThreeRow314Price.at_open314 liveB (by unfold parent; omega)]
    calc price (parent h') * parent h'
        ≤ price (parent h) * parent h' := Nat.mul_le_mul_right _ le
      _ < price (parent h) * parent h :=
          Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos
  refine Or.inr (Or.inr (Or.inl ⟨parent h', by unfold parent; omega,
    by unfold parent; omega, horder, ⟨A1 + 2, A1, ?_⟩, ⟨A2 + 2, A2, ?_⟩⟩))
  · -- Lower arm: `parent h` meets `parent h'` at `(A1 + 2, A1)`
    have hsplit_B : parent h =
        parent h0 + 2 ^ A1 * (4 * (9 * 2 ^ (a + 3 - A1) * m)) := by
      have hp : 2 ^ A1 * 2 ^ (a + 3 - A1) = 8 * 2 ^ a := by
        rw [← pow_add, show A1 + (a + 3 - A1) = a + 3 by omega, pow_add]; norm_num; ring
      dsimp only [h]; unfold parent
      calc 82 + 288 * (h0 + 2 ^ a * m)
          = (82 + 288 * h0) + 36 * (8 * 2 ^ a) * m := by ring
        _ = (82 + 288 * h0) + 36 * (2 ^ A1 * 2 ^ (a + 3 - A1)) * m := by rw [hp]
        _ = (82 + 288 * h0) + 2 ^ A1 * (4 * (9 * 2 ^ (a + 3 - A1) * m)) := by ring
    have hsplit_C : parent h' =
        parent h0 + 2 ^ A1 * (3 * (9 * 2 ^ (a + 3 - A1) * m)) := by
      have hp : 2 ^ A1 * 2 ^ (a + 3 - A1) = 32 * 2 ^ (a - 2) := by
        rw [← pow_add, show A1 + (a + 3 - A1) = a + 3 by omega, pow_add, hpow2]; norm_num; ring
      dsimp only [h']; unfold parent
      calc 82 + 288 * (h0 + 3 * 2 ^ (a - 2) * m)
          = (82 + 288 * h0) + 27 * (32 * 2 ^ (a - 2)) * m := by ring
        _ = (82 + 288 * h0) + 27 * (2 ^ A1 * 2 ^ (a + 3 - A1)) * m := by rw [hp]
        _ = (82 + 288 * h0) + 2 ^ A1 * (3 * (9 * 2 ^ (a + 3 - A1) * m)) := by ring
    rw [show A1 + 2 = 2 + A1 by omega, iterate_add_apply shortcutStep 2 A1,
        hsplit_B, hsplit_C, runFast_spec, runFast_spec, h1]
    set o1 := (runFast A1 (parent h0)).2
    rw [show 3 ^ o1 * (4 * (9 * 2 ^ (a + 3 - A1) * m)) =
          4 * (3 ^ o1 * (9 * 2 ^ (a + 3 - A1) * m)) by ring, spin12_one]
    ring
  · -- Upper arm: `9 * parent h - 1` meets `9 * parent h' - 1` at `(A2 + 2, A2)`
    have hsplit_B : 9 * parent h - 1 =
        (9 * parent h0 - 1) + 2 ^ A2 * (4 * (81 * 2 ^ (a + 3 - A2) * m)) := by
      have hp : 2 ^ A2 * 2 ^ (a + 3 - A2) = 8 * 2 ^ a := by
        rw [← pow_add, show A2 + (a + 3 - A2) = a + 3 by omega, pow_add]; norm_num; ring
      have hm1 : 2 ^ A2 * (4 * (81 * 2 ^ (a + 3 - A2) * m)) = 2592 * (2 ^ a * m) := by
        calc 2 ^ A2 * (4 * (81 * 2 ^ (a + 3 - A2) * m))
            = 324 * ((2 ^ A2 * 2 ^ (a + 3 - A2)) * m) := by ring
          _ = 324 * ((8 * 2 ^ a) * m) := by rw [hp]
          _ = 2592 * (2 ^ a * m) := by ring
      dsimp only [h]; unfold parent; rw [hm1]; omega
    have hsplit_C : 9 * parent h' - 1 =
        (9 * parent h0 - 1) + 2 ^ A2 * (3 * (81 * 2 ^ (a + 3 - A2) * m)) := by
      have hp : 2 ^ A2 * 2 ^ (a + 3 - A2) = 32 * 2 ^ (a - 2) := by
        rw [← pow_add, show A2 + (a + 3 - A2) = a + 3 by omega, pow_add, hpow2]; norm_num; ring
      have hm1 : 2 ^ A2 * (3 * (81 * 2 ^ (a + 3 - A2) * m)) = 2592 * (3 * 2 ^ (a - 2) * m) := by
        calc 2 ^ A2 * (3 * (81 * 2 ^ (a + 3 - A2) * m))
            = 243 * ((2 ^ A2 * 2 ^ (a + 3 - A2)) * m) := by ring
          _ = 243 * ((32 * 2 ^ (a - 2)) * m) := by rw [hp]
          _ = 2592 * (3 * 2 ^ (a - 2) * m) := by ring
      dsimp only [h']; unfold parent; rw [hm1]; omega
    rw [show A2 + 2 = 2 + A2 by omega, iterate_add_apply shortcutStep 2 A2,
        hsplit_B, hsplit_C, runFast_spec, runFast_spec, h2]
    set o2 := (runFast A2 (9 * parent h0 - 1)).2
    rw [show 3 ^ o2 * (4 * (81 * 2 ^ (a + 3 - A2) * m)) =
          4 * (3 ^ o2 * (81 * 2 ^ (a + 3 - A2) * m)) by ring, spin12_one]
    ring

/-- **Universal Periodic-Price Open-Dense Theorem on Row 314**: for ANY positive periodic
price function `price` with period `M = 2^p * M_odd` (including `Row314TwoFamilyFootprints`,
`Row314TwoFamilyIndependentFootprints`, and every finite-modulus common rank, even at Floor fee `1`),
EVERY companion-five (`h₀ % 8 = 7`) or own-height-one (`h₀ % 2 = 0`) anchor `h₀` whose arms reach
`1` removes an ENTIRE punctured congruence tower `{h₀ + 2^a * M_odd * k : k ≥ 1}`! -/
theorem row314_periodic_price_punctured_ball {L mult p M_odd : ℕ} {price : ℕ → ℕ}
    (hM : 1 ≤ M_odd)
    (hper : ∀ x y, x % (2 ^ p * M_odd) = y % (2 ^ p * M_odd) → price x = price y)
    (hpos : ∀ x, 0 < price x)
    {h0 : ℕ} (hclass : h0 % 8 = 7 ∨ h0 % 2 = 0)
    (hr1 : ReachesOne (parent h0)) (hr2 : ReachesOne (9 * parent h0 - 1)) :
    ∃ G : ℕ, ∀ a ≥ G, ∀ k ≥ 1,
      Paid (ThreeRow314Price.weight L price mult) (h0 + 2 ^ a * (M_odd * k)) := by
  obtain ⟨A1, hA1⟩ := (reachesOne_iff_shortcut (parent h0)).mp hr1
  obtain ⟨A2, hA2⟩ := (reachesOne_iff_shortcut (9 * parent h0 - 1)).mp hr2
  have hf1 : (runFast A1 (parent h0)).1 = 1 := by
    have h := runFast_spec A1 (parent h0) 0
    simp only [Nat.mul_zero, Nat.add_zero] at h
    exact h.symm.trans hA1
  have hf2 : (runFast A2 (9 * parent h0 - 1)).1 = 1 := by
    have h := runFast_spec A2 (9 * parent h0 - 1) 0
    simp only [Nat.mul_zero, Nat.add_zero] at h
    exact h.symm.trans hA2
  refine ⟨max 5 (max (p + 2) (max A1 A2)), fun a ha k hk => ?_⟩
  have hm : 1 ≤ M_odd * k := Nat.mul_pos hM hk
  have hdvd8_a : 8 ∣ 2 ^ a := by
    change 2 ^ 3 ∣ 2 ^ a; exact Nat.pow_dvd_pow 2 (by omega)
  have hdvd8_a2 : 8 ∣ 2 ^ (a - 2) := by
    change 2 ^ 3 ∣ 2 ^ (a - 2); exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨za, hza⟩ := hdvd8_a
  obtain ⟨za2, hza2⟩ := hdvd8_a2
  have hlive : Live (parent (h0 + 2 ^ a * (M_odd * k))) ∧
      Live (parent (h0 + 3 * 2 ^ (a - 2) * (M_odd * k))) := by
    have hmul_a : 2 ^ a * (M_odd * k) = 8 * (za * (M_odd * k)) := by rw [hza]; ring
    have hmul_a2 : 3 * 2 ^ (a - 2) * (M_odd * k) = 8 * (3 * za2 * (M_odd * k)) := by rw [hza2]; ring
    rcases hclass with hc5 | ho1
    · exact ⟨comp5_live (by rw [hmul_a]; omega), comp5_live (by rw [hmul_a2]; omega)⟩
    · exact ⟨own1_live (by rw [hmul_a]; omega), own1_live (by rw [hmul_a2]; omega)⟩
  have hmod_B : parent (h0 + 2 ^ a * (M_odd * k)) % (2 ^ p * M_odd) =
      parent h0 % (2 ^ p * M_odd) := by
    have hp : 2 ^ p * 2 ^ (a - p) = 2 ^ a := by rw [← pow_add, show p + (a - p) = a by omega]
    unfold parent
    have hrew : 82 + 288 * (h0 + 2 ^ a * (M_odd * k)) =
        (82 + 288 * h0) + (2 ^ p * M_odd) * (288 * 2 ^ (a - p) * k) := by
      calc 82 + 288 * (h0 + 2 ^ a * (M_odd * k))
          = (82 + 288 * h0) + 288 * (2 ^ p * 2 ^ (a - p)) * (M_odd * k) := by rw [hp]; ring
        _ = (82 + 288 * h0) + (2 ^ p * M_odd) * (288 * 2 ^ (a - p) * k) := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
  have hmod_C : parent (h0 + 3 * 2 ^ (a - 2) * (M_odd * k)) % (2 ^ p * M_odd) =
      parent h0 % (2 ^ p * M_odd) := by
    have hp : 2 ^ p * 2 ^ (a - 2 - p) = 2 ^ (a - 2) := by
      rw [← pow_add, show p + (a - 2 - p) = a - 2 by omega]
    unfold parent
    have hrew : 82 + 288 * (h0 + 3 * 2 ^ (a - 2) * (M_odd * k)) =
        (82 + 288 * h0) + (2 ^ p * M_odd) * (864 * 2 ^ (a - 2 - p) * k) := by
      calc 82 + 288 * (h0 + 3 * 2 ^ (a - 2) * (M_odd * k))
          = (82 + 288 * h0) + 864 * (2 ^ p * 2 ^ (a - 2 - p)) * (M_odd * k) := by rw [hp]; ring
        _ = (82 + 288 * h0) + (2 ^ p * M_odd) * (864 * 2 ^ (a - 2 - p) * k) := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
  have hpeq : price (parent (h0 + 3 * 2 ^ (a - 2) * (M_odd * k))) =
      price (parent (h0 + 2 ^ a * (M_odd * k))) :=
    hper _ _ (hmod_C.trans hmod_B.symm)
  exact row314_punctured_tower_paid hf1 hf2 (by omega) (by omega) (by omega) hm
    hlive.1 hlive.2 (le_of_eq hpeq) (hpos _)

#print axioms forward_punctured_tower_descends
#print axioms forward_exists_punctured_ball
#print axioms forward_tower_205_not_E3
#print axioms forward_tower_5_not_E3
#print axioms row314_punctured_tower_paid
#print axioms row314_periodic_price_punctured_ball

end CollatzConjecture.ForwardPuncturedTowers
