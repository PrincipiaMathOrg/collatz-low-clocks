import Collatz.Community.Ledger.CollatzSingleHeightReduction

/-! # Universal `{1, 2}`-cycle tower elimination on `244 + 576 * t`

Imports `CollatzSingleHeightReduction` and eliminates an infinite family of 2-adic tower
progressions directly from the sole remaining Collatz class `244 + 576 * t` at `grade 0`
(`weight L (244 + 576 * t) = 244 + 576 * t`), with **zero rank change**:

1. **Linear global weight upper bound** (`weight_le_mul`):
   `weight L c ≤ globalMultiplier L * c` for every `c : ℕ` (when `0 < L`).
2. **Elementary 2-gate tripling bridge** (`tripling_pow3_step`, `tripling_pow3_bridge`):
   for every `z : ℕ` with `9 ∣ z`, the two unrestricted gates `1 + 4 * z` and `1 + 8 * z`
   give `P (1 + 3 * z) ↔ P (2 + 9 * z) ↔ P (1 + 9 * z)`, chaining to
   `P (1 + 3 ^ x * w) ↔ P (1 + 3 ^ y * w)` for all `3 ≤ x, y`.
3. **`{1, 2}`-cycle spin & universal anchor tower theorem** (`anchor_tower_paid`,
   `exists_anchor_tower_threshold`, `exists_ball_in_tower`):
   for **every** positive anchor `a ≥ 1` whose lower and upper arms `a` and `81 * a - 55`
   both reach `1`, there exists `G` such that every `t` with `35 + 81 * t = a + 2 ^ g * w`
   (`g ≥ G, w ≥ 1`) is paid directly by `TriplingAgreementBelowWith (weight L) P (244 + 576 * t)`.
   Instantiated explicitly for `a = 1` (`26 → 1` in 8 steps, `tower_a1_paid`).
4. **Strictly shrunken reduction** (`open_steps_iff_off_towers`):
   `(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SingleHeightOffTowers L ReachesOne`.
-/

namespace CollatzConjecture.SingleHeightTowerElimination

open Function
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (weight grade_le SingleHeight)
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-! ## Section 1: Global linear bound on `CollatzSingleHeightReduction.weight L` -/

def baseMultiplier : ℕ :=
  (ThreeLowPairRank.step ThreeRow303Closed.budget *
    ThreeLowPairRank.step ThreeRow303Closed.budget) *
    cap * (TriplingNineStackedThree.weight 5 * 152)

def globalMultiplier (L : ℕ) : ℕ :=
  L ^ 40 * baseMultiplier

private theorem stacked_rank_le (c : ℕ) :
    TriplingNineStackedThree.rank c ≤ (TriplingNineStackedThree.weight 5 * 152) * c := by
  unfold TriplingNineStackedThree.rank
  split_ifs
  · have h1 := rank_cap c
    have h2 : TriplingNineStackedThree.weight (TriplingNineStackedThree.tier c) ≤
        TriplingNineStackedThree.weight 5 * 152 := by omega
    exact Nat.mul_le_mul_right c h2
  · rw [Nat.mul_assoc]

theorem weight_le_mul {L : ℕ} (lp : 0 < L) (c : ℕ) :
    weight L c ≤ globalMultiplier L * c := by
  have h1 : weight L c ≤ L ^ 40 * ThreeRow303Closed.weight c :=
    bound (fun b => L ^ CollatzSingleHeightReduction.grade b) (L ^ 40)
      (fun n => Nat.pow_le_pow_right lp (grade_le n)) c
  have h2 : ThreeRow303Closed.weight c ≤
      (ThreeLowPairRank.step ThreeRow303Closed.budget *
        ThreeLowPairRank.step ThreeRow303Closed.budget) * ThreeHeightSixRank.W c :=
    Nat.mul_le_mul_right _ (factor_bound ThreeRow303Closed.budget c)
  have h3 : ThreeHeightSixRank.W c ≤ cap * TriplingNineStackedThree.rank c := cap_bound c
  have h4 := stacked_rank_le c
  calc weight L c
      ≤ L ^ 40 * ThreeRow303Closed.weight c := h1
    _ ≤ L ^ 40 * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) * ThreeHeightSixRank.W c) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ L ^ 40 * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) * (cap * TriplingNineStackedThree.rank c)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ ≤ L ^ 40 * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) *
          (cap * ((TriplingNineStackedThree.weight 5 * 152) * c))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4))
    _ = globalMultiplier L * c := by
        unfold globalMultiplier baseMultiplier
        ring

theorem live_h3 (t : ℕ) : ThreeRow224Price.Live (244 + 576 * t) :=
  ThreeRow224Price.live_of_cheap (Or.inl ⟨by omega, by omega⟩) (Or.inl (by omega))

theorem grade_h3 (t : ℕ) : CollatzSingleHeightReduction.grade (244 + 576 * t) = 0 := by
  unfold CollatzSingleHeightReduction.grade
  split_ifs <;> omega

theorem weight_h3 (L t : ℕ) : weight L (244 + 576 * t) = 244 + 576 * t := by
  rw [weight, ThreeRow224Price.at_live (live_h3 t), grade_h3 t, pow_zero, one_mul]

/-! ## Section 2: Elementary shortcut steps, `{1, 2}`-cycle spin, and 2-gate tripling bridge -/

private theorem step_even (n : ℕ) : shortcutStep (2 * n) = n := by
  unfold shortcutStep
  split_ifs with h
  · omega
  · exact absurd ⟨n, by ring⟩ h

private theorem step_odd (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  unfold shortcutStep
  split_ifs with h
  · rcases h with ⟨k, hk⟩
    omega
  · omega

private theorem inv_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
      rw [iterate_succ_apply]
      exact (inv n).trans (inv_iterate inv k (shortcutStep n))

theorem h3_arms {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (244 + 576 * t) ↔ (P (35 + 81 * t) ↔ P (2780 + 6561 * t)) := by
  have hl : shortcutStep^[6] (244 + 576 * t) = 35 + 81 * t := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 244 + 576 * t = 2 * (122 + 288 * t) by ring, step_even,
        show 122 + 288 * t = 2 * (61 + 144 * t) by ring, step_even,
        show 61 + 144 * t = 2 * (30 + 72 * t) + 1 by ring, step_odd,
        show 3 * (30 + 72 * t) + 2 = 2 * (46 + 108 * t) by ring, step_even,
        show 46 + 108 * t = 2 * (23 + 54 * t) by ring, step_even,
        show 23 + 54 * t = 2 * (11 + 27 * t) + 1 by ring, step_odd]
    ring
  have hr : shortcutStep^[6] (9 * (244 + 576 * t) - 1) = 2780 + 6561 * t := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 9 * (244 + 576 * t) - 1 = 2 * (1097 + 2592 * t) + 1 by omega, step_odd,
        show 3 * (1097 + 2592 * t) + 2 = 2 * (1646 + 3888 * t) + 1 by ring, step_odd,
        show 3 * (1646 + 3888 * t) + 2 = 2 * (2470 + 5832 * t) by ring, step_even,
        show 2470 + 5832 * t = 2 * (1235 + 2916 * t) by ring, step_even,
        show 1235 + 2916 * t = 2 * (617 + 1458 * t) + 1 by ring, step_odd,
        show 3 * (617 + 1458 * t) + 2 = 2 * (926 + 2187 * t) + 1 by ring, step_odd]
    ring
  have h1 := inv_iterate inv 6 (244 + 576 * t)
  have h2 := inv_iterate inv 6 (9 * (244 + 576 * t) - 1)
  rw [hl] at h1
  rw [hr] at h2
  exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩

theorem tripling_one_to_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (hg : Q P (1 + 4 * z)) : P (1 + 3 * z) ↔ P (2 + 9 * z) := by
  have hl : shortcutStep^[2] (1 + 4 * z) = 1 + 3 * z := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 1 + 4 * z = 2 * (2 * z) + 1 by ring, step_odd,
        show 3 * (2 * z) + 2 = 2 * (1 + 3 * z) by ring, step_even]
  have hr : shortcutStep^[2] (9 * (1 + 4 * z) - 1) = 2 + 9 * z := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 9 * (1 + 4 * z) - 1 = 2 * (4 + 18 * z) by omega, step_even,
        show 4 + 18 * z = 2 * (2 + 9 * z) by ring, step_even]
  have h1 := inv_iterate inv 2 (1 + 4 * z)
  have h2 := inv_iterate inv 2 (9 * (1 + 4 * z) - 1)
  rw [hl] at h1
  rw [hr] at h2
  exact h1.symm.trans (hg.trans h2)

theorem tripling_two_to_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (hg : Q P (1 + 8 * z)) : P (2 + 9 * z) ↔ P (1 + 9 * z) := by
  have hl : shortcutStep^[3] (1 + 8 * z) = 2 + 9 * z := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 1 + 8 * z = 2 * (4 * z) + 1 by ring, step_odd,
        show 3 * (4 * z) + 2 = 2 * (1 + 6 * z) by ring, step_even,
        show 1 + 6 * z = 2 * (3 * z) + 1 by ring, step_odd]
    ring
  have hr : shortcutStep^[3] (9 * (1 + 8 * z) - 1) = 1 + 9 * z := by
    simp only [iterate_succ_apply, iterate_zero_apply]
    rw [show 9 * (1 + 8 * z) - 1 = 2 * (4 + 36 * z) by omega, step_even,
        show 4 + 36 * z = 2 * (2 + 18 * z) by ring, step_even,
        show 2 + 18 * z = 2 * (1 + 9 * z) by ring, step_even]
  have h1 := inv_iterate inv 3 (1 + 8 * z)
  have h2 := inv_iterate inv 3 (9 * (1 + 8 * z) - 1)
  rw [hl] at h1
  rw [hr] at h2
  exact h1.symm.trans (hg.trans h2)

theorem tripling_pow3_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (hg1 : Q P (1 + 4 * z)) (hg2 : Q P (1 + 8 * z)) : P (1 + 3 * z) ↔ P (1 + 9 * z) :=
  (tripling_one_to_two inv z hg1).trans (tripling_two_to_one inv z hg2)

private theorem nine_dvd_three_pow {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  rw [show (9 : ℕ) = 3 ^ 2 by decide]
  exact Nat.pow_dvd_pow 3 hk

private theorem mod_nine_one_of_pow {k c w : ℕ} (hk : 2 ≤ k) :
    (1 + c * (3 ^ k * w)) % 9 = 1 := by
  obtain ⟨u, hu⟩ := nine_dvd_three_pow hk
  rw [hu, show 1 + c * (9 * u * w) = 1 + 9 * (c * u * w) by ring]
  omega

theorem tripling_pow3_up {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b w : ℕ}
    (below : TriplingAgreementBelowWith W P b) {x : ℕ} (hx : 3 ≤ x) :
    ∀ d : ℕ,
      (∀ k, x - 1 ≤ k → k < x - 1 + d →
        W (1 + 4 * (3 ^ k * w)) < W b ∧ W (1 + 8 * (3 ^ k * w)) < W b) →
      (P (1 + 3 ^ x * w) ↔ P (1 + 3 ^ (x + d) * w))
  | 0, _ => Iff.rfl
  | d + 1, hpay => by
      have ih := tripling_pow3_up inv below hx d (fun k hlo hhi => hpay k hlo (by omega))
      let k := x - 1 + d
      have hk2 : 2 ≤ k := by omega
      have hgate := hpay k (by omega) (by omega)
      have hq1 : Q P (1 + 4 * (3 ^ k * w)) :=
        below _ (by omega) (mod_nine_one_of_pow hk2) hgate.1
      have hq2 : Q P (1 + 8 * (3 ^ k * w)) :=
        below _ (by omega) (mod_nine_one_of_pow hk2) hgate.2
      have hstep := tripling_pow3_step inv (3 ^ k * w) hq1 hq2
      have he1 : 3 * (3 ^ k * w) = 3 ^ (x + d) * w := by
        rw [show x + d = k + 1 by omega, pow_succ]
        ring
      have he2 : 9 * (3 ^ k * w) = 3 ^ (x + (d + 1)) * w := by
        rw [show x + (d + 1) = k + 2 by omega, pow_add]
        ring
      rw [he1, he2] at hstep
      exact ih.trans hstep

theorem tripling_pow3_bridge {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b w x y M : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hxM : x ≤ M) (hyM : y ≤ M)
    (hpay : ∀ k, 2 ≤ k → k + 1 < M →
      W (1 + 4 * (3 ^ k * w)) < W b ∧ W (1 + 8 * (3 ^ k * w)) < W b) :
    P (1 + 3 ^ x * w) ↔ P (1 + 3 ^ y * w) := by
  by_cases hxy : x ≤ y
  · have h := tripling_pow3_up inv below hx (y - x) (fun k hlo hhi => hpay k (by omega) (by omega))
    simpa only [show x + (y - x) = y by omega] using h
  · have h := tripling_pow3_up inv below hy (x - y) (fun k hlo hhi => hpay k (by omega) (by omega))
    simpa only [show y + (x - y) = x by omega] using h.symm

theorem spin12_even : ∀ (g m : ℕ), shortcutStep^[2 * g] (1 + 4 ^ g * m) = 1 + 3 ^ g * m
  | 0, m => by simp
  | g + 1, m => by
      rw [show 2 * (g + 1) = 2 * g + 2 by ring, iterate_add_apply]
      have h2 : shortcutStep^[2] (1 + 4 ^ (g + 1) * m) = 1 + 4 ^ g * (3 * m) := by
        simp only [iterate_succ_apply, iterate_zero_apply]
        rw [show 1 + 4 ^ (g + 1) * m = 2 * (2 * (4 ^ g * m)) + 1 by rw [pow_succ]; ring,
            step_odd,
            show 3 * (2 * (4 ^ g * m)) + 2 = 2 * (1 + 4 ^ g * (3 * m)) by ring,
            step_even]
      rw [h2, spin12_even g (3 * m), pow_succ]
      ring

theorem spin12_odd (g m : ℕ) :
    shortcutStep^[2 * g + 1] (1 + 2 * 4 ^ g * m) = 2 + 3 ^ (g + 1) * m := by
  rw [iterate_succ_apply',
      show 1 + 2 * 4 ^ g * m = 1 + 4 ^ g * (2 * m) by ring,
      spin12_even g (2 * m),
      show 1 + 3 ^ g * (2 * m) = 2 * (3 ^ g * m) + 1 by ring,
      step_odd, pow_succ]
  ring

theorem shortcut_add_pow_exists :
    ∀ (A a : ℕ), ∃ o : ℕ, o ≤ A ∧
      ∀ m : ℕ, shortcutStep^[A] (a + 2 ^ A * m) = shortcutStep^[A] a + 3 ^ o * m
  | 0, a => ⟨0, le_rfl, fun m => by simp⟩
  | A + 1, a => by
      rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
      · obtain ⟨o, ho, ih⟩ := shortcut_add_pow_exists A q
        refine ⟨o, by omega, fun m => ?_⟩
        rw [iterate_succ_apply, iterate_succ_apply,
            show 2 * q + 2 ^ (A + 1) * m = 2 * (q + 2 ^ A * m) by rw [pow_succ]; ring,
            step_even, step_even]
        exact ih m
      · obtain ⟨o, ho, ih⟩ := shortcut_add_pow_exists A (3 * q + 2)
        refine ⟨o + 1, by omega, fun m => ?_⟩
        rw [iterate_succ_apply, iterate_succ_apply,
            show 2 * q + 1 + 2 ^ (A + 1) * m = 2 * (q + 2 ^ A * m) + 1 by rw [pow_succ]; ring,
            step_odd, step_odd,
            show 3 * (q + 2 ^ A * m) + 2 = (3 * q + 2) + 2 ^ A * (3 * m) by ring,
            ih (3 * m), pow_succ]
        ring

/-! ## Section 3: Explicit `a = 1` tower & universal positive-anchor tower theorem -/

theorem shortcut_26_add (m : ℕ) : shortcutStep^[8] (26 + 256 * m) = 1 + 9 * m := by
  simp only [iterate_succ_apply, iterate_zero_apply]
  rw [show 26 + 256 * m = 2 * (13 + 128 * m) by ring, step_even,
      show 13 + 128 * m = 2 * (6 + 64 * m) + 1 by ring, step_odd,
      show 3 * (6 + 64 * m) + 2 = 2 * (10 + 96 * m) by ring, step_even,
      show 10 + 96 * m = 2 * (5 + 48 * m) by ring, step_even,
      show 5 + 48 * m = 2 * (2 + 24 * m) + 1 by ring, step_odd,
      show 3 * (2 + 24 * m) + 2 = 2 * (4 + 36 * m) by ring, step_even,
      show 4 + 36 * m = 2 * (2 + 18 * m) by ring, step_even,
      show 2 + 18 * m = 2 * (1 + 9 * m) by ring, step_even]

theorem shortcut_26 : shortcutStep^[8] 26 = 1 := by
  simpa using shortcut_26_add 0

/-- Explicit `a = 1` tower on `244 + 576 * t`: paid by just 4 gates (`k = g + 3, g + 4`)
directly at `grade 0` whenever `globalMultiplier L * (9 * 3 ^ (g + 4)) < 7 * 4 ^ (g + 4)`. -/
theorem tower_a1_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L g w t : ℕ} (lp : 0 < L) (hw : 1 ≤ w)
    (hgap : globalMultiplier L * (9 * 3 ^ (g + 4)) < 7 * 4 ^ (g + 4))
    (heq : 35 + 81 * t = 1 + 4 ^ (g + 4) * w)
    (below : TriplingAgreementBelowWith (weight L) P (244 + 576 * t)) :
    Q P (244 + 576 * t) := by
  apply (h3_arms inv t).mpr
  have hl : P (35 + 81 * t) ↔ P (1 + 3 ^ (g + 4) * w) := by
    rw [heq]
    have h := inv_iterate inv (2 * (g + 4)) (1 + 4 ^ (g + 4) * w)
    rwa [spin12_even] at h
  have hr_eq : 2780 + 6561 * t = 26 + 256 * (81 * 4 ^ g * w) := by
    have h4 : 4 ^ (g + 4) * w = 256 * (4 ^ g * w) := by
      rw [pow_add, show (4 : ℕ) ^ 4 = 256 by decide]
      ring
    have h81 : 2780 + 6561 * t = 81 * (35 + 81 * t) - 55 := by omega
    rw [h81, heq, h4, show 256 * (81 * 4 ^ g * w) = 81 * (256 * (4 ^ g * w)) by ring]
    omega
  have hr : P (2780 + 6561 * t) ↔ P (1 + 3 ^ (g + 6) * w) := by
    rw [hr_eq]
    have h1 := inv_iterate inv 8 (26 + 256 * (81 * 4 ^ g * w))
    rw [shortcut_26_add] at h1
    have h2 := inv_iterate inv (2 * g) (1 + 4 ^ g * (729 * w))
    rw [spin12_even] at h2
    rw [show 1 + 9 * (81 * 4 ^ g * w) = 1 + 4 ^ g * (729 * w) by ring] at h1
    rw [show 1 + 3 ^ g * (729 * w) = 1 + 3 ^ (g + 6) * w by
      rw [pow_add, show (3 : ℕ) ^ 6 = 729 by decide]; ring] at h2
    exact h1.trans h2
  have hcheap : ∀ c : ℕ, c ≤ 9 * (3 ^ (g + 4) * w) → weight L c < weight L (244 + 576 * t) := by
    intro c hc
    calc weight L c
        ≤ globalMultiplier L * c := weight_le_mul lp c
      _ ≤ globalMultiplier L * (9 * (3 ^ (g + 4) * w)) := Nat.mul_le_mul_left _ hc
      _ = (globalMultiplier L * (9 * 3 ^ (g + 4))) * w := by ring
      _ < (7 * 4 ^ (g + 4)) * w := Nat.mul_lt_mul_of_pos_right hgap (by omega)
      _ = 7 * (4 ^ (g + 4) * w) := by ring
      _ < 244 + 576 * t := by omega
      _ = weight L (244 + 576 * t) := (weight_h3 L t).symm
  have hbridge : P (1 + 3 ^ (g + 4) * w) ↔ P (1 + 3 ^ (g + 6) * w) := by
    apply tripling_pow3_bridge inv below (by omega) (by omega) (M := g + 6) (by omega) le_rfl
    intro k _ hlt
    have hk : k ≤ g + 4 := by omega
    have hpow : 3 ^ k ≤ 3 ^ (g + 4) := Nat.pow_le_pow_right (by decide) hk
    have h1 : 1 ≤ 3 ^ (g + 4) * w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hmul : 3 ^ k * w ≤ 3 ^ (g + 4) * w := Nat.mul_le_mul_right w hpow
    exact ⟨hcheap _ (by omega), hcheap _ (by omega)⟩
  exact hl.trans (hbridge.trans hr.symm)

private theorem spin_to_pow3 {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b w d s : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hd : 6 ≤ d)
    (hgate : ∀ k, 2 ≤ k → k < d / 2 + s + 1 → W (1 + 8 * (3 ^ k * w)) < W b) :
    ∃ e : ℕ, 3 ≤ e ∧ e ≤ d / 2 + s + 1 ∧
      (P (1 + 2 ^ d * (3 ^ s * w)) ↔ P (1 + 3 ^ e * w)) := by
  let q := d / 2
  by_cases hev : d % 2 = 0
  · refine ⟨q + s, by omega, by omega, ?_⟩
    have h2 : 2 ^ d = 4 ^ q := by
      rw [show d = 2 * q by omega, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    rw [h2]
    have h := inv_iterate inv (2 * q) (1 + 4 ^ q * (3 ^ s * w))
    rw [spin12_even, show 3 ^ q * (3 ^ s * w) = 3 ^ (q + s) * w by rw [pow_add]; ring] at h
    exact h
  · refine ⟨q + s + 1, by omega, by omega, ?_⟩
    have h2 : 2 ^ d = 2 * 4 ^ q := by
      rw [show d = 2 * q + 1 by omega, pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      ring
    rw [h2]
    have h := inv_iterate inv (2 * q + 1) (1 + 2 * 4 ^ q * (3 ^ s * w))
    rw [spin12_odd,
        show 3 ^ (q + 1) * (3 ^ s * w) = 3 ^ (q + s + 1) * w by
          rw [show q + s + 1 = (q + 1) + s by omega, pow_add]; ring] at h
    let k := q + s - 1
    have hk2 : 2 ≤ k := by omega
    have hqgate : Q P (1 + 8 * (3 ^ k * w)) :=
      below _ (by omega) (mod_nine_one_of_pow hk2) (hgate k hk2 (by omega))
    have hstep := tripling_two_to_one inv (3 ^ k * w) hqgate
    have he : 9 * (3 ^ k * w) = 3 ^ (q + s + 1) * w := by
      rw [show q + s + 1 = k + 2 by omega, pow_add]
      ring
    rw [he] at hstep
    exact h.trans hstep

/-- `t` lies in the `{1, 2}`-cycle tower of a positive anchor `a` whose lower and upper arms
both reach `1` in `A1` and `A2` shortcut steps respectively, at depth `g` large enough that
every 2-gate tripling bridge is strictly cheaper than `244 + 576 * t` under `weight L`. -/
def InAnchorTower (L t : ℕ) : Prop :=
  ∃ a A1 A2 g w : ℕ,
    1 ≤ a ∧ 1 ≤ w ∧
    shortcutStep^[A1] a = 1 ∧
    shortcutStep^[A2] (81 * a - 55) = 1 ∧
    max A1 A2 + 6 ≤ g ∧
    globalMultiplier L * (9 * 3 ^ (g / 2 + max A1 (A2 + 4) + 1)) < 7 * 2 ^ g ∧
    35 + 81 * t = a + 2 ^ g * w

theorem anchor_tower_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L t : ℕ} (lp : 0 < L) (ht : InAnchorTower L t)
    (below : TriplingAgreementBelowWith (weight L) P (244 + 576 * t)) :
    Q P (244 + 576 * t) := by
  rcases ht with ⟨a, A1, A2, g, w, ha, hw, hA1, hA2, hg, hgap, heq⟩
  apply (h3_arms inv t).mpr
  let M := g / 2 + max A1 (A2 + 4) + 1
  have hcheap : ∀ c : ℕ, c ≤ 9 * (3 ^ M * w) → weight L c < weight L (244 + 576 * t) := by
    intro c hc
    calc weight L c
        ≤ globalMultiplier L * c := weight_le_mul lp c
      _ ≤ globalMultiplier L * (9 * (3 ^ M * w)) := Nat.mul_le_mul_left _ hc
      _ = (globalMultiplier L * (9 * 3 ^ M)) * w := by ring
      _ < (7 * 2 ^ g) * w := Nat.mul_lt_mul_of_pos_right hgap (by omega)
      _ = 7 * (2 ^ g * w) := by ring
      _ < 244 + 576 * t := by omega
      _ = weight L (244 + 576 * t) := (weight_h3 L t).symm
  have hpay : ∀ k, 2 ≤ k → k < M →
      weight L (1 + 4 * (3 ^ k * w)) < weight L (244 + 576 * t) ∧
      weight L (1 + 8 * (3 ^ k * w)) < weight L (244 + 576 * t) := by
    intro k _ hlt
    have hpow : 3 ^ k ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 3 ^ M * w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hmul : 3 ^ k * w ≤ 3 ^ M * w := Nat.mul_le_mul_right w hpow
    exact ⟨hcheap _ (by omega), hcheap _ (by omega)⟩
  obtain ⟨o1, ho1, hstep1⟩ := shortcut_add_pow_exists A1 a
  obtain ⟨o2, ho2, hstep2⟩ := shortcut_add_pow_exists A2 (81 * a - 55)
  have hl1 : P (35 + 81 * t) ↔ P (1 + 2 ^ (g - A1) * (3 ^ o1 * w)) := by
    have hsplit : 35 + 81 * t = a + 2 ^ A1 * (2 ^ (g - A1) * w) := by
      rw [heq, ← Nat.mul_assoc, ← pow_add, show A1 + (g - A1) = g by omega]
    rw [hsplit]
    have h := inv_iterate inv A1 (a + 2 ^ A1 * (2 ^ (g - A1) * w))
    rw [hstep1, hA1] at h
    simpa only [show 3 ^ o1 * (2 ^ (g - A1) * w) = 2 ^ (g - A1) * (3 ^ o1 * w) by ring] using h
  obtain ⟨e1, he1lo, he1hi, hl2⟩ := spin_to_pow3 inv below (d := g - A1) (s := o1) (w := w)
    (by omega) (fun k hk hlt => (hpay k hk (by omega)).2)
  have hr_eq : 2780 + 6561 * t = (81 * a - 55) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) := by
    have hmul : 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) = 81 * (2 ^ g * w) := by
      rw [← Nat.mul_assoc, ← pow_add, show A2 + (g - A2) = g by omega]
      ring
    have h81 : 2780 + 6561 * t = 81 * (35 + 81 * t) - 55 := by omega
    rw [h81, heq, hmul]
    omega
  have hr1 : P (2780 + 6561 * t) ↔ P (1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w)) := by
    rw [hr_eq]
    have h := inv_iterate inv A2 ((81 * a - 55) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)))
    rw [hstep2, hA2] at h
    have hexp : 3 ^ o2 * (2 ^ (g - A2) * (81 * w)) = 2 ^ (g - A2) * (3 ^ (o2 + 4) * w) := by
      rw [pow_add, show (3 : ℕ) ^ 4 = 81 by decide]
      ring
    rwa [hexp] at h
  obtain ⟨e2, he2lo, he2hi, hr2⟩ := spin_to_pow3 inv below (d := g - A2) (s := o2 + 4) (w := w)
    (by omega) (fun k hk hlt => (hpay k hk (by omega)).2)
  have hbridge : P (1 + 3 ^ e1 * w) ↔ P (1 + 3 ^ e2 * w) :=
    tripling_pow3_bridge inv below he1lo he2lo (M := M) (by omega) (by omega)
      (fun k hk hlt => hpay k hk (by omega))
  exact (hl1.trans hl2).trans (hbridge.trans (hr1.trans hr2).symm)

/-! ## Section 4: Every verified anchor generates an explicit infinite 2-adic tower -/

private theorem pow_two_mul_pow_three_le_pow_four :
    ∀ k : ℕ, 2 ^ k * 3 ^ (3 * k) ≤ 4 ^ (3 * k)
  | 0 => by simp
  | k + 1 => by
      have ih := pow_two_mul_pow_three_le_pow_four k
      calc 2 ^ (k + 1) * 3 ^ (3 * (k + 1))
          = 54 * (2 ^ k * 3 ^ (3 * k)) := by
              rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_succ, pow_add]; ring
        _ ≤ 64 * 4 ^ (3 * k) := Nat.mul_le_mul (by decide) ih
        _ = 4 ^ (3 * (k + 1)) := by
              rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]; ring

private theorem lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [pow_succ]
      omega

theorem exists_three_four_dominance (C : ℕ) :
    ∃ H : ℕ, ∀ h ≥ H, C * 3 ^ h < 4 ^ h := by
  refine ⟨3 * C, fun h hh => ?_⟩
  let r := h - 3 * C
  have hsplit : h = 3 * C + r := by omega
  have hpos : 0 < 3 ^ (3 * C) * 3 ^ r :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc C * 3 ^ h
      = C * (3 ^ (3 * C) * 3 ^ r) := by rw [hsplit, pow_add]
    _ < 2 ^ C * (3 ^ (3 * C) * 3 ^ r) := Nat.mul_lt_mul_of_pos_right (lt_two_pow C) hpos
    _ = (2 ^ C * 3 ^ (3 * C)) * 3 ^ r := by ring
    _ ≤ 4 ^ (3 * C) * 3 ^ r := Nat.mul_le_mul_right _ (pow_two_mul_pow_three_le_pow_four C)
    _ ≤ 4 ^ (3 * C) * 4 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)
    _ = 4 ^ h := by rw [← pow_add, ← hsplit]

/-- **Universal positive-anchor tower theorem**: for EVERY positive anchor `a ≥ 1` whose
lower arm `a` and upper arm `81 * a - 55` both reach `1`, there exists `G` such that EVERY
index `t` with `35 + 81 * t = a + 2 ^ g * w` (`g ≥ G, w ≥ 1`) lies in `InAnchorTower L t`. -/
theorem exists_anchor_tower_threshold (L a : ℕ) (ha : 1 ≤ a)
    (h1 : ReachesOne a) (h2 : ReachesOne (81 * a - 55)) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ w t : ℕ, 1 ≤ w → 35 + 81 * t = a + 2 ^ g * w → InAnchorTower L t := by
  obtain ⟨A1, hA1⟩ := (reachesOne_iff_shortcut a).mp h1
  obtain ⟨A2, hA2⟩ := (reachesOne_iff_shortcut (81 * a - 55)).mp h2
  let B := max A1 (A2 + 4) + 1
  obtain ⟨H, hH⟩ := exists_three_four_dominance (globalMultiplier L * 9 * 3 ^ B)
  refine ⟨max (max A1 A2 + 6) (2 * H), fun g hg w t hw heq => ?_⟩
  refine ⟨a, A1, A2, g, w, ha, hw, hA1, hA2, by omega, ?_, heq⟩
  have hdom : (globalMultiplier L * 9 * 3 ^ B) * 3 ^ (g / 2) < 4 ^ (g / 2) :=
    hH (g / 2) (by omega)
  have hpow : 4 ^ (g / 2) ≤ 2 ^ g := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc globalMultiplier L * (9 * 3 ^ (g / 2 + max A1 (A2 + 4) + 1))
      = (globalMultiplier L * 9 * 3 ^ B) * 3 ^ (g / 2) := by
          dsimp [B]
          rw [show g / 2 + max A1 (A2 + 4) + 1 = (max A1 (A2 + 4) + 1) + g / 2 by omega, pow_add]
          ring
    _ < 4 ^ (g / 2) := hdom
    _ ≤ 2 ^ g := hpow
    _ ≤ 7 * 2 ^ g := by omega

/-- **Unconditional `a = 1` tower witness**: `InAnchorTower L` unconditionally contains the
full 2-adic tower `35 + 81 * t = 1 + 2 ^ g * w` for all sufficiently large `g` and `w ≥ 1`. -/
theorem exists_a1_tower_in_anchor (L : ℕ) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ w t : ℕ, 1 ≤ w → 35 + 81 * t = 1 + 2 ^ g * w → InAnchorTower L t :=
  exists_anchor_tower_threshold L 1 le_rfl
    ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)
    ((reachesOne_iff_shortcut 26).mpr ⟨8, shortcut_26⟩)

/-- **2-adic open-ball elimination around every verified index `t₀`**: whenever both arms
`35 + 81 * t₀` and `2780 + 6561 * t₀` reach `1`, the entire punctured 2-adic ball
`{t₀ + 2 ^ g * u | g ≥ G, u ≥ 1}` lies inside `InAnchorTower L`. -/
theorem exists_ball_in_tower (L t₀ : ℕ)
    (h1 : ReachesOne (35 + 81 * t₀)) (h2 : ReachesOne (2780 + 6561 * t₀)) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ u : ℕ, 1 ≤ u → InAnchorTower L (t₀ + 2 ^ g * u) := by
  have h2' : ReachesOne (81 * (35 + 81 * t₀) - 55) := by
    simpa only [show 81 * (35 + 81 * t₀) - 55 = 2780 + 6561 * t₀ by omega] using h2
  obtain ⟨G, hG⟩ := exists_anchor_tower_threshold L (35 + 81 * t₀) (by omega) h1 h2'
  refine ⟨G, fun g hg u hu => hG g hg (81 * u) (t₀ + 2 ^ g * u) (by omega) ?_⟩
  ring

/-! ## Section 5: Strictly shrunken Collatz equivalence off `InAnchorTower` -/

/-- Remaining single-height obligation on `244 + 576 * t` outside `InAnchorTower L`. -/
def SingleHeightOffTowers (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, ¬InAnchorTower L t →
    TriplingAgreementBelowWith (weight L) P (244 + 576 * t) → Q P (244 + 576 * t)

theorem residue_agreement_iff_off_towers {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ SingleHeightOffTowers L P := by
  rw [CollatzSingleHeightReduction.residue_agreement_iff_single_height inv big]
  constructor
  · intro h t _ below
    exact h t below
  · intro h t below
    by_cases ht : InAnchorTower L t
    · exact anchor_tower_paid inv (by omega) ht below
    · exact h t ht below

theorem collatz_iff_off_towers {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ SingleHeightOffTowers L ReachesOne := by
  rw [CollatzSingleHeightReduction.collatz_iff_single_height big]
  constructor
  · intro h t _ below
    exact h t below
  · intro h t below
    by_cases ht : InAnchorTower L t
    · exact anchor_tower_paid invariant (by omega) ht below
    · exact h t ht below

theorem open_steps_iff_off_towers {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SingleHeightOffTowers L ReachesOne :=
  ⟨fun h => (collatz_iff_off_towers big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_off_towers big).mpr h)⟩

#print axioms weight_le_mul
#print axioms tripling_pow3_step
#print axioms tripling_pow3_bridge
#print axioms tower_a1_paid
#print axioms anchor_tower_paid
#print axioms exists_anchor_tower_threshold
#print axioms exists_ball_in_tower
#print axioms residue_agreement_iff_off_towers
#print axioms collatz_iff_off_towers
#print axioms open_steps_iff_off_towers

end CollatzConjecture.SingleHeightTowerElimination
