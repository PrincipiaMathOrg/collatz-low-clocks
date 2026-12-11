import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.Row314CompFiveTwinAutomaton

/-! # Parametric Variable-Clock Strict-Descent Transfers on Odd `u ∈ ForwardFreeHalving.E2`

Establishes the first parametric variable-clock strict-descent families `u → v` (`0 < v < u`)
directly on **odd** `u` in `ForwardFreeHalving.E2` (`3 ∤ u`, `¬ FreeHalf u`, non-merging at
offset 4), using the 2-state recursive twin automaton (`TwinPlus2Merges` ↔ `TwinMinus1Merges`)
from `Row314CompFiveTwinAutomaton`.

Main results:
1. `OddTwinDescends u`: existence of a strictly smaller `0 < v < u` whose lower arms
   `4*u - 1`, `4*v - 1` meet AND whose upper arms `64*u - 1`, `64*v - 1` meet.
2. `E3 u := ForwardFreeHalving.E2 u ∧ ¬ OddTwinDescends u`, with
   `forward_iff_on_E3` and `collatz_iff_forward_on_E3` proved by strong induction on `u`:
   `(∀ n, 0 < n → ReachesOne n) ↔ ∀ u, E3 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1)`.
3. **8 infinite variable-clock odd-`u` strict-descent families** (every single one having
   odd-slope `3^6`, `3^7`, or `3^8`, so every `a : ℕ` or `(b, a)` yields a full residue class,
   and 2/3 of every residue class has `3 ∤ u`):
   - `u = 93 + 4096 * s → v = 35 + 1536 * s` (`LO(4,1)`, `UP=inv3Y+2(18,15)`)
   - `u = 977 + 4096 * s → v = 733 + 3072 * s` (`LO(6,4)`, `UP=inv3Y+2(18,16)`)
   - `u = 2141 + 4096 * s → v = 803 + 1536 * s` (`LO(4,1)`, `UP=3Y-1(18,15)`)
   - `u = 3025 + 4096 * s → v = 2269 + 3072 * s` (`LO(6,4)`, `UP=3Y-1(18,16)`)
   - `u = 611 + 4096 * s → v = 145 + 972 * s` (`UP(12,2)`, `LO=3Y+2(14,4)`)
   - `u = 2245 + 4096 * s → v = 2131 + 3888 * s` (`UP(16,8)`, `LO=inv3Y-1(14,6)`)
   - `u = 2659 + 4096 * s → v = 631 + 972 * s` (`UP(12,2)`, `LO=inv3Y-1(14,4)`)
   - `u = 3881 + 4096 * s → v = 307 + 324 * s` (`UP(12,2)`, `LO=inv3Y-1(14,4)`)
4. `E3_strict_subset_E2`: kernel-verified strict inclusion `E3 ⊊ E2` witnessed by `u = 611`
   (which is odd, coprime to 3, has opposite arrival parities 32 vs 71 so never merges at
   offset 4, yet descends to `v = 145` via `e611`).
-/

namespace CollatzConjecture.ForwardOddTwinDescent

open Function
open DirectedFourTowerGap (Forward)
open ForwardFreeHalving (E2 FreeHalf)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   exists_plus2_residue exists_minus1_residue)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

/-- Strict-descent transfer on `Forward`: `0 < v < u` with both lower and upper arms meeting. -/
def OddTwinDescends (u : ℕ) : Prop :=
  ∃ v, 0 < v ∧ v < u ∧
    (∃ i j, shortcutStep^[i] (4 * u - 1) = shortcutStep^[j] (4 * v - 1)) ∧
    (∃ k l, shortcutStep^[k] (64 * u - 1) = shortcutStep^[l] (64 * v - 1))

theorem rule_iff_of_descends {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {u v : ℕ}
    (hlo : ∃ i j, shortcutStep^[i] (4 * u - 1) = shortcutStep^[j] (4 * v - 1))
    (hhi : ∃ k l, shortcutStep^[k] (64 * u - 1) = shortcutStep^[l] (64 * v - 1)) :
    (P (4 * u - 1) → P (64 * u - 1)) ↔ (P (4 * v - 1) → P (64 * v - 1)) := by
  obtain ⟨i, j, hij⟩ := hlo
  obtain ⟨k, l, hkl⟩ := hhi
  have lo : P (4 * u - 1) ↔ P (4 * v - 1) := by
    calc P (4 * u - 1) ↔ P (shortcutStep^[i] (4 * u - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[j] (4 * v - 1)) := by rw [hij]
      _ ↔ P (4 * v - 1) := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have hi : P (64 * u - 1) ↔ P (64 * v - 1) := by
    calc P (64 * u - 1) ↔ P (shortcutStep^[k] (64 * u - 1)) :=
          OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[l] (64 * v - 1)) := by rw [hkl]
      _ ↔ P (64 * v - 1) := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  rw [lo, hi]

/-- Strictly smaller residual source set: `E2` minus `OddTwinDescends`. -/
def E3 (u : ℕ) : Prop := E2 u ∧ ¬ OddTwinDescends u

/-- **`Forward` only needs the sources in `E3`.** -/
theorem forward_iff_on_E3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Forward P ↔ ∀ u, E3 u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hE h
    exact fwd u hE.1.1.1 h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu h
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        exact (ForwardThreeTransfer.three_iff inv q (by omega)).mpr (ih (2 * q) (by omega) (by omega)) h
      · by_cases hmt : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
        · obtain ⟨t, ht⟩ := hmt
          exact (ForwardOnE.merge_iff inv u t ht).mp h
        · by_cases hf : FreeHalf u
          · obtain ⟨a, m, hm, ham, rfl⟩ := hf
            have hv : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by norm_num) a) (by omega)
            exact (ForwardFreeHalving.rule_iff_half inv hm ham).mpr (ih (2 ^ a * m) (by omega) hv) h
          · by_cases hd : OddTwinDescends u
            · obtain ⟨v, hv0, hvu, hlo, hhi⟩ := hd
              exact (rule_iff_of_descends inv hlo hhi).mpr (ih v hvu hv0) h
            · have hnot : ∀ t, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1) :=
                fun t ht => hmt ⟨t, ht⟩
              exact rule u ⟨⟨⟨hu, h3, hnot⟩, hf⟩, hd⟩ h

/-- **Collatz ⇔ the directed rule for `ReachesOne` on `E3`.** -/
theorem collatz_iff_forward_on_E3 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E3 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
      forward_iff_on_E3 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-! ## Section 1: 8 Infinite Variable-Clock Odd-`u` Strict-Descent Families -/

private theorem mk_meet_plus2 {A B Y kA kB : ℕ}
    (hA : shortcutStep^[kA] A = 3 * Y + 2) (hB : shortcutStep^[kB] B = Y)
    (hm : TwinPlus2Merges Y) : ∃ i j, shortcutStep^[i] A = shortcutStep^[j] B := by
  obtain ⟨k, hk⟩ := twinPlus2_eq hm
  exact ⟨k + kA, k + kB, by
    rw [iterate_add_apply shortcutStep k kA, iterate_add_apply shortcutStep k kB, hA, hB, hk]⟩

private theorem mk_meet_inv_plus2 {A B Y kA kB : ℕ}
    (hA : shortcutStep^[kA] A = Y) (hB : shortcutStep^[kB] B = 3 * Y + 2)
    (hm : TwinPlus2Merges Y) : ∃ i j, shortcutStep^[i] A = shortcutStep^[j] B := by
  obtain ⟨k, hk⟩ := twinPlus2_eq hm
  exact ⟨k + kA, k + kB, by
    rw [iterate_add_apply shortcutStep k kA, iterate_add_apply shortcutStep k kB, hA, hB, hk.symm]⟩

private theorem mk_meet_minus1 {A B Y kA kB : ℕ}
    (hA : shortcutStep^[kA] A = 3 * Y - 1) (hB : shortcutStep^[kB] B = Y)
    (hm : TwinMinus1Merges Y) : ∃ i j, shortcutStep^[i] A = shortcutStep^[j] B := by
  obtain ⟨k, hk⟩ := twinMinus1_eq hm
  exact ⟨k + kA, k + kB, by
    rw [iterate_add_apply shortcutStep k kA, iterate_add_apply shortcutStep k kB, hA, hB, hk]⟩

private theorem mk_meet_inv_minus1 {A B Y kA kB : ℕ}
    (hA : shortcutStep^[kA] A = Y) (hB : shortcutStep^[kB] B = 3 * Y - 1)
    (hm : TwinMinus1Merges Y) : ∃ i j, shortcutStep^[i] A = shortcutStep^[j] B := by
  obtain ⟨k, hk⟩ := twinMinus1_eq hm
  exact ⟨k + kA, k + kB, by
    rw [iterate_add_apply shortcutStep k kA, iterate_add_apply shortcutStep k kB, hA, hB, hk.symm]⟩

-- ### Family 1: `u = 93 + 4096 * s → v = 35 + 1536 * s` (`LO(4,1)`, `UP=inv3Y+2(18,15)`)

theorem e93_descends (s : ℕ) (hm : TwinPlus2Merges (149 + 6561 * s)) :
    OddTwinDescends (93 + 4096 * s) := by
  refine ⟨35 + 1536 * s, by omega, by omega, ⟨4, 1, ?_⟩, ?_⟩
  · let a : TriplingLowerAffineForm := ⟨371, 16384⟩
    let b : TriplingLowerAffineForm := ⟨139, 6144⟩
    rw [show 4 * (93 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 4 * (35 + 1536 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 4) (j := 1) (by decide +kernel) s
  · have hA : shortcutStep^[18] (64 * (93 + 4096 * s) - 1) = 149 + 6561 * s := by
      let a : TriplingLowerAffineForm := ⟨5951, 262144⟩
      let y : TriplingLowerAffineForm := ⟨149, 6561⟩
      rw [show 64 * (93 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 149 + 6561 * s = y.value s from rfl]
      exact joinEq (i := 18) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[15] (64 * (35 + 1536 * s) - 1) = 3 * (149 + 6561 * s) + 2 := by
      let b : TriplingLowerAffineForm := ⟨2239, 98304⟩
      let y3 : TriplingLowerAffineForm := ⟨449, 19683⟩
      rw [show 64 * (35 + 1536 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3 * (149 + 6561 * s) + 2 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 15) (j := 0) (by decide +kernel) s
    exact mk_meet_inv_plus2 hA hB hm

theorem e93_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → OddTwinDescends (93 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 149) (d := 6561) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; e93_descends s (TwinPlus2Merges.stop hu h3)⟩

-- ### Family 2: `u = 977 + 4096 * s → v = 733 + 3072 * s` (`LO(6,4)`, `UP=inv3Y+2(18,16)`)

theorem e977_descends (s : ℕ) (hm : TwinPlus2Merges (1565 + 6561 * s)) :
    OddTwinDescends (977 + 4096 * s) := by
  refine ⟨733 + 3072 * s, by omega, by omega, ⟨6, 4, ?_⟩, ?_⟩
  · let a : TriplingLowerAffineForm := ⟨3907, 16384⟩
    let b : TriplingLowerAffineForm := ⟨2931, 12288⟩
    rw [show 4 * (977 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 4 * (733 + 3072 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 6) (j := 4) (by decide +kernel) s
  · have hA : shortcutStep^[18] (64 * (977 + 4096 * s) - 1) = 1565 + 6561 * s := by
      let a : TriplingLowerAffineForm := ⟨62527, 262144⟩
      let y : TriplingLowerAffineForm := ⟨1565, 6561⟩
      rw [show 64 * (977 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 1565 + 6561 * s = y.value s from rfl]
      exact joinEq (i := 18) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[16] (64 * (733 + 3072 * s) - 1) = 3 * (1565 + 6561 * s) + 2 := by
      let b : TriplingLowerAffineForm := ⟨46911, 196608⟩
      let y3 : TriplingLowerAffineForm := ⟨4697, 19683⟩
      rw [show 64 * (733 + 3072 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3 * (1565 + 6561 * s) + 2 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 16) (j := 0) (by decide +kernel) s
    exact mk_meet_inv_plus2 hA hB hm

theorem e977_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → OddTwinDescends (977 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 1565) (d := 6561) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; e977_descends s (TwinPlus2Merges.stop hu h3)⟩

-- ### Family 3: `u = 2141 + 4096 * s → v = 803 + 1536 * s` (`LO(4,1)`, `UP=3Y-1(18,15)`)

theorem e2141_descends (s : ℕ) (hm : TwinMinus1Merges (3430 + 6561 * s)) :
    OddTwinDescends (2141 + 4096 * s) := by
  refine ⟨803 + 1536 * s, by omega, by omega, ⟨4, 1, ?_⟩, ?_⟩
  · let a : TriplingLowerAffineForm := ⟨8563, 16384⟩
    let b : TriplingLowerAffineForm := ⟨3211, 6144⟩
    rw [show 4 * (2141 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 4 * (803 + 1536 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 4) (j := 1) (by decide +kernel) s
  · have hA : shortcutStep^[18] (64 * (2141 + 4096 * s) - 1) = 3 * (3430 + 6561 * s) - 1 := by
      let a : TriplingLowerAffineForm := ⟨137023, 262144⟩
      let y3 : TriplingLowerAffineForm := ⟨10289, 19683⟩
      rw [show 64 * (2141 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 3 * (3430 + 6561 * s) - 1 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 18) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[15] (64 * (803 + 1536 * s) - 1) = 3430 + 6561 * s := by
      let b : TriplingLowerAffineForm := ⟨51391, 98304⟩
      let y : TriplingLowerAffineForm := ⟨3430, 6561⟩
      rw [show 64 * (803 + 1536 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3430 + 6561 * s = y.value s from rfl]
      exact joinEq (i := 15) (j := 0) (by decide +kernel) s
    exact mk_meet_minus1 hA hB hm

theorem e2141_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      OddTwinDescends (2141 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 3430) (d := 6561) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    e2141_descends s (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))⟩

-- ### Family 4: `u = 3025 + 4096 * s → v = 2269 + 3072 * s` (`LO(6,4)`, `UP=3Y-1(18,16)`)

theorem e3025_descends (s : ℕ) (hm : TwinMinus1Merges (4846 + 6561 * s)) :
    OddTwinDescends (3025 + 4096 * s) := by
  refine ⟨2269 + 3072 * s, by omega, by omega, ⟨6, 4, ?_⟩, ?_⟩
  · let a : TriplingLowerAffineForm := ⟨12099, 16384⟩
    let b : TriplingLowerAffineForm := ⟨9075, 12288⟩
    rw [show 4 * (3025 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 4 * (2269 + 3072 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 6) (j := 4) (by decide +kernel) s
  · have hA : shortcutStep^[18] (64 * (3025 + 4096 * s) - 1) = 3 * (4846 + 6561 * s) - 1 := by
      let a : TriplingLowerAffineForm := ⟨193599, 262144⟩
      let y3 : TriplingLowerAffineForm := ⟨14537, 19683⟩
      rw [show 64 * (3025 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 3 * (4846 + 6561 * s) - 1 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 18) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[16] (64 * (2269 + 3072 * s) - 1) = 4846 + 6561 * s := by
      let b : TriplingLowerAffineForm := ⟨145215, 196608⟩
      let y : TriplingLowerAffineForm := ⟨4846, 6561⟩
      rw [show 64 * (2269 + 3072 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 4846 + 6561 * s = y.value s from rfl]
      exact joinEq (i := 16) (j := 0) (by decide +kernel) s
    exact mk_meet_minus1 hA hB hm

theorem e3025_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      OddTwinDescends (3025 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 4846) (d := 6561) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    e3025_descends s (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))⟩

-- ### Family 5: `u = 611 + 4096 * s → v = 145 + 972 * s` (`UP(12,2)`, `LO=3Y+2(14,4)`)

theorem e611_descends (s : ℕ) (hm : TwinPlus2Merges (326 + 2187 * s)) :
    OddTwinDescends (611 + 4096 * s) := by
  refine ⟨145 + 972 * s, by omega, by omega, ?_, ⟨12, 2, ?_⟩⟩
  · have hA : shortcutStep^[14] (4 * (611 + 4096 * s) - 1) = 3 * (326 + 2187 * s) + 2 := by
      let a : TriplingLowerAffineForm := ⟨2443, 16384⟩
      let y3 : TriplingLowerAffineForm := ⟨980, 6561⟩
      rw [show 4 * (611 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 3 * (326 + 2187 * s) + 2 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 14) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[4] (4 * (145 + 972 * s) - 1) = 326 + 2187 * s := by
      let b : TriplingLowerAffineForm := ⟨579, 3888⟩
      let y : TriplingLowerAffineForm := ⟨326, 2187⟩
      rw [show 4 * (145 + 972 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 326 + 2187 * s = y.value s from rfl]
      exact joinEq (i := 4) (j := 0) (by decide +kernel) s
    exact mk_meet_plus2 hA hB hm
  · let a : TriplingLowerAffineForm := ⟨39103, 262144⟩
    let b : TriplingLowerAffineForm := ⟨9279, 62208⟩
    rw [show 64 * (611 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 64 * (145 + 972 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 12) (j := 2) (by decide +kernel) s

theorem e611_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → OddTwinDescends (611 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 326) (d := 2187) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; e611_descends s (TwinPlus2Merges.stop hu h3)⟩

-- ### Family 6: `u = 2245 + 4096 * s → v = 2131 + 3888 * s` (`UP(16,8)`, `LO=inv3Y-1(14,6)`)

theorem e2245_descends (s : ℕ) (hm : TwinMinus1Merges (1199 + 2187 * s)) :
    OddTwinDescends (2245 + 4096 * s) := by
  refine ⟨2131 + 3888 * s, by omega, by omega, ?_, ⟨16, 8, ?_⟩⟩
  · have hA : shortcutStep^[14] (4 * (2245 + 4096 * s) - 1) = 1199 + 2187 * s := by
      let a : TriplingLowerAffineForm := ⟨8979, 16384⟩
      let y : TriplingLowerAffineForm := ⟨1199, 2187⟩
      rw [show 4 * (2245 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 1199 + 2187 * s = y.value s from rfl]
      exact joinEq (i := 14) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[6] (4 * (2131 + 3888 * s) - 1) = 3 * (1199 + 2187 * s) - 1 := by
      let b : TriplingLowerAffineForm := ⟨8523, 15552⟩
      let y3 : TriplingLowerAffineForm := ⟨3596, 6561⟩
      rw [show 4 * (2131 + 3888 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3 * (1199 + 2187 * s) - 1 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 6) (j := 0) (by decide +kernel) s
    exact mk_meet_inv_minus1 hA hB hm
  · let a : TriplingLowerAffineForm := ⟨143679, 262144⟩
    let b : TriplingLowerAffineForm := ⟨136383, 248832⟩
    rw [show 64 * (2245 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 64 * (2131 + 3888 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 16) (j := 8) (by decide +kernel) s

theorem e2245_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      OddTwinDescends (2245 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 1199) (d := 2187) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    e2245_descends s (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))⟩

-- ### Family 7: `u = 2659 + 4096 * s → v = 631 + 972 * s` (`UP(12,2)`, `LO=inv3Y-1(14,4)`)

theorem e2659_descends (s : ℕ) (hm : TwinMinus1Merges (1420 + 2187 * s)) :
    OddTwinDescends (2659 + 4096 * s) := by
  refine ⟨631 + 972 * s, by omega, by omega, ?_, ⟨12, 2, ?_⟩⟩
  · have hA : shortcutStep^[14] (4 * (2659 + 4096 * s) - 1) = 1420 + 2187 * s := by
      let a : TriplingLowerAffineForm := ⟨10635, 16384⟩
      let y : TriplingLowerAffineForm := ⟨1420, 2187⟩
      rw [show 4 * (2659 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 1420 + 2187 * s = y.value s from rfl]
      exact joinEq (i := 14) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[4] (4 * (631 + 972 * s) - 1) = 3 * (1420 + 2187 * s) - 1 := by
      let b : TriplingLowerAffineForm := ⟨2523, 3888⟩
      let y3 : TriplingLowerAffineForm := ⟨4259, 6561⟩
      rw [show 4 * (631 + 972 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3 * (1420 + 2187 * s) - 1 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 4) (j := 0) (by decide +kernel) s
    exact mk_meet_inv_minus1 hA hB hm
  · let a : TriplingLowerAffineForm := ⟨170175, 262144⟩
    let b : TriplingLowerAffineForm := ⟨40383, 62208⟩
    rw [show 64 * (2659 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 64 * (631 + 972 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 12) (j := 2) (by decide +kernel) s

theorem e2659_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      OddTwinDescends (2659 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 1420) (d := 2187) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    e2659_descends s (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))⟩

-- ### Family 8: `u = 3881 + 4096 * s → v = 307 + 324 * s` (`UP(12,2)`, `LO=inv3Y-1(14,4)`)

theorem e3881_descends (s : ℕ) (hm : TwinMinus1Merges (691 + 729 * s)) :
    OddTwinDescends (3881 + 4096 * s) := by
  refine ⟨307 + 324 * s, by omega, by omega, ?_, ⟨12, 2, ?_⟩⟩
  · have hA : shortcutStep^[14] (4 * (3881 + 4096 * s) - 1) = 691 + 729 * s := by
      let a : TriplingLowerAffineForm := ⟨15523, 16384⟩
      let y : TriplingLowerAffineForm := ⟨691, 729⟩
      rw [show 4 * (3881 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
          show 691 + 729 * s = y.value s from rfl]
      exact joinEq (i := 14) (j := 0) (by decide +kernel) s
    have hB : shortcutStep^[4] (4 * (307 + 324 * s) - 1) = 3 * (691 + 729 * s) - 1 := by
      let b : TriplingLowerAffineForm := ⟨1227, 1296⟩
      let y3 : TriplingLowerAffineForm := ⟨2072, 2187⟩
      rw [show 4 * (307 + 324 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega,
          show 3 * (691 + 729 * s) - 1 = y3.value s by dsimp [y3, TriplingLowerAffineForm.value]; omega]
      exact joinEq (i := 4) (j := 0) (by decide +kernel) s
    exact mk_meet_inv_minus1 hA hB hm
  · let a : TriplingLowerAffineForm := ⟨248383, 262144⟩
    let b : TriplingLowerAffineForm := ⟨19647, 20736⟩
    rw [show 64 * (3881 + 4096 * s) - 1 = a.value s by dsimp [a, TriplingLowerAffineForm.value]; omega,
        show 64 * (307 + 324 * s) - 1 = b.value s by dsimp [b, TriplingLowerAffineForm.value]; omega]
    exact joinEq (i := 12) (j := 2) (by decide +kernel) s

theorem e3881_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      OddTwinDescends (3881 + 4096 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 691) (d := 729) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    e3881_descends s (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))⟩

/-! ## Section 2: Kernel-Verified Strict Inclusion `E3 ⊊ E2` (`u = 611`) -/

private theorem cycle12 : ∀ k : ℕ, shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2
  | 0 => by simp
  | k + 1 => by
      rw [iterate_succ_apply', cycle12 k]
      by_cases h : k % 2 = 0
      · have h1 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [h, h1, ↓reduceIte]; decide
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp only [h, h1, ↓reduceIte]; decide

private theorem witness_611_not_merged :
    ∀ t : ℕ, shortcutStep^[t + 2] (4 * 611 - 1) ≠ shortcutStep^[t + 6] (64 * 611 - 1) := by
  have hlo : shortcutStep^[32] (4 * 611 - 1) = 1 := by decide +kernel
  have hhi : shortcutStep^[71] (64 * 611 - 1) = 1 := by decide +kernel
  have hfin : (List.range 65).all
      (fun t => decide (shortcutStep^[t + 2] (4 * 611 - 1) ≠ shortcutStep^[t + 6] (64 * 611 - 1))) = true := by
    decide +kernel
  intro t
  by_cases ht : t < 65
  · exact of_decide_eq_true (List.all_eq_true.mp hfin t (List.mem_range.mpr ht))
  · have h1 : shortcutStep^[t + 2] (4 * 611 - 1) = shortcutStep^[t - 30] 1 := by
      rw [show t + 2 = (t - 30) + 32 by omega, iterate_add_apply, hlo]
    have h2 : shortcutStep^[t + 6] (64 * 611 - 1) = shortcutStep^[t - 65] 1 := by
      rw [show t + 6 = (t - 65) + 71 by omega, iterate_add_apply, hhi]
    rw [h1, h2, cycle12, cycle12]
    by_cases hp : (t - 30) % 2 = 0
    · have hp2 : ¬ (t - 65) % 2 = 0 := by omega
      simp only [hp, hp2, ↓reduceIte]; decide
    · have hp2 : (t - 65) % 2 = 0 := by omega
      simp only [hp, hp2, ↓reduceIte]; decide

/-- Concrete proof that `E3` is a **strict** subset of `ForwardFreeHalving.E2`: `u = 611 ∈ E2 \ E3`. -/
theorem E3_strict_subset_E2 : ∃ u, E2 u ∧ ¬ E3 u := by
  refine ⟨611, ⟨⟨by omega, by omega, witness_611_not_merged⟩, ?_⟩, fun h => h.2 ?_⟩
  · rintro ⟨a, m, _, _, heq⟩; omega
  · exact e611_descends 0 (TwinPlus2Merges.stop (a := 0) (u := 327) (by decide) (by decide))

#print axioms forward_iff_on_E3
#print axioms collatz_iff_forward_on_E3
#print axioms e93_residue
#print axioms e977_residue
#print axioms e2141_residue
#print axioms e3025_residue
#print axioms e611_residue
#print axioms e2245_residue
#print axioms e2659_residue
#print axioms e3881_residue
#print axioms E3_strict_subset_E2

end CollatzConjecture.ForwardOddTwinDescent
