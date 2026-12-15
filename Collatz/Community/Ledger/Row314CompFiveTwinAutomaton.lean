import Collatz.Community.Ledger.Row314CompFiveVariableClock

/-! # 2-State Recursive Twin Automaton & 8 New Variable-Clock Companion-Five Families

Extends `Row314CompFiveVariableClock` in two directions targeting the companion-five Keep
callback (`h = 7 + 8 * v`, `parent h = 82 + 288 * h = 2098 + 2304 * v`) of
`Row314TwoFamilyFootprints` / `Row314TwoFamilyIndependentFootprints`:

1. **Universal 2-state recursive twin automaton (`TwinPlus2Merges` ↔ `TwinMinus1Merges`)**:
   - `twin_minus1`: `T^(2b)(1 + 4^b * m) = 1 + 3^b * m` and
     `T^(2b)(3*(1 + 4^b * m) - 1) = 3*(1 + 3^b * m) - 1`.
   - `twin_minus1_flip`: at `z = 4j + 3`, `(3z - 1, z)` flips in 2 steps to `(3j + 2, 3*(3j + 2) + 2)`.
   - `twin_plus2_exit`: at `y = 16r + 8`, `(3y + 2, y)` exits in 4 steps to `(3*(3r + 2) - 1, 3r + 2)`.
   - Together with `Row314CompFiveVariableClock.twin` and `merge`, this gives an arbitrary-depth
     recursive variable-clock automaton (`twinPlus2_meets`, `twinMinus1_meets`) plus explicit
     residue-class existence theorems (`exists_plus2_residue`, `exists_plus2_residue_half`,
     `exists_minus1_residue`, `exists_plus2_stage2_residue`).
   - In particular, `f679_stage2_residue` proves a **3D infinite `(a1, b, a2)` family** on
     `h = 679 + 2048 * s` strictly inside the uncovered `(3^a1 * u1) % 4 = 1` half of
     `Row314CompFiveVariableClock`.

2. **8 new physically smaller companion-five-to-companion-five variable-clock families**
   (all `h ≡ 7 mod 8`, all `Live314` via `comp5_guard`, all `C < B` by factors `2.81×` to `25.28×`,
   discharging `Row314CommonRank.Paid (ThreeRow314Price.weight L price mult)` whenever
   `price C ≤ price B`, including Floor fee `1`):
   - `h = 1703 + 16384 * s` → `c_h = 359 + 3456 * s` (`3Y + 2`, odd slope `3^13`, 4.74× smaller)
   - `h = 8583 + 16384 * s` → `c_h = 3055 + 5832 * s` (`inv3Y + 2`, half-odd slope, 2.81× smaller)
   - `h = 9895 + 16384 * s` → `c_h = 2087 + 3456 * s` (`inv3Y - 1`, odd slope `3^13`, 4.74× smaller)
   - `h = 12927 + 16384 * s` → `c_h = 511 + 648 * s` (`3Y - 1`, 25.28× smaller)
   - `h = 1479 + 32768 * s` → `c_h = 263 + 5832 * s` (`inv3Y + 2`, half-odd slope, 5.62× smaller)
   - `h = 12127 + 32768 * s` → `c_h = 959 + 2592 * s` (`inv3Y - 1`, odd slope `3^12`, 12.64× smaller)
   - `h = 28511 + 32768 * s` → `c_h = 2255 + 2592 * s` (`3Y + 2`, odd slope `3^12`, 12.64× smaller)
   - `h = 23639 + 32768 * s` → `c_h = 4207 + 5832 * s` (`inv3Y - 1`, 100% flip to `3w+2`, 5.62× smaller)
-/

namespace CollatzConjecture.Row314CompFiveTwinAutomaton

open Function
open Row314CommonRank (parent Guard Paid)
open Row314SmallerTransfers (Meets Descends)
open ThreeRow224Price (Live)
open Row314CompFiveVariableClock (twin merge)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem pow3_odd : ∀ k : ℕ, (3 ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by
      have ih := pow3_odd k
      rw [pow_succ]; omega

/-! ## Section 1: Universal 2-State Recursive Twin Automaton (`3Y + 2 ↔ 3Y - 1`) -/

/-- The `3x - 1` twin loop: `2 * b` steps preserve `(3x - 1, x)` along `x = 1 + 4^b * m`. -/
theorem twin_minus1 : ∀ (b m : ℕ),
    shortcutStep^[2 * b] (1 + 4 ^ b * m) = 1 + 3 ^ b * m ∧
    shortcutStep^[2 * b] (3 * (1 + 4 ^ b * m) - 1) = 3 * (1 + 3 ^ b * m) - 1
  | 0, m => by simp
  | b + 1, m => by
      obtain ⟨ih1, ih2⟩ := twin_minus1 b (3 * m)
      have h1 : shortcutStep^[2] (1 + 4 ^ (b + 1) * m) = 1 + 4 ^ b * (3 * m) := by
        show shortcutStep (shortcutStep (1 + 4 ^ (b + 1) * m)) = 1 + 4 ^ b * (3 * m)
        rw [show 4 ^ (b + 1) * m = 4 * (4 ^ b * m) by rw [pow_succ]; ring,
            show 4 ^ b * (3 * m) = 3 * (4 ^ b * m) by ring]
        generalize 4 ^ b * m = x
        have s1 : shortcutStep (1 + 4 * x) = 2 + 6 * x := by rw [step_odd (by omega)]; omega
        rw [s1, step_even (by omega)]; omega
      have h2 : shortcutStep^[2] (3 * (1 + 4 ^ (b + 1) * m) - 1) =
          3 * (1 + 4 ^ b * (3 * m)) - 1 := by
        show shortcutStep (shortcutStep (3 * (1 + 4 ^ (b + 1) * m) - 1)) =
          3 * (1 + 4 ^ b * (3 * m)) - 1
        rw [show 4 ^ (b + 1) * m = 4 * (4 ^ b * m) by rw [pow_succ]; ring,
            show 4 ^ b * (3 * m) = 3 * (4 ^ b * m) by ring]
        generalize 4 ^ b * m = x
        have s1 : shortcutStep (3 * (1 + 4 * x) - 1) = 1 + 6 * x := by
          rw [step_even (by omega)]; omega
        rw [s1, step_odd (by omega)]; omega
      have h3 : 3 ^ b * (3 * m) = 3 ^ (b + 1) * m := by rw [pow_succ]; ring
      constructor
      · rw [show 2 * (b + 1) = 2 * b + 2 by omega, iterate_add_apply, h1, ih1, h3]
      · rw [show 2 * (b + 1) = 2 * b + 2 by omega, iterate_add_apply, h2, ih2, h3]

/-- Two-step flip from `(3z - 1, z)` at `z = 4j + 3` into `(3j + 2, 3*(3j + 2) + 2)`. -/
theorem twin_minus1_flip (j : ℕ) :
    shortcutStep^[2] (3 * (4 * j + 3) - 1) = 3 * j + 2 ∧
    shortcutStep^[2] (4 * j + 3) = 3 * (3 * j + 2) + 2 := by
  constructor
  · show shortcutStep (shortcutStep (3 * (4 * j + 3) - 1)) = 3 * j + 2
    have s1 : shortcutStep (3 * (4 * j + 3) - 1) = 6 * j + 4 := by
      rw [step_even (by omega)]; omega
    rw [s1, step_even (by omega)]; omega
  · show shortcutStep (shortcutStep (4 * j + 3)) = 3 * (3 * j + 2) + 2
    have s1 : shortcutStep (4 * j + 3) = 6 * j + 5 := by
      rw [step_odd (by omega)]; omega
    rw [s1, step_odd (by omega)]; omega

/-- Four-step exit from `(3y + 2, y)` at `y = 16r + 8` into `(3*(3r + 2) - 1, 3r + 2)`. -/
theorem twin_plus2_exit (r : ℕ) :
    shortcutStep^[4] (3 * (16 * r + 8) + 2) = 3 * (3 * r + 2) - 1 ∧
    shortcutStep^[4] (16 * r + 8) = 3 * r + 2 := by
  constructor
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (3 * (16 * r + 8) + 2)))) =
      3 * (3 * r + 2) - 1
    have s1 : shortcutStep (3 * (16 * r + 8) + 2) = 24 * r + 13 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (24 * r + 13) = 36 * r + 20 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (36 * r + 20) = 18 * r + 10 := by
      rw [step_even (by omega)]; omega
    rw [s1, s2, s3, step_even (by omega)]; omega
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * r + 8)))) = 3 * r + 2
    have s1 : shortcutStep (16 * r + 8) = 8 * r + 4 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (8 * r + 4) = 4 * r + 2 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (4 * r + 2) = 2 * r + 1 := by
      rw [step_even (by omega)]; omega
    rw [s1, s2, s3, step_odd (by omega)]; omega

theorem twin_plus2_merge {Y a u : ℕ} (hu : Y + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3) :
    shortcutStep^[a + 2] (3 * Y + 2) = shortcutStep^[a + 2] Y := by
  have u0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | hp
    · rw [mul_zero] at hu; omega
    · exact hp
  obtain ⟨t1, t2⟩ := twin a u u0
  have hY : Y = 2 ^ a * u - 1 := by omega
  have hx : (3 ^ a * u - 1) % 4 = 2 := by omega
  rw [show a + 2 = 2 + a by omega, iterate_add_apply, iterate_add_apply, hY, t1, t2]
  exact merge hx

theorem twin_minus1_merge {Y b m j a u : ℕ}
    (hm : Y = 1 + 4 ^ b * m) (hj : 1 + 3 ^ b * m = 4 * j + 3)
    (hu : (3 * j + 2) + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3) :
    shortcutStep^[2 * b + a + 4] (3 * Y - 1) = shortcutStep^[2 * b + a + 4] Y := by
  obtain ⟨t1, t2⟩ := twin_minus1 b m
  obtain ⟨f1, f2⟩ := twin_minus1_flip j
  have hL : shortcutStep^[2 * b + 2] (3 * Y - 1) = 3 * j + 2 := by
    rw [show 2 * b + 2 = 2 + 2 * b by omega, iterate_add_apply, hm, t2, hj, f1]
  have hR : shortcutStep^[2 * b + 2] Y = 3 * (3 * j + 2) + 2 := by
    rw [show 2 * b + 2 = 2 + 2 * b by omega, iterate_add_apply, hm, t1, hj, f2]
  rw [show 2 * b + a + 4 = (a + 2) + (2 * b + 2) by omega,
      iterate_add_apply shortcutStep (a + 2) (2 * b + 2),
      iterate_add_apply shortcutStep (a + 2) (2 * b + 2), hL, hR]
  exact (twin_plus2_merge hu h3).symm

theorem twin_plus2_merge2 {Y a1 u1 r b m j a2 u2 : ℕ}
    (hu1 : Y + 1 = 2 ^ a1 * u1) (hr : 3 ^ a1 * u1 - 1 = 16 * r + 8)
    (hm : 3 * r + 2 = 1 + 4 ^ b * m) (hj : 1 + 3 ^ b * m = 4 * j + 3)
    (hu2 : (3 * j + 2) + 1 = 2 ^ a2 * u2) (h3 : (3 ^ a2 * u2) % 4 = 3) :
    shortcutStep^[a1 + 2 * b + a2 + 8] (3 * Y + 2) =
      shortcutStep^[a1 + 2 * b + a2 + 8] Y := by
  have u0 : 0 < u1 := by
    rcases Nat.eq_zero_or_pos u1 with rfl | hp
    · rw [mul_zero] at hu1; omega
    · exact hp
  obtain ⟨t1, t2⟩ := twin a1 u1 u0
  obtain ⟨e1, e2⟩ := twin_plus2_exit r
  have hY : Y = 2 ^ a1 * u1 - 1 := by omega
  have hL : shortcutStep^[a1 + 4] (3 * Y + 2) = 3 * (3 * r + 2) - 1 := by
    rw [show a1 + 4 = 4 + a1 by omega, iterate_add_apply, hY, t2, hr, e1]
  have hR : shortcutStep^[a1 + 4] Y = 3 * r + 2 := by
    rw [show a1 + 4 = 4 + a1 by omega, iterate_add_apply, hY, t1, hr, e2]
  rw [show a1 + 2 * b + a2 + 8 = (2 * b + a2 + 4) + (a1 + 4) by omega,
      iterate_add_apply shortcutStep (2 * b + a2 + 4) (a1 + 4),
      iterate_add_apply shortcutStep (2 * b + a2 + 4) (a1 + 4), hL, hR]
  exact twin_minus1_merge hm hj hu2 h3

/- Arbitrary-depth recursive 2-state twin automaton (`3Y + 2 ↔ 3Y - 1`). -/
mutual
  inductive TwinPlus2Merges : ℕ → Prop
    | stop {Y a u : ℕ} (hu : Y + 1 = 2 ^ a * u) (h3 : (3 ^ a * u) % 4 = 3) :
        TwinPlus2Merges Y
    | toMinus1 {Y a u r : ℕ} (hu : Y + 1 = 2 ^ a * u) (hr : 3 ^ a * u - 1 = 16 * r + 8)
        (next : TwinMinus1Merges (3 * r + 2)) : TwinPlus2Merges Y

  inductive TwinMinus1Merges : ℕ → Prop
    | toPlus2 {Y b m j : ℕ} (hm : Y = 1 + 4 ^ b * m) (hj : 1 + 3 ^ b * m = 4 * j + 3)
        (next : TwinPlus2Merges (3 * j + 2)) : TwinMinus1Merges Y
end

mutual
  theorem twinPlus2_eq : ∀ {Y}, TwinPlus2Merges Y →
      ∃ k, shortcutStep^[k] (3 * Y + 2) = shortcutStep^[k] Y
    | _, .stop hu h3 => ⟨_, twin_plus2_merge hu h3⟩
    | _, .toMinus1 (Y := Y) (a := a) (u := u) (r := r) hu hr next => by
        obtain ⟨k, hk⟩ := twinMinus1_eq next
        have u0 : 0 < u := by
          rcases Nat.eq_zero_or_pos u with rfl | hp
          · rw [mul_zero] at hu; omega
          · exact hp
        obtain ⟨t1, t2⟩ := twin a u u0
        obtain ⟨e1, e2⟩ := twin_plus2_exit r
        have hY : Y = 2 ^ a * u - 1 := by omega
        have hL : shortcutStep^[a + 4] (3 * Y + 2) = 3 * (3 * r + 2) - 1 := by
          rw [show a + 4 = 4 + a by omega, iterate_add_apply, hY, t2, hr, e1]
        have hR : shortcutStep^[a + 4] Y = 3 * r + 2 := by
          rw [show a + 4 = 4 + a by omega, iterate_add_apply, hY, t1, hr, e2]
        refine ⟨k + (a + 4), ?_⟩
        rw [iterate_add_apply shortcutStep k (a + 4),
            iterate_add_apply shortcutStep k (a + 4), hL, hR, hk]

  theorem twinMinus1_eq : ∀ {Y}, TwinMinus1Merges Y →
      ∃ k, shortcutStep^[k] (3 * Y - 1) = shortcutStep^[k] Y
    | _, .toPlus2 (Y := Y) (b := b) (m := m) (j := j) hm hj next => by
        obtain ⟨k, hk⟩ := twinPlus2_eq next
        obtain ⟨t1, t2⟩ := twin_minus1 b m
        obtain ⟨f1, f2⟩ := twin_minus1_flip j
        have hL : shortcutStep^[2 * b + 2] (3 * Y - 1) = 3 * j + 2 := by
          rw [show 2 * b + 2 = 2 + 2 * b by omega, iterate_add_apply, hm, t2, hj, f1]
        have hR : shortcutStep^[2 * b + 2] Y = 3 * (3 * j + 2) + 2 := by
          rw [show 2 * b + 2 = 2 + 2 * b by omega, iterate_add_apply, hm, t1, hj, f2]
        refine ⟨k + (2 * b + 2), ?_⟩
        rw [iterate_add_apply shortcutStep k (2 * b + 2),
            iterate_add_apply shortcutStep k (2 * b + 2), hL, hR, hk.symm]
end

/-! ## Section 2: Universal 2-adic Residue Existence Theorems -/

theorem residue_mod_pow2 {c d M target : ℕ} (hd : d % 2 = 1) :
    ∃ r < 2 ^ M, ∀ s, s % 2 ^ M = r → (c + d * s) % 2 ^ M = target % 2 ^ M := by
  have : NeZero (2 ^ M) := ⟨by positivity⟩
  have hd2 : Nat.Coprime d 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hcop : Nat.Coprime d (2 ^ M) := Nat.Coprime.pow_right M hd2
  let U := ZMod.unitOfCoprime d hcop
  let Ui : ZMod (2 ^ M) := ((U⁻¹ : (ZMod (2 ^ M))ˣ) : ZMod (2 ^ M))
  let z : ZMod (2 ^ M) := ((target : ZMod (2 ^ M)) - (c : ZMod (2 ^ M))) * Ui
  have hU : (d : ZMod (2 ^ M)) * Ui = 1 := by
    have h := U.mul_inv
    rw [ZMod.coe_unitOfCoprime] at h
    exact_mod_cast h
  have hz : (d : ZMod (2 ^ M)) * z = (target : ZMod (2 ^ M)) - (c : ZMod (2 ^ M)) := by
    calc (d : ZMod (2 ^ M)) * z = ((target : ZMod (2 ^ M)) - c) * (d * Ui) := by ring
      _ = (target : ZMod (2 ^ M)) - c := by rw [hU, mul_one]
  refine ⟨z.val, ZMod.val_lt z, fun s hs => ?_⟩
  have hs' : ((s : ℕ) : ZMod (2 ^ M)) = z := by
    rw [← ZMod.natCast_mod, hs, ZMod.natCast_zmod_val]
  have hcast : ((c + d * s : ℕ) : ZMod (2 ^ M)) = (target : ZMod (2 ^ M)) := by
    push_cast
    rw [hs', hz]
    ring
  have hval := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hval

private theorem exists_v_mod4 (a : ℕ) : ∃ v, v < 4 ∧ (3 ^ a * v) % 4 = 3 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' a
  · refine ⟨3, by norm_num, ?_⟩
    rw [Nat.mul_mod, pow_mul, Nat.pow_mod]; norm_num
  · refine ⟨1, by norm_num, ?_⟩
    rw [mul_one, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

/-- Every odd-slope affine progression hits a full `TwinPlus2` residue class mod `2^(a+2)`. -/
theorem exists_plus2_residue {c d : ℕ} (hd : d % 2 = 1) (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r →
      ∃ u, (c + d * s) + 1 = 2 ^ a * u ∧ (3 ^ a * u) % 4 = 3 := by
  obtain ⟨v, hv4, hv⟩ := exists_v_mod4 a
  obtain ⟨r, hr, hall⟩ := residue_mod_pow2 (c := c + 1) (d := d) (M := a + 2) (target := 2 ^ a * v) hd
  refine ⟨r, hr, fun s hs => ?_⟩
  have hlt : 2 ^ a * v < 2 ^ (a + 2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hmod : (c + 1 + d * s) % 2 ^ (a + 2) = 2 ^ a * v := by
    rw [hall s hs, Nat.mod_eq_of_lt hlt]
  have hm4 : 2 ^ (a + 2) = 2 ^ a * 4 := by rw [pow_add]; norm_num
  refine ⟨4 * ((c + 1 + d * s) / 2 ^ (a + 2)) + v, ?_, ?_⟩
  · have h := Nat.div_add_mod (c + 1 + d * s) (2 ^ (a + 2))
    rw [hmod] at h
    calc (c + d * s) + 1 = c + 1 + d * s := by ring
      _ = 2 ^ (a + 2) * ((c + 1 + d * s) / 2 ^ (a + 2)) + 2 ^ a * v := h.symm
      _ = 2 ^ a * (4 * ((c + 1 + d * s) / 2 ^ (a + 2)) + v) := by rw [hm4]; ring
  · rw [show 3 ^ a * (4 * ((c + 1 + d * s) / 2 ^ (a + 2)) + v) =
          3 ^ a * v + 4 * (3 ^ a * ((c + 1 + d * s) / 2 ^ (a + 2))) by ring,
        Nat.add_mul_mod_self_left]
    exact hv

/-- Every odd-base, `2 * odd`-slope progression hits a full `TwinPlus2` residue class mod `2^(a+2)`
for clock `a + 1`. -/
theorem exists_plus2_residue_half {c d' : ℕ} (hc : c % 2 = 1) (hd' : d' % 2 = 1) (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r →
      ∃ u, (c + 2 * d' * s) + 1 = 2 ^ (a + 1) * u ∧ (3 ^ (a + 1) * u) % 4 = 3 := by
  obtain ⟨v, hv4, hv⟩ := exists_v_mod4 (a + 1)
  let c' := (c + 1) / 2
  have hc' : c + 1 = 2 * c' := by omega
  obtain ⟨r, hr, hall⟩ := residue_mod_pow2 (c := c') (d := d') (M := a + 2) (target := 2 ^ a * v) hd'
  refine ⟨r, hr, fun s hs => ?_⟩
  have hlt : 2 ^ a * v < 2 ^ (a + 2) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hmod : (c' + d' * s) % 2 ^ (a + 2) = 2 ^ a * v := by
    rw [hall s hs, Nat.mod_eq_of_lt hlt]
  have hm4 : 2 ^ (a + 2) = 2 ^ a * 4 := by rw [pow_add]; norm_num
  let q := (c' + d' * s) / 2 ^ (a + 2)
  have hdiv : c' + d' * s = 2 ^ (a + 2) * q + 2 ^ a * v := by
    have h := Nat.div_add_mod (c' + d' * s) (2 ^ (a + 2))
    change 2 ^ (a + 2) * q + (c' + d' * s) % 2 ^ (a + 2) = c' + d' * s at h
    rw [hmod] at h; exact h.symm
  refine ⟨4 * q + v, ?_, ?_⟩
  · calc (c + 2 * d' * s) + 1 = (c + 1) + 2 * (d' * s) := by ring
      _ = 2 * (c' + d' * s) := by rw [hc']; ring
      _ = 2 * (2 ^ (a + 2) * q + 2 ^ a * v) := by rw [hdiv]
      _ = 2 ^ (a + 1) * (4 * q + v) := by rw [hm4, pow_succ]; ring
  · rw [show 3 ^ (a + 1) * (4 * q + v) =
          3 ^ (a + 1) * v + 4 * (3 ^ (a + 1) * q) by ring,
        Nat.add_mul_mod_self_left]
    exact hv

/-- Every odd-slope progression hits a **2D infinite `(b, a)` family** of full `TwinMinus1`
residue classes mod `2^(2*b + a + 4)`. -/
theorem exists_minus1_residue {c d : ℕ} (hd : d % 2 = 1) (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      ∃ m j u, c + d * s = 1 + 4 ^ b * m ∧ 1 + 3 ^ b * m = 4 * j + 3 ∧
        (3 * j + 2) + 1 = 2 ^ a * u ∧ (3 ^ a * u) % 4 = 3 := by
  obtain ⟨v, hv4, hv⟩ := exists_v_mod4 a
  have h3b_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
  have h3b_odd : (3 ^ b) % 2 = 1 := pow3_odd b
  let t := (3 ^ b - 1) / 2
  have ht : 3 ^ b = 2 * t + 1 := by omega
  obtain ⟨m0, hm0_lt, hm0⟩ := residue_mod_pow2
    (c := 3 * (t + 1)) (d := 3 ^ (b + 1)) (M := a + 2) (target := 2 ^ a * v) (pow3_odd (b + 1))
  have hm0_mod : (3 * (t + 1) + 3 ^ (b + 1) * m0) % 2 ^ (a + 2) = 2 ^ a * v := by
    have hlt : 2 ^ a * v < 2 ^ (a + 2) := by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [hm0 m0 (Nat.mod_eq_of_lt hm0_lt), Nat.mod_eq_of_lt hlt]
  let target := 1 + 4 ^ b * (2 + 4 * m0)
  have hpow : 2 ^ (2 * b + a + 4) = 4 ^ b * 4 * 2 ^ (a + 2) := by
    rw [show 2 * b + a + 4 = 2 * b + 2 + (a + 2) by omega, pow_add, pow_add, pow_mul]
    norm_num
  have htarget_lt : target < 2 ^ (2 * b + a + 4) := by
    rw [hpow]
    have h4b : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by norm_num)
    have hm0_le : m0 + 1 ≤ 2 ^ (a + 2) := by omega
    calc 1 + 4 ^ b * (2 + 4 * m0) < 4 ^ b * (4 + 4 * m0) := by nlinarith
      _ = 4 ^ b * 4 * (m0 + 1) := by ring
      _ ≤ 4 ^ b * 4 * 2 ^ (a + 2) := Nat.mul_le_mul_left _ hm0_le
  obtain ⟨r, hr, hall⟩ := residue_mod_pow2
    (c := c) (d := d) (M := 2 * b + a + 4) (target := target) hd
  refine ⟨r, hr, fun s hs => ?_⟩
  have hmod : (c + d * s) % 2 ^ (2 * b + a + 4) = target := by
    rw [hall s hs, Nat.mod_eq_of_lt htarget_lt]
  let q := (c + d * s) / 2 ^ (2 * b + a + 4)
  have hdiv : c + d * s = 2 ^ (2 * b + a + 4) * q + target := by
    have h := Nat.div_add_mod (c + d * s) (2 ^ (2 * b + a + 4))
    rw [hmod] at h; exact h.symm
  let x := m0 + 2 ^ (a + 2) * q
  let m := 2 + 4 * x
  let j := t + 3 ^ b * x
  let q0 := (3 * (t + 1) + 3 ^ (b + 1) * m0) / 2 ^ (a + 2)
  have hq0 : 3 * (t + 1) + 3 ^ (b + 1) * m0 = 2 ^ (a + 2) * q0 + 2 ^ a * v := by
    have h := Nat.div_add_mod (3 * (t + 1) + 3 ^ (b + 1) * m0) (2 ^ (a + 2))
    rw [hm0_mod] at h; exact h.symm
  let u := 4 * (q0 + 3 ^ (b + 1) * q) + v
  have hm4 : 2 ^ (a + 2) = 2 ^ a * 4 := by rw [pow_add]; norm_num
  refine ⟨m, j, u, ?_, ?_, ?_, ?_⟩
  · rw [hdiv, hpow]; dsimp only [target, m, x]; ring
  · dsimp only [m, j]
    rw [ht]; ring
  · dsimp only [j, x, u]
    calc (3 * (t + 3 ^ b * (m0 + 2 ^ (a + 2) * q)) + 2) + 1
        = (3 * (t + 1) + 3 ^ (b + 1) * m0) + 3 ^ (b + 1) * (2 ^ (a + 2) * q) := by
            rw [pow_succ]; ring
      _ = (2 ^ (a + 2) * q0 + 2 ^ a * v) + 3 ^ (b + 1) * (2 ^ (a + 2) * q) := by rw [hq0]
      _ = 2 ^ a * (4 * (q0 + 3 ^ (b + 1) * q) + v) := by rw [hm4]; ring
  · dsimp only [u]
    rw [show 3 ^ a * (4 * (q0 + 3 ^ (b + 1) * q) + v) =
          3 ^ a * v + 4 * (3 ^ a * (q0 + 3 ^ (b + 1) * q)) by ring,
        Nat.add_mul_mod_self_left]
    exact hv

/-- Every odd-slope progression hits a **3D infinite `(a1, b, a2)` family** of 2nd-stage
`TwinPlus2` residue classes strictly inside the uncovered `(3^a1 * u1) % 4 = 1` half! -/
theorem exists_plus2_stage2_residue {c d : ℕ} (hd : d % 2 = 1) (a1 b a2 : ℕ) :
    ∃ r < 2 ^ (a1 + 2 * b + a2 + 8), ∀ s, s % 2 ^ (a1 + 2 * b + a2 + 8) = r →
      ∃ u1 r' m j u2, (c + d * s) + 1 = 2 ^ a1 * u1 ∧ (3 ^ a1 * u1) % 4 = 1 ∧
        3 ^ a1 * u1 - 1 = 16 * r' + 8 ∧ 3 * r' + 2 = 1 + 4 ^ b * m ∧
        1 + 3 ^ b * m = 4 * j + 3 ∧ (3 * j + 2) + 1 = 2 ^ a2 * u2 ∧
        (3 ^ a2 * u2) % 4 = 3 := by
  obtain ⟨r0, hr0_lt, hr0⟩ := exists_minus1_residue (c := 2) (d := 3) (by decide) b a2
  have hpow16 : 2 ^ (2 * b + a2 + 8) = 16 * 2 ^ (2 * b + a2 + 4) := by
    rw [show 2 * b + a2 + 8 = (2 * b + a2 + 4) + 4 by omega, pow_add]; norm_num; ring
  have h16_lt : 16 * r0 + 9 < 2 ^ (2 * b + a2 + 8) := by
    rw [hpow16]; omega
  obtain ⟨u0, hu0_lt, hu0⟩ := residue_mod_pow2
    (c := 0) (d := 3 ^ a1) (M := 2 * b + a2 + 8) (target := 16 * r0 + 9) (pow3_odd a1)
  have hu0_mod : (3 ^ a1 * u0) % 2 ^ (2 * b + a2 + 8) = 16 * r0 + 9 := by
    have h := hu0 u0 (Nat.mod_eq_of_lt hu0_lt)
    simp only [Nat.zero_add] at h
    rw [h, Nat.mod_eq_of_lt h16_lt]
  have htarget_lt : 2 ^ a1 * u0 < 2 ^ (a1 + 2 * b + a2 + 8) := by
    rw [show a1 + 2 * b + a2 + 8 = a1 + (2 * b + a2 + 8) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hu0_lt (by positivity)
  obtain ⟨r, hr, hall⟩ := residue_mod_pow2
    (c := c + 1) (d := d) (M := a1 + 2 * b + a2 + 8) (target := 2 ^ a1 * u0) hd
  refine ⟨r, hr, fun s hs => ?_⟩
  have hmod : (c + 1 + d * s) % 2 ^ (a1 + 2 * b + a2 + 8) = 2 ^ a1 * u0 := by
    rw [hall s hs, Nat.mod_eq_of_lt htarget_lt]
  let q := (c + 1 + d * s) / 2 ^ (a1 + 2 * b + a2 + 8)
  let u1 := u0 + 2 ^ (2 * b + a2 + 8) * q
  have hu1_eq : (c + d * s) + 1 = 2 ^ a1 * u1 := by
    have h := Nat.div_add_mod (c + 1 + d * s) (2 ^ (a1 + 2 * b + a2 + 8))
    change 2 ^ (a1 + 2 * b + a2 + 8) * q + (c + 1 + d * s) % 2 ^ (a1 + 2 * b + a2 + 8) = c + 1 + d * s at h
    rw [hmod] at h
    calc (c + d * s) + 1 = c + 1 + d * s := by ring
      _ = 2 ^ (a1 + 2 * b + a2 + 8) * q + 2 ^ a1 * u0 := h.symm
      _ = 2 ^ a1 * (u0 + 2 ^ (2 * b + a2 + 8) * q) := by
            rw [show a1 + 2 * b + a2 + 8 = a1 + (2 * b + a2 + 8) by omega, pow_add]; ring
  have h3u1_mod : (3 ^ a1 * u1) % 2 ^ (2 * b + a2 + 8) = 16 * r0 + 9 := by
    dsimp only [u1]
    rw [show 3 ^ a1 * (u0 + 2 ^ (2 * b + a2 + 8) * q) =
          3 ^ a1 * u0 + 2 ^ (2 * b + a2 + 8) * (3 ^ a1 * q) by ring,
        Nat.add_mul_mod_self_left, hu0_mod]
  let q1 := (3 ^ a1 * u1) / 2 ^ (2 * b + a2 + 8)
  have h3u1_div : 3 ^ a1 * u1 = 16 * (r0 + 2 ^ (2 * b + a2 + 4) * q1) + 9 := by
    have h := Nat.div_add_mod (3 ^ a1 * u1) (2 ^ (2 * b + a2 + 8))
    change 2 ^ (2 * b + a2 + 8) * q1 + (3 ^ a1 * u1) % 2 ^ (2 * b + a2 + 8) = 3 ^ a1 * u1 at h
    rw [h3u1_mod, hpow16] at h
    calc 3 ^ a1 * u1 = 16 * 2 ^ (2 * b + a2 + 4) * q1 + (16 * r0 + 9) := h.symm
      _ = 16 * (r0 + 2 ^ (2 * b + a2 + 4) * q1) + 9 := by ring
  let r' := r0 + 2 ^ (2 * b + a2 + 4) * q1
  have hr'_mod : r' % 2 ^ (2 * b + a2 + 4) = r0 := by
    dsimp only [r']
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  obtain ⟨m, j, u2, hm, hj, hu2, h3u2⟩ := hr0 r' hr'_mod
  refine ⟨u1, r', m, j, u2, hu1_eq, ?_, ?_, ?_, hj, hu2, h3u2⟩
  · omega
  · omega
  · simpa only [Nat.add_comm 2 (3 * r')] using hm

/-! ## Section 3: Generic Companion-Five Guard, Live & Common-Rank `Paid` Package -/

/-- Every companion-five index `h ≡ 7 (mod 8)` automatically satisfies `Row314CommonRank.Guard h`. -/
theorem comp5_guard {h : ℕ} (hh : h % 8 = 7) : Guard h := by
  rintro (⟨z, hz⟩ | ⟨z, hz⟩ | ⟨g, w, hw, _⟩)
  · change 46 + 162 * h = 64 * z at hz; omega
  · change 56 + 216 * h = 128 * z at hz; omega
  · have hdvd : (4194304 : ℕ) ∣ 4 ^ (g + 11) * w := by
      apply dvd_mul_of_dvd_left _ w
      change (4 : ℕ) ^ 11 ∣ 4 ^ (g + 11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z, hz⟩ := hdvd
    rw [hz] at hw
    change 3 * (82 + 288 * h) = 278 + 4194304 * z at hw
    omega

theorem comp5_live {h : ℕ} (hh : h % 8 = 7) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, comp5_guard hh⟩), Or.inr (by unfold parent; omega)⟩

theorem comp5_descends {hB hC : ℕ} (hhC : hC % 8 = 7) (hlt : hC < hB)
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Descends (parent hB) :=
  ⟨parent hC, by unfold parent; omega, by unfold parent; omega,
    by unfold parent; omega, comp5_live hhC, lo, hi⟩

theorem comp5_paid {W : ℕ → ℕ} {hB hC : ℕ} (order : W (parent hC) < W (parent hB))
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Paid W hB :=
  Or.inr (Or.inr (Or.inl ⟨parent hC, by unfold parent; omega,
    by unfold parent; omega, order, lo, hi⟩))

/-- Works at EVERY `ThreeRow314Price.weight L price mult` (including `Row314TwoFamilyFootprints`
and `Row314TwoFamilyIndependentFootprints`), even when both ends are at Floor fee `1`. -/
theorem comp5_paid_same_fee {L mult : ℕ} {price : ℕ → ℕ} {hB hC : ℕ}
    (hhB : hB % 8 = 7) (hhC : hC % 8 = 7) (hlt : hC < hB)
    (le : price (parent hC) ≤ price (parent hB))
    (pos : 0 < price (parent hB))
    (lo : Meets (parent hB) (parent hC))
    (hi : Meets (9 * parent hB - 1) (9 * parent hC - 1)) :
    Paid (ThreeRow314Price.weight L price mult) hB := by
  apply comp5_paid _ lo hi
  rw [ThreeRow314Price.at_open314 (comp5_live hhC) (by unfold parent; omega),
      ThreeRow314Price.at_open314 (comp5_live hhB) (by unfold parent; omega)]
  calc price (parent hC) * parent hC
      ≤ price (parent hB) * parent hC := Nat.mul_le_mul_right _ le
    _ < price (parent hB) * parent hB :=
        Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) pos

private theorem meets_of_plus2 {B C Y kB kC : ℕ}
    (hB : shortcutStep^[kB] B = 3 * Y + 2) (hC : shortcutStep^[kC] C = Y)
    (hY : ∃ k, shortcutStep^[k] (3 * Y + 2) = shortcutStep^[k] Y) :
    Meets B C := by
  obtain ⟨k, hk⟩ := hY
  refine ⟨k + kB, k + kC, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, hB, hC, hk]

private theorem meets_of_inv_plus2 {B C Y kB kC : ℕ}
    (hB : shortcutStep^[kB] B = Y) (hC : shortcutStep^[kC] C = 3 * Y + 2)
    (hY : ∃ k, shortcutStep^[k] (3 * Y + 2) = shortcutStep^[k] Y) :
    Meets B C := by
  obtain ⟨k, hk⟩ := hY
  refine ⟨k + kB, k + kC, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, hB, hC, hk.symm]

private theorem meets_of_minus1 {B C Y kB kC : ℕ}
    (hB : shortcutStep^[kB] B = 3 * Y - 1) (hC : shortcutStep^[kC] C = Y)
    (hY : ∃ k, shortcutStep^[k] (3 * Y - 1) = shortcutStep^[k] Y) :
    Meets B C := by
  obtain ⟨k, hk⟩ := hY
  refine ⟨k + kB, k + kC, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, hB, hC, hk]

private theorem meets_of_inv_minus1 {B C Y kB kC : ℕ}
    (hB : shortcutStep^[kB] B = Y) (hC : shortcutStep^[kC] C = 3 * Y - 1)
    (hY : ∃ k, shortcutStep^[k] (3 * Y - 1) = shortcutStep^[k] Y) :
    Meets B C := by
  obtain ⟨k, hk⟩ := hY
  refine ⟨k + kB, k + kC, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, hB, hC, hk.symm]

/-! ## Section 4: 2nd-Stage Extension of `h = 679 + 2048 * s` (Uncovered `(3^a1 * u1) % 4 = 1` Half) -/

theorem f679_automaton_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (58756 + 177147 * s))
    (le : price (parent (143 + 432 * s)) ≤ price (parent (679 + 2048 * s)))
    (pos : 0 < price (parent (679 + 2048 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (679 + 2048 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, Row314CompFiveVariableClock.lower s⟩
    (meets_of_plus2 (Row314CompFiveVariableClock.upperB s)
      (Row314CompFiveVariableClock.upperC s) (twinPlus2_eq hm))

/-- **3D infinite `(a1, b, a2)` family** on `h = 679 + 2048 * s` strictly inside the
`(3^a1 * u1) % 4 = 1` half uncovered by `Row314CompFiveVariableClock`. -/
theorem f679_stage2_residue (a1 b a2 : ℕ) :
    ∃ r < 2 ^ (a1 + 2 * b + a2 + 8), ∀ s, s % 2 ^ (a1 + 2 * b + a2 + 8) = r →
      (∃ u1, (58756 + 177147 * s) + 1 = 2 ^ a1 * u1 ∧ (3 ^ a1 * u1) % 4 = 1) ∧
      TwinPlus2Merges (58756 + 177147 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_stage2_residue (c := 58756) (d := 177147) (by decide) a1 b a2
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨u1, r', m, j, u2, hu1, h1mod, hr', hm, hj, hu2, h3u2⟩ := hall s hs
  exact ⟨⟨u1, hu1, h1mod⟩,
    TwinPlus2Merges.toMinus1 hu1 hr' (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu2 h3u2))⟩

/-! ## Section 5: 8 New Physically Smaller Companion-Five-to-Companion-Five Variable-Clock Families -/

-- ### Family 1: `h = 1703 + 16384 * s → c_h = 359 + 3456 * s` (`3Y + 2`, 4.74× smaller)

theorem f1703_lower (s : ℕ) :
    shortcutStep^[11] (parent (1703 + 16384 * s)) = shortcutStep^[4] (parent (359 + 3456 * s)) := by
  let a : TriplingLowerAffineForm := ⟨490546, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨103474, 995328⟩
  have ea : parent (1703 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (359 + 3456 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 11) (j := 4) (by decide +kernel) s

theorem f1703_upper (s : ℕ) :
    shortcutStep^[19] (9 * parent (1703 + 16384 * s) - 1) = 3 * (165746 + 1594323 * s) + 2 ∧
    shortcutStep^[12] (9 * parent (359 + 3456 * s) - 1) = 165746 + 1594323 * s := by
  let a : TriplingLowerAffineForm := ⟨490546, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨103474, 995328⟩
  let y : TriplingLowerAffineForm := ⟨165746, 1594323⟩
  let y3 : TriplingLowerAffineForm := ⟨497240, 4782969⟩
  constructor
  · have ea : parent (1703 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (165746 + 1594323 * s) + 2 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 19) (j := 0) (by decide +kernel) s
  · have ec : parent (359 + 3456 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 165746 + 1594323 * s = y.value s := rfl
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 12) (j := 0) (by decide +kernel) s

theorem f1703_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (165746 + 1594323 * s))
    (le : price (parent (359 + 3456 * s)) ≤ price (parent (1703 + 16384 * s)))
    (pos : 0 < price (parent (1703 + 16384 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (1703 + 16384 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, f1703_lower s⟩
    (meets_of_plus2 (f1703_upper s).1 (f1703_upper s).2 (twinPlus2_eq hm))

theorem f1703_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → TwinPlus2Merges (165746 + 1594323 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 165746) (d := 1594323) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; TwinPlus2Merges.stop hu h3⟩

-- ### Family 2: `h = 8583 + 16384 * s → c_h = 3055 + 5832 * s` (`inv3Y + 2`, 2.81× smaller)

theorem f8583_lower (s : ℕ) :
    shortcutStep^[15] (parent (8583 + 16384 * s)) = shortcutStep^[4] (parent (3055 + 5832 * s)) := by
  let a : TriplingLowerAffineForm := ⟨2471986, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨879922, 1679616⟩
  have ea : parent (8583 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (3055 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 15) (j := 4) (by decide +kernel) s

theorem f8583_upper (s : ℕ) :
    shortcutStep^[18] (9 * parent (8583 + 16384 * s) - 1) = 556825 + 1062882 * s ∧
    shortcutStep^[7] (9 * parent (3055 + 5832 * s) - 1) = 3 * (556825 + 1062882 * s) + 2 := by
  let a : TriplingLowerAffineForm := ⟨2471986, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨879922, 1679616⟩
  let y : TriplingLowerAffineForm := ⟨556825, 1062882⟩
  let y3 : TriplingLowerAffineForm := ⟨1670477, 3188646⟩
  constructor
  · have ea : parent (8583 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 556825 + 1062882 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 18) (j := 0) (by decide +kernel) s
  · have ec : parent (3055 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (556825 + 1062882 * s) + 2 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 7) (j := 0) (by decide +kernel) s

theorem f8583_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (556825 + 1062882 * s))
    (le : price (parent (3055 + 5832 * s)) ≤ price (parent (8583 + 16384 * s)))
    (pos : 0 < price (parent (8583 + 16384 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (8583 + 16384 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨15, 4, f8583_lower s⟩
    (meets_of_inv_plus2 (f8583_upper s).1 (f8583_upper s).2 (twinPlus2_eq hm))

theorem f8583_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → TwinPlus2Merges (556825 + 1062882 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue_half (c := 556825) (d' := 531441) (by decide) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; TwinPlus2Merges.stop (by simpa only [show 2 * 531441 = 1062882 by decide] using hu) h3⟩

-- ### Family 3: `h = 9895 + 16384 * s → c_h = 2087 + 3456 * s` (`inv3Y - 1`, 4.74× smaller)

theorem f9895_lower (s : ℕ) :
    shortcutStep^[11] (parent (9895 + 16384 * s)) = shortcutStep^[4] (parent (2087 + 3456 * s)) := by
  let a : TriplingLowerAffineForm := ⟨2849842, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨601138, 995328⟩
  have ea : parent (9895 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (2087 + 3456 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 11) (j := 4) (by decide +kernel) s

theorem f9895_upper (s : ℕ) :
    shortcutStep^[19] (9 * parent (9895 + 16384 * s) - 1) = 962908 + 1594323 * s ∧
    shortcutStep^[12] (9 * parent (2087 + 3456 * s) - 1) = 3 * (962908 + 1594323 * s) - 1 := by
  let a : TriplingLowerAffineForm := ⟨2849842, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨601138, 995328⟩
  let y : TriplingLowerAffineForm := ⟨962908, 1594323⟩
  let y3 : TriplingLowerAffineForm := ⟨2888723, 4782969⟩
  constructor
  · have ea : parent (9895 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 962908 + 1594323 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 19) (j := 0) (by decide +kernel) s
  · have ec : parent (2087 + 3456 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (962908 + 1594323 * s) - 1 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 12) (j := 0) (by decide +kernel) s

theorem f9895_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinMinus1Merges (962908 + 1594323 * s))
    (le : price (parent (2087 + 3456 * s)) ≤ price (parent (9895 + 16384 * s)))
    (pos : 0 < price (parent (9895 + 16384 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (9895 + 16384 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨11, 4, f9895_lower s⟩
    (meets_of_inv_minus1 (f9895_upper s).1 (f9895_upper s).2 (twinMinus1_eq hm))

theorem f9895_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      TwinMinus1Merges (962908 + 1594323 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 962908) (d := 1594323) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3)⟩

-- ### Family 4: `h = 12927 + 16384 * s → c_h = 511 + 648 * s` (`3Y - 1`, 25.28× smaller!)

theorem f12927_lower (s : ℕ) :
    shortcutStep^[12] (parent (12927 + 16384 * s)) = shortcutStep^[1] (parent (511 + 648 * s)) := by
  let a : TriplingLowerAffineForm := ⟨3723058, 4718592⟩
  let c : TriplingLowerAffineForm := ⟨147250, 186624⟩
  have ea : parent (12927 + 16384 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (511 + 648 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 12) (j := 1) (by decide +kernel) s

theorem f12927_upper (q : ℕ) :
    shortcutStep^[22] (9 * parent (12927 + 131072 * q) - 1) = 157244 + 1594323 * q ∧
    shortcutStep^[11] (9 * parent (511 + 5184 * q) - 1) = 3 * (157244 + 1594323 * q) + 2 := by
  let a : TriplingLowerAffineForm := ⟨3723058, 37748736⟩
  let c : TriplingLowerAffineForm := ⟨147250, 1492992⟩
  let y : TriplingLowerAffineForm := ⟨157244, 1594323⟩
  let y3 : TriplingLowerAffineForm := ⟨471734, 4782969⟩
  constructor
  · have ea : parent (12927 + 131072 * q) = a.value q := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 157244 + 1594323 * q = y.value q := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) q]
    exact joinEq (i := 22) (j := 0) (by decide +kernel) q
  · have ec : parent (511 + 5184 * q) = c.value q := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (157244 + 1594323 * q) + 2 = y3.value q := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) q]
    exact joinEq (i := 11) (j := 0) (by decide +kernel) q

theorem f12927_paid {L mult : ℕ} {price : ℕ → ℕ} (q : ℕ)
    (hm : TwinPlus2Merges (157244 + 1594323 * q))
    (le : price (parent (511 + 5184 * q)) ≤ price (parent (12927 + 131072 * q)))
    (pos : 0 < price (parent (12927 + 131072 * q))) :
    Paid (ThreeRow314Price.weight L price mult) (12927 + 131072 * q) := by
  have hlo : shortcutStep^[12] (parent (12927 + 131072 * q)) =
      shortcutStep^[1] (parent (511 + 5184 * q)) := by
    simpa only [show 12927 + 16384 * (8 * q) = 12927 + 131072 * q by omega,
                show 511 + 648 * (8 * q) = 511 + 5184 * q by omega] using f12927_lower (8 * q)
  exact comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨12, 1, hlo⟩
    (meets_of_inv_plus2 (f12927_upper q).1 (f12927_upper q).2 (twinPlus2_eq hm))

theorem f12927_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ q, q % 2 ^ (a + 2) = r → TwinPlus2Merges (157244 + 1594323 * q) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 157244) (d := 1594323) (by decide) a
  exact ⟨r, hr, fun q hq => let ⟨_, hu, h3⟩ := hall q hq; TwinPlus2Merges.stop hu h3⟩

-- ### Family 5: `h = 1479 + 32768 * s → c_h = 263 + 5832 * s` (`inv3Y + 2`, 5.62× smaller)

theorem f1479_lower (s : ℕ) :
    shortcutStep^[13] (parent (1479 + 32768 * s)) = shortcutStep^[1] (parent (263 + 5832 * s)) := by
  let a : TriplingLowerAffineForm := ⟨426034, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨75826, 1679616⟩
  have ea : parent (1479 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (263 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 13) (j := 1) (by decide +kernel) s

theorem f1479_upper (s : ℕ) :
    shortcutStep^[19] (9 * parent (1479 + 32768 * s) - 1) = 47983 + 1062882 * s ∧
    shortcutStep^[7] (9 * parent (263 + 5832 * s) - 1) = 3 * (47983 + 1062882 * s) + 2 := by
  let a : TriplingLowerAffineForm := ⟨426034, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨75826, 1679616⟩
  let y : TriplingLowerAffineForm := ⟨47983, 1062882⟩
  let y3 : TriplingLowerAffineForm := ⟨143951, 3188646⟩
  constructor
  · have ea : parent (1479 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 47983 + 1062882 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 19) (j := 0) (by decide +kernel) s
  · have ec : parent (263 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (47983 + 1062882 * s) + 2 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 7) (j := 0) (by decide +kernel) s

theorem f1479_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (47983 + 1062882 * s))
    (le : price (parent (263 + 5832 * s)) ≤ price (parent (1479 + 32768 * s)))
    (pos : 0 < price (parent (1479 + 32768 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (1479 + 32768 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨13, 1, f1479_lower s⟩
    (meets_of_inv_plus2 (f1479_upper s).1 (f1479_upper s).2 (twinPlus2_eq hm))

theorem f1479_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → TwinPlus2Merges (47983 + 1062882 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue_half (c := 47983) (d' := 531441) (by decide) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; TwinPlus2Merges.stop (by simpa only [show 2 * 531441 = 1062882 by decide] using hu) h3⟩

-- ### Family 6: `h = 12127 + 32768 * s → c_h = 959 + 2592 * s` (`inv3Y - 1`, 12.64× smaller!)

theorem f12127_lower (s : ℕ) :
    shortcutStep^[14] (parent (12127 + 32768 * s)) = shortcutStep^[4] (parent (959 + 2592 * s)) := by
  let a : TriplingLowerAffineForm := ⟨3492658, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨276274, 746496⟩
  have ea : parent (12127 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (959 + 2592 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 14) (j := 4) (by decide +kernel) s

theorem f12127_upper (s : ℕ) :
    shortcutStep^[20] (9 * parent (12127 + 32768 * s) - 1) = 196684 + 531441 * s ∧
    shortcutStep^[10] (9 * parent (959 + 2592 * s) - 1) = 3 * (196684 + 531441 * s) - 1 := by
  let a : TriplingLowerAffineForm := ⟨3492658, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨276274, 746496⟩
  let y : TriplingLowerAffineForm := ⟨196684, 531441⟩
  let y3 : TriplingLowerAffineForm := ⟨590051, 1594323⟩
  constructor
  · have ea : parent (12127 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 196684 + 531441 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 20) (j := 0) (by decide +kernel) s
  · have ec : parent (959 + 2592 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (196684 + 531441 * s) - 1 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 10) (j := 0) (by decide +kernel) s

theorem f12127_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinMinus1Merges (196684 + 531441 * s))
    (le : price (parent (959 + 2592 * s)) ≤ price (parent (12127 + 32768 * s)))
    (pos : 0 < price (parent (12127 + 32768 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (12127 + 32768 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨14, 4, f12127_lower s⟩
    (meets_of_inv_minus1 (f12127_upper s).1 (f12127_upper s).2 (twinMinus1_eq hm))

theorem f12127_residue (b a : ℕ) :
    ∃ r < 2 ^ (2 * b + a + 4), ∀ s, s % 2 ^ (2 * b + a + 4) = r →
      TwinMinus1Merges (196684 + 531441 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := 196684) (d := 531441) (by decide) b a
  exact ⟨r, hr, fun s hs =>
    let ⟨_, _, _, hm, hj, hu, h3⟩ := hall s hs
    TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3)⟩

-- ### Family 7: `h = 28511 + 32768 * s → c_h = 2255 + 2592 * s` (`3Y + 2`, 12.64× smaller!)

theorem f28511_lower (s : ℕ) :
    shortcutStep^[14] (parent (28511 + 32768 * s)) = shortcutStep^[4] (parent (2255 + 2592 * s)) := by
  let a : TriplingLowerAffineForm := ⟨8211250, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨649522, 746496⟩
  have ea : parent (28511 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (2255 + 2592 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 14) (j := 4) (by decide +kernel) s

theorem f28511_upper (s : ℕ) :
    shortcutStep^[20] (9 * parent (28511 + 32768 * s) - 1) = 3 * (462404 + 531441 * s) + 2 ∧
    shortcutStep^[10] (9 * parent (2255 + 2592 * s) - 1) = 462404 + 531441 * s := by
  let a : TriplingLowerAffineForm := ⟨8211250, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨649522, 746496⟩
  let y : TriplingLowerAffineForm := ⟨462404, 531441⟩
  let y3 : TriplingLowerAffineForm := ⟨1387214, 1594323⟩
  constructor
  · have ea : parent (28511 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (462404 + 531441 * s) + 2 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 20) (j := 0) (by decide +kernel) s
  · have ec : parent (2255 + 2592 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 462404 + 531441 * s = y.value s := rfl
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 10) (j := 0) (by decide +kernel) s

theorem f28511_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinPlus2Merges (462404 + 531441 * s))
    (le : price (parent (2255 + 2592 * s)) ≤ price (parent (28511 + 32768 * s)))
    (pos : 0 < price (parent (28511 + 32768 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (28511 + 32768 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨14, 4, f28511_lower s⟩
    (meets_of_plus2 (f28511_upper s).1 (f28511_upper s).2 (twinPlus2_eq hm))

theorem f28511_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r → TwinPlus2Merges (462404 + 531441 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := 462404) (d := 531441) (by decide) a
  exact ⟨r, hr, fun s hs => let ⟨_, hu, h3⟩ := hall s hs; TwinPlus2Merges.stop hu h3⟩

-- ### Family 8: `h = 23639 + 32768 * s → c_h = 4207 + 5832 * s` (`inv3Y - 1` → 100% flip to `3w + 2`!)

theorem f23639_lower (s : ℕ) :
    shortcutStep^[16] (parent (23639 + 32768 * s)) = shortcutStep^[4] (parent (4207 + 5832 * s)) := by
  let a : TriplingLowerAffineForm := ⟨6808114, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨1211698, 1679616⟩
  have ea : parent (23639 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
  have ec : parent (4207 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
  rw [ea, ec]; exact joinEq (i := 16) (j := 4) (by decide +kernel) s

theorem f23639_upper (s : ℕ) :
    shortcutStep^[17] (9 * parent (23639 + 32768 * s) - 1) = 3067111 + 4251528 * s ∧
    shortcutStep^[5] (9 * parent (4207 + 5832 * s) - 1) = 3 * (3067111 + 4251528 * s) - 1 := by
  let a : TriplingLowerAffineForm := ⟨6808114, 9437184⟩
  let c : TriplingLowerAffineForm := ⟨1211698, 1679616⟩
  let y : TriplingLowerAffineForm := ⟨3067111, 4251528⟩
  let y3 : TriplingLowerAffineForm := ⟨9201332, 12754584⟩
  constructor
  · have ea : parent (23639 + 32768 * s) = a.value s := by dsimp [parent, a, TriplingLowerAffineForm.value]; omega
    have ey : 3067111 + 4251528 * s = y.value s := rfl
    rw [ea, ey, ← upper_value (a := a) (by decide) s]
    exact joinEq (i := 17) (j := 0) (by decide +kernel) s
  · have ec : parent (4207 + 5832 * s) = c.value s := by dsimp [parent, c, TriplingLowerAffineForm.value]; omega
    have ey : 3 * (3067111 + 4251528 * s) - 1 = y3.value s := by dsimp [y3, TriplingLowerAffineForm.value]; omega
    rw [ec, ey, ← upper_value (a := c) (by decide) s]
    exact joinEq (i := 5) (j := 0) (by decide +kernel) s

theorem f23639_paid {L mult : ℕ} {price : ℕ → ℕ} (s : ℕ)
    (hm : TwinMinus1Merges (3067111 + 4251528 * s))
    (le : price (parent (4207 + 5832 * s)) ≤ price (parent (23639 + 32768 * s)))
    (pos : 0 < price (parent (23639 + 32768 * s))) :
    Paid (ThreeRow314Price.weight L price mult) (23639 + 32768 * s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos
    ⟨16, 4, f23639_lower s⟩
    (meets_of_inv_minus1 (f23639_upper s).1 (f23639_upper s).2 (twinMinus1_eq hm))

/-- On `f23639`, `Y ≡ 3 (mod 4)` for 100% of `s`, so `b = 0` immediately flips to `3w + 2`
with `w = 2300333 + 3188646 * s` (`w + 1 = 2 * (1150167 + 1594323 * s)`), giving a full
residue class mod `2^(a+2)` for EVERY `a : ℕ`! -/
theorem f23639_residue (a : ℕ) :
    ∃ r < 2 ^ (a + 2), ∀ s, s % 2 ^ (a + 2) = r →
      TwinMinus1Merges (3067111 + 4251528 * s) := by
  obtain ⟨r, hr, hall⟩ := exists_plus2_residue_half (c := 2300333) (d' := 1594323) (by decide) (by decide) a
  refine ⟨r, hr, fun s hs => ?_⟩
  obtain ⟨u, hu, h3⟩ := hall s hs
  refine TwinMinus1Merges.toPlus2 (b := 0) (m := 3067110 + 4251528 * s)
    (j := 766777 + 1062882 * s) (by ring) (by ring) ?_
  have hw : 3 * (766777 + 1062882 * s) + 2 = 2300333 + 2 * 1594323 * s := by ring
  rw [hw]
  exact TwinPlus2Merges.stop hu h3

#print axioms twin_minus1
#print axioms twin_minus1_flip
#print axioms twin_plus2_exit
#print axioms twinPlus2_eq
#print axioms twinMinus1_eq
#print axioms exists_minus1_residue
#print axioms exists_plus2_stage2_residue
#print axioms f679_automaton_paid
#print axioms f679_stage2_residue
#print axioms f1703_paid
#print axioms f1703_residue
#print axioms f8583_paid
#print axioms f8583_residue
#print axioms f9895_paid
#print axioms f9895_residue
#print axioms f12927_paid
#print axioms f12927_residue
#print axioms f1479_paid
#print axioms f1479_residue
#print axioms f12127_paid
#print axioms f12127_residue
#print axioms f28511_paid
#print axioms f28511_residue
#print axioms f23639_paid
#print axioms f23639_residue

end CollatzConjecture.Row314CompFiveTwinAutomaton
