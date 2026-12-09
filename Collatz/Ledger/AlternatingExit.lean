import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.SignedShortcutClock

/-! # Smaller-start mergers at the end of an alternating Collatz prefix -/

namespace CollatzConjecture

open Function

private theorem collatzIterate_alternating_pair {v : ℕ} (hv : 0 < v) :
    collatzStep^[5] (8 * v - 5) = 9 * v - 5 := by
  have hfirst : collatzStep^[2] (8 * v - 5) = 12 * v - 7 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have hsecond : collatzStep^[3] (12 * v - 7) = 9 * v - 5 :=
    iterate_collatzStep_of_odd_affine (k := 2) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  rw [show 5 = 3 + 2 by decide, iterate_add_apply, hfirst, hsecond]

/-- Repeating the odd division pattern `1,2` changes the shifted height by `9/8`
per pair, with the last state permitted to be even. -/
theorem collatzIterate_alternating_affine (k u : ℕ) (hu : 0 < u) :
    collatzStep^[5 * k] (8 ^ k * u - 5) = 9 ^ k * u - 5 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show 5 * (k + 1) = 5 * k + 5 by ring, iterate_add_apply]
    rw [show 8 ^ (k + 1) * u = 8 * (8 ^ k * u) by rw [pow_succ]; ring]
    rw [collatzIterate_alternating_pair (by positivity : 0 < 8 ^ k * u)]
    rw [show 9 * (8 ^ k * u) = 8 ^ k * (9 * u) by ring, ih (9 * u) (by positivity)]
    rw [pow_succ, mul_assoc]

/-- A specified defect after arbitrarily many alternating pairs gives an exact
merger with the smaller start `8^k u - 5`. -/
theorem meetsSmaller_of_alternatingExit_mod16 {k u : ℕ} (hk : 0 < k) (hu : 0 < u)
    (hmod : 9 ^ k * u % 16 = 13) : MeetsSmaller (8 ^ k * (2 * u) - 5) := by
  let w := 9 ^ k * u
  let b := 2 * (w / 16) + 1
  have hw : w = 16 * (w / 16) + 13 := by
    change w % 16 = 13 at hmod
    omega
  have hbig : 9 ^ k * (2 * u) = 2 * w := by dsimp [w]; ring
  have hadd : 3 * (2 * w - 5) + 1 = 2 ^ 4 * (3 * b + 1) := by
    dsimp only [b]
    norm_num
    omega
  have hfirst : collatzStep^[5] (9 ^ k * (2 * u) - 5) = 3 * b + 1 := by
    rw [hbig]
    exact iterate_collatzStep_of_odd_affine (k := 4) (by rw [Nat.even_iff]; omega) hadd
  have hsecond : collatzStep^[4] (9 ^ k * u - 5) = 3 * b + 1 := by
    change collatzStep^[4] (w - 5) = _
    have hw' : w - 5 = 2 ^ 3 * b := by
      dsimp only [b]
      norm_num
      omega
    rw [show 4 = 1 + 3 by decide, iterate_add_apply, hw', iterate_collatzStep_two_pow_mul,
      iterate_one, collatzStep, ite_eq_right (by dsimp only [b]; rw [Nat.even_iff]; omega)]
  have hsmall : 8 ≤ 8 ^ k * u := calc
    8 = 8 ^ 1 := by norm_num
    _ ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) hk
    _ ≤ 8 ^ k * u := by simpa using Nat.mul_le_mul_left (8 ^ k) hu
  have hdouble : 8 ^ k * (2 * u) = 2 * (8 ^ k * u) := by ring
  refine ⟨8 ^ k * u - 5, 5 + 5 * k, 4 + 5 * k, by omega, by omega, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, collatzIterate_alternating_affine k (2 * u) (by positivity),
    collatzIterate_alternating_affine k u hu, hfirst, hsecond]

/-- One exact residue representative survives the earlier tests and has the new merger. -/
theorem alternatingExit_reaches_oldCandidate :
    MixedShortcutCandidate 20815867 ∧ MeetsSmaller 20815867 := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · unfold MixedResidueCandidate
      decide
    · unfold HasShortShortcutDescent
      decide
    · intro c hc
      have hall : (additionalShortcutMergers.all fun a => decide (20815867 % a.modulus ≠ a.residue))
          = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall c hc)
  · exact meetsSmaller_of_alternatingExit_mod16 (k := 4) (u := 2541) (by decide) (by decide) (by decide)

/-- A different exit gives a smaller start with the same residue modulo three.
It applies to either unit residue and allows an arbitrarily long alternating prefix. -/
theorem alternatingExit_mod32_unitMerger {k u : ℕ} (hk : 0 < k) (hu : 0 < u)
    (hmod : 9 ^ k * u % 32 = 29) :
    let m := 8 ^ k * (2 * u) - 5
    let n := 8 ^ k * (8 * u) - 5
    0 < m ∧ m < n ∧ m % 3 = n % 3 ∧
      collatzStep^[9 + 5 * k] n = collatzStep^[7 + 5 * k] m := by
  let w := 9 ^ k * u
  let b := 2 * w - 5
  let t := 6 * (w / 32) + 5
  have hw : w = 32 * (w / 32) + 29 := by
    change w % 32 = 29 at hmod
    omega
  have hb : 3 * b + 1 = 2 ^ 5 * t := by
    dsimp only [b, t]
    norm_num
    omega
  have hsmall : collatzStep^[7] (9 ^ k * (2 * u) - 5) = 3 * t + 1 := by
    rw [show 9 ^ k * (2 * u) - 5 = b by dsimp [b, w]; ring_nf]
    have hstep : collatzStep^[6] b = t :=
      iterate_collatzStep_of_odd_affine (k := 5) (by dsimp only [b]; rw [Nat.even_iff]; omega) hb
    rw [show 7 = 1 + 6 by decide, iterate_add_apply, hstep, iterate_one, collatzStep,
      ite_eq_right (by dsimp only [t]; rw [Nat.even_iff]; omega)]
  have hbig : collatzStep^[9] (9 ^ k * (8 * u) - 5) = 3 * t + 1 := by
    have hrepr : 9 ^ k * (8 * u) - 5 = 4 * b + 15 := by
      rw [show 9 ^ k * (8 * u) = 8 * w by dsimp [w]; ring]
      dsimp only [b]
      omega
    have hfirst : collatzStep^[2] (4 * b + 15) = 6 * b + 23 :=
      iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega) (by norm_num; omega)
    have hnext : collatzStep^[7] (6 * b + 23) = 3 * t + 1 := by
      apply iterate_collatzStep_of_odd_affine (k := 6) (by rw [Nat.even_iff]; omega)
      norm_num at hb ⊢
      omega
    rw [hrepr, show 9 = 7 + 2 by decide, iterate_add_apply, hfirst, hnext]
  have hm : 8 ≤ 8 ^ k * u := calc
    8 = 8 ^ 1 := by norm_num
    _ ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) hk
    _ ≤ 8 ^ k * u := by simpa using Nat.mul_le_mul_left (8 ^ k) hu
  have hm₂ : 8 ^ k * (2 * u) = 2 * (8 ^ k * u) := by ring
  have hn₈ : 8 ^ k * (8 * u) = 8 * (8 ^ k * u) := by ring
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, collatzIterate_alternating_affine k (8 * u) (by positivity),
    collatzIterate_alternating_affine k (2 * u) (by positivity), hbig, hsmall]

private theorem shortcutIterate_halvings (a k : ℕ) : shortcutStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 2 ^ (k + 1) * a = 2 ^ k * a + 2 ^ k * a := by rw [pow_succ]; ring
    have hstep : shortcutStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      rw [hw, shortcutStep, ite_eq_left ⟨2 ^ k * a, rfl⟩]
      omega
    rw [iterate_succ_apply, hstep, ih]

private theorem shortcutIterate_odd_affine {x y k : ℕ} (hx : ¬Even x)
    (ha : 3 * x + 1 = 2 ^ (k + 1) * y) : shortcutStep^[k + 1] x = y := by
  have hstep : shortcutStep x = 2 ^ k * y := by
    rw [shortcutStep, ite_eq_right hx, ha, pow_succ]
    have he : 2 ^ k * 2 * y = 2 * (2 ^ k * y) := by ring
    rw [he]
    omega
  rw [iterate_succ_apply, hstep, shortcutIterate_halvings]

private theorem shortcutIterate_alternating (k u : ℕ) (hu : 0 < u) :
    shortcutStep^[3 * k] (8 ^ k * u - 5) = 9 ^ k * u - 5 := by
  have hpair {v : ℕ} (hv : 0 < v) : shortcutStep^[3] (8 * v - 5) = 9 * v - 5 := by
    have hfirst : shortcutStep^[1] (8 * v - 5) = 12 * v - 7 :=
      shortcutIterate_odd_affine (k := 0) (by rw [Nat.even_iff]; omega) (by norm_num; omega)
    have hsecond : shortcutStep^[2] (12 * v - 7) = 9 * v - 5 :=
      shortcutIterate_odd_affine (k := 1) (by rw [Nat.even_iff]; omega) (by norm_num; omega)
    rw [show 3 = 2 + 1 by decide, iterate_add_apply, hfirst, hsecond]
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, iterate_add_apply]
    rw [show 8 ^ (k + 1) * u = 8 * (8 ^ k * u) by rw [pow_succ]; ring]
    rw [hpair (by positivity : 0 < 8 ^ k * u)]
    rw [show 9 * (8 ^ k * u) = 8 ^ k * (9 * u) by ring, ih (9 * u) (by positivity)]
    rw [pow_succ, mul_assoc]

/-- Exact shortcut merger clocks for the unit-preserving exit. The preceding
pair with the same time lag is still distinct. -/
theorem alternatingExit_mod32_shortcutClocks {k u : ℕ} (hu : 0 < u)
    (hmod : 9 ^ k * u % 32 = 29) :
    let m := 8 ^ k * (2 * u) - 5
    let n := 8 ^ k * (8 * u) - 5
    shortcutStep^[8 + 3 * k] n = shortcutStep^[6 + 3 * k] m ∧
      shortcutStep^[7 + 3 * k] n ≠ shortcutStep^[5 + 3 * k] m := by
  let w := 9 ^ k * u
  let b := 2 * w - 5
  let t := 6 * (w / 32) + 5
  have hw : w = 32 * (w / 32) + 29 := by
    change w % 32 = 29 at hmod
    omega
  have hb : 3 * b + 1 = 2 ^ 5 * t := by
    dsimp only [b, t]
    norm_num
    omega
  have hsmall : shortcutStep^[5] (9 ^ k * (2 * u) - 5) = t := by
    rw [show 9 ^ k * (2 * u) - 5 = b by dsimp [b, w]; ring_nf]
    exact shortcutIterate_odd_affine (k := 4) (by dsimp only [b]; rw [Nat.even_iff]; omega) hb
  have hbig : shortcutStep^[7] (9 ^ k * (8 * u) - 5) = 3 * t + 1 := by
    have hrepr : 9 ^ k * (8 * u) - 5 = 4 * b + 15 := by
      rw [show 9 ^ k * (8 * u) = 8 * w by dsimp [w]; ring]
      dsimp only [b]
      omega
    have hfirst : shortcutStep^[1] (4 * b + 15) = 6 * b + 23 :=
      shortcutIterate_odd_affine (k := 0) (by rw [Nat.even_iff]; omega) (by norm_num; omega)
    have hnext : shortcutStep^[6] (6 * b + 23) = 3 * t + 1 := by
      apply shortcutIterate_odd_affine (k := 5) (by rw [Nat.even_iff]; omega)
      norm_num at hb ⊢
      omega
    rw [hrepr, show 7 = 6 + 1 by decide, iterate_add_apply, hfirst, hnext]
  have heq : shortcutStep (3 * t + 1) = shortcutStep t := by
    have het : Even (3 * t + 1) := by dsimp only [t]; rw [Nat.even_iff]; omega
    have hot : ¬Even t := by dsimp only [t]; rw [Nat.even_iff]; omega
    simp [shortcutStep, het, hot]
  dsimp only
  constructor
  · rw [iterate_add_apply, iterate_add_apply, shortcutIterate_alternating k (8 * u) (by positivity),
      shortcutIterate_alternating k (2 * u) (by positivity), show 8 = 1 + 7 by decide,
      show 6 = 1 + 5 by decide, iterate_add_apply, iterate_add_apply, hbig, hsmall, iterate_one, heq]
  · rw [iterate_add_apply, iterate_add_apply, shortcutIterate_alternating k (8 * u) (by positivity),
      shortcutIterate_alternating k (2 * u) (by positivity), hbig, hsmall]
    omega

/-- An infinite family of unit-preserving mergers occurs after the largest
possible replay clock of the original parity word. -/
theorem alternatingExit_lateUnitMerger (r : ℕ) :
    let k := 4 * r + 1
    let m := 8 ^ k * 42 - 5
    let n := 8 ^ k * 168 - 5
    0 < m ∧ m < n ∧ m % 3 = 1 ∧ n % 3 = 1 ∧ n < 2 ^ (8 + 3 * k) ∧
      shortcutStep^[8 + 3 * k] n = shortcutStep^[6 + 3 * k] m ∧
      shortcutStep^[7 + 3 * k] n ≠ shortcutStep^[5 + 3 * k] m := by
  let k := 4 * r + 1
  have h₀ : Nat.ModEq 32 (9 ^ 4) 1 := by decide
  have hp : Nat.ModEq 32 ((9 ^ 4) ^ r) (1 ^ r) := h₀.pow r
  have hmod : 9 ^ k * 21 % 32 = 29 := by
    change 9 ^ (4 * r + 1) * 21 % 32 = 29
    rw [pow_add, pow_mul, Nat.mul_assoc, Nat.mul_mod]
    have he : ((9 ^ 4) ^ r) % 32 = 1 := by simpa [Nat.ModEq] using hp
    rw [he]
    decide
  have hsize : 8 ≤ 8 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 8) (show 1 ≤ k by dsimp [k]; omega)
  have hclock : 2 ^ (8 + 3 * k) = 256 * 8 ^ k := by rw [pow_add, pow_mul]; rfl
  have hpaths := alternatingExit_mod32_shortcutClocks (k := k) (u := 21) (by decide) hmod
  have bounds (a : ℕ) (ha : 8 ≤ a) :
      0 < a * 42 - 5 ∧ a * 42 - 5 < a * 168 - 5 ∧ (a * 42 - 5) % 3 = 1 ∧
        (a * 168 - 5) % 3 = 1 ∧ a * 168 - 5 < 256 * a := by
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hpos, hlt, hm, hn, hlate⟩ := bounds (8 ^ k) hsize
  exact ⟨hpos, hlt, hm, hn, hclock.symm ▸ hlate, hpaths⟩

/-- On an unbounded orbit the displayed merger is the first meeting with its
constructed companion. A different earlier lag would repeat a state. -/
theorem alternatingExit_lateUnitMerger_first_of_unbounded (r : ℕ) :
    let k := 4 * r + 1
    let m := 8 ^ k * 42 - 5
    let n := 8 ^ k * 168 - 5
    HasUnboundedOrbit n → ∀ i j : ℕ, i < 8 + 3 * k → shortcutStep^[i] n ≠ shortcutStep^[j] m := by
  let k := 4 * r + 1
  let m := 8 ^ k * 42 - 5
  let n := 8 ^ k * 168 - 5
  change HasUnboundedOrbit n → ∀ i j : ℕ, i < 8 + 3 * k → _
  intro hun i j hij h
  have hpair : shortcutStep^[8 + 3 * k] n = shortcutStep^[6 + 3 * k] m ∧
      shortcutStep^[7 + 3 * k] n ≠ shortcutStep^[5 + 3 * k] m :=
    (alternatingExit_lateUnitMerger r).2.2.2.2.2
  have hlag := (shortcutWitnessLags_eq hun h.symm hpair.1.symm).1
  have he₁ : (7 + 3 * k - i) + i = 7 + 3 * k := by omega
  have he₂ : (7 + 3 * k - i) + j = 5 + 3 * k := by omega
  apply hpair.2
  rw [← he₁, ← he₂, iterate_add_apply, iterate_add_apply, h]

/-- A representative of the late unit family is retained by the previous filters. -/
theorem alternatingExit_lateUnitMerger_survives : MixedShortcutCandidate 5505019 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold MixedResidueCandidate
    decide
  · unfold HasShortShortcutDescent
    decide
  · intro c hc
    have hall : (additionalShortcutMergers.all fun a => decide (5505019 % a.modulus ≠ a.residue))
        = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

end CollatzConjecture
