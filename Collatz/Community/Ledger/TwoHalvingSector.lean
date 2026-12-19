import Mathlib
import Collatz.Community.Ledger.OneHalvingSector

/-!
# The two-halving sector of the signed minus-five exit (S30, `N ≡ 1 mod 16`)

Setting of `PowerPairedEcho.residual`: `m + 5 = 2^(3h) u`, `N = 3^(2h) u`. Here
`N - 1 = 2^(i+4) v` with `v` odd, and `B = 3^(i+1) v`. The exits `N - 5` and `N - 7` reach
`3B - 1` and `B - 1` at the same clock `i + 4`, as in the one-halving sector.

* `two_meet`: if `B ≡ 3 mod 4`, then `m` and `m - 2` meet.
* `two_pair`: if `B = 4z + 1`, then `P m ↔ P (9z + 2)` and `P (m - 2) ↔ P z`.
* `two_residual`: at a first failure with `N ≡ 1 mod 16`, `P z` and `¬P (9z + 2)`.
* `odd_residual`: combined with `OneHalvingSector.residual`, at a first failure with
  `N ≡ 3 mod 4` or `N ≡ 1 mod 16` the gap-two comparison fails at some `z = (B - 1)/4`
  with `B = 3^j v`, `j ≥ 1`.

`PowerPairedEcho.residual` (core, not imported here) gives `N ≡ 1 mod 16` from `N ≡ 1 mod 4`
at a first failure, so with it `odd_residual` covers every odd `N`. The checkpoints are the
second disjunct `N = 1 + 2^(j+3) v`, `1 ≤ j`, of the private
`SignedFiveThreeHalving.shortExit_shortDeparture_checkpoints`. Note n-91b2812b46.
-/

namespace CollatzConjecture.TwoHalvingSector

open Function
open OneHalvingTower (exit_m exit_two merge_low three_le)
open OneHalvingSector (gap_low gap_high)

theorem two_five (i : ℕ) {v : ℕ} (hv : 0 < v) :
    shortcutStep^[i + 4] (2 ^ (i + 4) * v - 4) = 3 * (3 ^ (i + 1) * v) - 1 := by
  have hp : 0 < 2 ^ (i + 2) * v := Nat.mul_pos (by positivity) hv
  rw [show i + 4 = (i + 2) + 2 by ring, iterate_add_apply,
    show 2 ^ (i + 2 + 2) * v - 4 = 2 ^ 2 * (2 ^ (i + 2) * v - 1) by
      rw [show 2 ^ (i + 2 + 2) * v = 4 * (2 ^ (i + 2) * v) by ring]; omega,
    shortcutIterate_two_pow_mul, shortcutIterate_two_pow_mul_sub_one (i + 2) v,
    show 3 * (3 ^ (i + 1) * v) = 3 ^ (i + 2) * v by ring]

theorem four_steps {X : ℕ} (hX : 0 < X) : shortcutStep^[4] (16 * X - 6) = 3 * X - 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * X - 6)))) = 3 * X - 1
  have h1 : shortcutStep (16 * X - 6) = 8 * X - 3 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have h2 : shortcutStep (8 * X - 3) = 12 * X - 4 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
  have h3 : shortcutStep (12 * X - 4) = 6 * X - 2 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have h4 : shortcutStep (6 * X - 2) = 3 * X - 1 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  rw [h1, h2, h3, h4]

theorem two_seven (i : ℕ) {v : ℕ} (hv : 0 < v) :
    shortcutStep^[i + 4] (2 ^ (i + 4) * v - 6) = 3 ^ (i + 1) * v - 1 := by
  have hp : 0 < 2 ^ i * v := Nat.mul_pos (by positivity) hv
  rw [show i + 4 = i + 4 by rfl, iterate_add_apply,
    show 2 ^ (i + 4) * v = 16 * (2 ^ i * v) by ring, four_steps hp,
    show 3 * (2 ^ i * v) = 2 ^ i * (3 * v) by ring,
    shortcutIterate_two_pow_mul_sub_one i (3 * v),
    show 3 ^ i * (3 * v) = 3 ^ (i + 1) * v by ring]

theorem two_meet {m h u i v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (i + 4) * v + 1)
    (hB : (3 ^ (i + 1) * v) % 4 = 3) :
    shortcutStep^[2 + (i + 4) + 3 * h] m = shortcutStep^[2 + (i + 4) + 3 * h] (m - 2) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (i + 4) * v - 4 := by rw [exit_m hu g]; omega
  have e2 : shortcutStep^[3 * h] (m - 2) = 2 ^ (i + 4) * v - 6 := by
    rw [exit_two hu g]; omega
  simp only [iterate_add_apply, e1, e2, two_five i hv, two_seven i hv]
  exact merge_low hB

theorem two_pair {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u i v z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (g : m + 5 = 2 ^ (3 * h) * u) (hN : 3 ^ (2 * h) * u = 2 ^ (i + 4) * v + 1)
    (hz : 3 ^ (i + 1) * v = 4 * z + 1) : (P m ↔ P (9 * z + 2)) ∧ (P (m - 2) ↔ P z) := by
  have e1 : shortcutStep^[3 * h] m = 2 ^ (i + 4) * v - 4 := by rw [exit_m hu g]; omega
  have e2 : shortcutStep^[3 * h] (m - 2) = 2 ^ (i + 4) * v - 6 := by
    rw [exit_two hu g]; omega
  constructor
  · apply invariantLabel_of_iterate_eq f (k := 2 + (i + 4) + 3 * h)
    simp only [iterate_add_apply, e1, two_five i hv, hz]
    exact gap_high
  · apply invariantLabel_of_iterate_eq f (k := 2 + (i + 4) + 3 * h)
    simp only [iterate_add_apply, e2, two_seven i hv, hz]
    rw [show 4 * z + 1 - 1 = 4 * z by omega]
    exact gap_low

/-- **The two-halving residual.** -/
theorem two_residual {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u)
    (c : (3 ^ (2 * h) * u) % 16 = 1) (missing : ¬P m)
    (early : ∀ y, 0 < y → y < m → P y) :
    ∃ i v z, v % 2 = 1 ∧ 3 ^ (2 * h) * u = 2 ^ (i + 4) * v + 1 ∧
      3 ^ (i + 1) * v = 4 * z + 1 ∧ P z ∧ ¬P (9 * z + 2) := by
  obtain ⟨m3, n9⟩ := three_le hh hu g
  obtain ⟨K, v, hv, hK⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 ^ (2 * h) * u - 1) (by omega)
  have hv1 : v % 2 = 1 := Nat.odd_iff.mp hv
  have K4 : 4 ≤ K := by
    by_contra hlt
    interval_cases K <;> simp at hK <;> omega
  obtain ⟨i, rfl⟩ : ∃ i, K = i + 4 := ⟨K - 4, by omega⟩
  have hN : 3 ^ (2 * h) * u = 2 ^ (i + 4) * v + 1 := by omega
  have hB : (3 ^ (i + 1) * v) % 4 = 1 ∨ (3 ^ (i + 1) * v) % 4 = 3 := by
    have : (3 ^ (i + 1) * v) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hv1]
    omega
  rcases hB with hB | hB
  · have hz : 3 ^ (i + 1) * v = 4 * ((3 ^ (i + 1) * v) / 4) + 1 := by omega
    obtain ⟨p1, p2⟩ := two_pair f hu (by omega) g hN hz
    exact ⟨i, v, (3 ^ (i + 1) * v) / 4, hv1, hN, hz, p2.mp (early _ (by omega) (by omega)),
      fun hp => missing (p1.mpr hp)⟩
  · exfalso
    apply missing
    rw [invariantLabel_of_meet f (two_meet hu (by omega) g hN hB)]
    exact early _ (by omega) (by omega)

/-- **Both short sectors.** At a first failure whose exit is `N ≡ 3 mod 4` or
`N ≡ 1 mod 16`, the gap-two comparison fails at `z` with `4z + 1 = 3^j v`, `v` odd. -/
theorem odd_residual {P : ℕ → Prop} (f : ∀ n, P n ↔ P (shortcutStep n))
    {m h u : ℕ} (hh : 1 ≤ h) (hu : 0 < u) (g : m + 5 = 2 ^ (3 * h) * u)
    (c : (3 ^ (2 * h) * u) % 4 = 3 ∨ (3 ^ (2 * h) * u) % 16 = 1) (missing : ¬P m)
    (early : ∀ y, 0 < y → y < m → P y) :
    ∃ j v z, v % 2 = 1 ∧ 3 ^ j * v = 4 * z + 1 ∧ P z ∧ ¬P (9 * z + 2) := by
  rcases c with c | c
  · obtain ⟨k, s, z, hs, -, hz, pz, nz, -⟩ := OneHalvingSector.residual f hh hu g c missing early
    exact ⟨k, s, z, hs, hz, pz, nz⟩
  · obtain ⟨i, v, z, hv, -, hz, pz, nz⟩ := two_residual f hh hu g c missing early
    exact ⟨i + 1, v, z, hv, hz, pz, nz⟩

#print axioms two_five
#print axioms four_steps
#print axioms two_seven
#print axioms two_meet
#print axioms two_pair
#print axioms two_residual
#print axioms odd_residual

end CollatzConjecture.TwoHalvingSector
