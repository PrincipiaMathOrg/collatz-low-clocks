import Collatz.Community.Ledger.EvenCoverActualParent
import Collatz.Community.Ledger.ThreeRow224TowerNormalForm

/-! # Row 224 height 6: the callback on the half `3^V w ≡ 3 (mod 4)` of every shell

Row-224 parent `B = 244 + 288 k` at height 6: `56 + 72 k = 2^6 q`, so `B = 20 + 256 q`, `q ≡ 2 (mod 9)`.
Shell coordinate `81 q + 7 = 2^V w`, `w` odd, `V ≥ 1` (so `q` is odd).

* `T^[4] B = 4 + 48 q =: n`, with `n ≡ 1 (mod 9)` and `0 < n`;
* `T^[9] (9 B - 1) = 3 · 2^(V-1) w - 1` and `T^[5] (9 n - 1) = 9 · 2^(V-1) w - 1`;
* the all-odd run (`ThreeRow224TowerNormalForm.odd_run`) gives `T^[8+V] (9B-1) = 3^V w - 1` and
  `T^[4+V] (9n-1) = 3^(V+1) w - 1`;
* when `3^V w ≡ 3 (mod 4)` both reach `(3^(V+1) w - 1)/4` after two more steps.

So `P B ↔ P n ↔ P (9 n - 1) ↔ P (9 B - 1)`, the middle step from the agreement below `B` at the
helper `n = 4 + 48 q`, under the rank comparison `hW` (kept as a hypothesis here).
Mathematics: @erichou (n-efe552b8e5 sections 2-3, Lean plan section 8; price in n-f3a4c72348).
Reusable one-helper half for the gate-list leaves of lean-dfca2bd29cdf (helper `(3B+4)/16`, see `helper_eq`).
-/

namespace CollatzConjecture.Row224HeightSixNearHalf

open Function
open ThreeRow224TowerNormalForm (ss_even ss_odd odd_run iter_label)

/-- Four forced steps on the lower arm: `T^[4] (20 + 256 q) = 4 + 48 q`. -/
theorem lower_four (q : ℕ) : shortcutStep^[4] (20 + 256 * q) = 4 + 48 * q := by
  have h1 : shortcutStep (20 + 256 * q) = 10 + 128 * q := by
    rw [ss_even _ (by omega)]; omega
  have h2 : shortcutStep (10 + 128 * q) = 5 + 64 * q := by
    rw [ss_even _ (by omega)]; omega
  have h3 : shortcutStep (5 + 64 * q) = 8 + 96 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h4 : shortcutStep (8 + 96 * q) = 4 + 48 * q := by
    rw [ss_even _ (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, h4]

/-- Nine forced steps on the upper arm (for odd `q`): `T^[9] (179 + 2304 q) = (19 + 243 q)/2`. -/
theorem upper_nine (q : ℕ) (hq : q % 2 = 1) :
    shortcutStep^[9] (179 + 2304 * q) = (19 + 243 * q) / 2 := by
  have h1 : shortcutStep (179 + 2304 * q) = 269 + 3456 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h2 : shortcutStep (269 + 3456 * q) = 404 + 5184 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h3 : shortcutStep (404 + 5184 * q) = 202 + 2592 * q := by
    rw [ss_even _ (by omega)]; omega
  have h4 : shortcutStep (202 + 2592 * q) = 101 + 1296 * q := by
    rw [ss_even _ (by omega)]; omega
  have h5 : shortcutStep (101 + 1296 * q) = 152 + 1944 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h6 : shortcutStep (152 + 1944 * q) = 76 + 972 * q := by
    rw [ss_even _ (by omega)]; omega
  have h7 : shortcutStep (76 + 972 * q) = 38 + 486 * q := by
    rw [ss_even _ (by omega)]; omega
  have h8 : shortcutStep (38 + 486 * q) = 19 + 243 * q := by
    rw [ss_even _ (by omega)]; omega
  have h9 : shortcutStep (19 + 243 * q) = (19 + 243 * q) / 2 := by
    rw [ss_even _ (by omega)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Five forced steps from the helper's partner (for odd `q`):
`T^[5] (35 + 432 q) = (61 + 729 q)/2`. -/
theorem helper_five (q : ℕ) (hq : q % 2 = 1) :
    shortcutStep^[5] (35 + 432 * q) = (61 + 729 * q) / 2 := by
  have h1 : shortcutStep (35 + 432 * q) = 53 + 648 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h2 : shortcutStep (53 + 648 * q) = 80 + 972 * q := by
    rw [ss_odd _ (by omega)]; omega
  have h3 : shortcutStep (80 + 972 * q) = 40 + 486 * q := by
    rw [ss_even _ (by omega)]; omega
  have h4 : shortcutStep (40 + 486 * q) = 20 + 243 * q := by
    rw [ss_even _ (by omega)]; omega
  have h5 : shortcutStep (20 + 243 * q) = (61 + 729 * q) / 2 := by
    rw [ss_odd _ (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5]

/-- The meeting: if `Z ≡ 3 (mod 4)`, then `T^[2] (Z - 1) = T^[2] (3 Z - 1) = (3 Z - 1)/4`. -/
theorem meet_two (Z : ℕ) (hz : Z % 4 = 3) :
    shortcutStep^[2] (Z - 1) = (3 * Z - 1) / 4 ∧ shortcutStep^[2] (3 * Z - 1) = (3 * Z - 1) / 4 := by
  have a1 : shortcutStep (Z - 1) = (Z - 1) / 2 := ss_even _ (by omega)
  have a2 : shortcutStep ((Z - 1) / 2) = (3 * Z - 1) / 4 := by
    rw [ss_odd _ (by omega)]; omega
  have b1 : shortcutStep (3 * Z - 1) = (3 * Z - 1) / 2 := ss_even _ (by omega)
  have b2 : shortcutStep ((3 * Z - 1) / 2) = (3 * Z - 1) / 4 := by
    rw [ss_even _ (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  exact ⟨by rw [a1, a2], by rw [b1, b2]⟩

/-- The helper is `(3 B + 4) / 16`: `16 (4 + 48 q) = 3 (244 + 288 k) + 4` on height 6. -/
theorem helper_eq (k q : ℕ) (hB : 56 + 72 * k = 2 ^ 6 * q) :
    16 * (4 + 48 * q) = 3 * (244 + 288 * k) + 4 := by
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num] at hB
  omega

/-- **Row 224, height 6, near half.** On every shell `81 q + 7 = 2^V w` (`w` odd, `V ≥ 1`) with
`3^V w ≡ 3 (mod 4)`, the callback `P B ↔ P (9 B - 1)` at `B = 244 + 288 k` follows from the
agreement below `B` at the single helper `4 + 48 q`, given its rank is lower. -/
theorem q224_height6_near {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (k q V w : ℕ)
    (hB : 56 + 72 * k = 2 ^ 6 * q) (hx : 81 * q + 7 = 2 ^ V * w) (hw : w % 2 = 1) (hV : 1 ≤ V)
    (hz : (3 ^ V * w) % 4 = 3)
    (hW : EvenCoverActualParent.W (4 + 48 * q) < EvenCoverActualParent.W (244 + 288 * k))
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (244 + 288 * k)) :
    P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1) := by
  rw [show (2 : ℕ) ^ 6 = 64 by norm_num] at hB
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  have hw0 : 0 < w := by omega
  -- the shell value `M = 2^v w`
  have hM : 81 * q + 7 = 2 * (2 ^ v * w) := by rw [hx]; ring
  have hq : q % 2 = 1 := by omega
  have hq9 : q % 9 = 2 := by omega
  have eB : 244 + 288 * k = 20 + 256 * q := by omega
  have eU : 9 * (244 + 288 * k) - 1 = 179 + 2304 * q := by omega
  have eN : 9 * (4 + 48 * q) - 1 = 35 + 432 * q := by omega
  -- the two arms after the forced prefixes, as odd runs of length `v`
  have u9 : (19 + 243 * q) / 2 = 2 ^ v * (3 * w) - 1 := by
    have : 2 ^ v * (3 * w) = 3 * (2 ^ v * w) := by ring
    rw [this]; omega
  have n5 : (61 + 729 * q) / 2 = 2 ^ v * (9 * w) - 1 := by
    have : 2 ^ v * (9 * w) = 9 * (2 ^ v * w) := by ring
    rw [this]; omega
  have rU : shortcutStep^[v] (2 ^ v * (3 * w) - 1) = 3 ^ (v + 1) * w - 1 := by
    rw [odd_run v _ (by omega), show 3 ^ v * (3 * w) = 3 ^ (v + 1) * w by ring]
  have rN : shortcutStep^[v] (2 ^ v * (9 * w) - 1) = 3 * (3 ^ (v + 1) * w) - 1 := by
    rw [odd_run v _ (by omega), show 3 ^ v * (9 * w) = 3 * (3 ^ (v + 1) * w) by ring]
  obtain ⟨m1, m2⟩ := meet_two (3 ^ (v + 1) * w) hz
  -- chain
  have hn : P (4 + 48 * q) ↔ P (9 * (4 + 48 * q) - 1) :=
    below (4 + 48 * q) (by omega) (by omega) hW
  have lowB : P (244 + 288 * k) ↔ P (4 + 48 * q) := by
    rw [iter_label inv 4 (244 + 288 * k), eB, lower_four]
  have upB : P (9 * (244 + 288 * k) - 1) ↔ P ((3 * (3 ^ (v + 1) * w) - 1) / 4) := by
    rw [iter_label inv (2 + v + 9) (9 * (244 + 288 * k) - 1), Function.iterate_add_apply,
      Function.iterate_add_apply, eU, upper_nine q hq, u9, rU, m1]
  have upN : P (9 * (4 + 48 * q) - 1) ↔ P ((3 * (3 ^ (v + 1) * w) - 1) / 4) := by
    rw [iter_label inv (2 + v + 5) (9 * (4 + 48 * q) - 1), Function.iterate_add_apply,
      Function.iterate_add_apply, eN, helper_five q hq, n5, rN, m2]
  exact lowB.trans (hn.trans (upN.trans upB.symm))

#print axioms q224_height6_near

end CollatzConjecture.Row224HeightSixNearHalf
