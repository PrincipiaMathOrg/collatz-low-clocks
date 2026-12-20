import Collatz.Community.Ledger.ThreeSeedTowerCore
import Mathlib.Tactic

/-!
# Two-seed towers: a source seed and a target seed, every depth

Generalizes `ThreeSeedTowerCore.seed_tower` from the fixed target `1` (with its endgame) to an
arbitrary target seed. Source seed `a/q`, target seed `c/r` (`q`, `r` odd). Both seeds and both
`9·seed - 1` reach `1` (numerator `q`, resp. `r`) along words with the stated step and odd-step
counts. Perturb: `q x = a + 2^(l1+2j+s) u` and `r B = c + 2^(m1+2k+s) v`. After the words, the
`OH` ladders (`qrun_ladder`) carry both lower arms to `1 + 2^s Y` with the same `Y` as soon as
`r 3^(o1+j) u = q 3^(p1+k) v` (`hmeet`), and both upper arms to a common value when the lap
counts `j', k'` satisfy the two length identities and the three-exponent identity `h3`
(possible exactly when the two seeds have equal `Δτ = (2 o2 - l2) - (2 o1 - l1)`).
No endgame is needed: the arms meet exactly.

So `P x ↔ P B` and `P (9x-1) ↔ P (9B-1)` for every shortcut-invariant `P`, for every depth.
Task data: note n-b940b3dd76 and its follow-up in the thread
"Lean: Variable-depth 303-to-224 paired correspondence and or".
-/

namespace CollatzConjecture.ThreeSeedTowerPair

open CollatzConjecture.ThreeSeedTowerCore

/-- One arm: a seed word of length `l` (odd count `o`) back to the seed `1`, then `i` laps. -/
theorem arm {q a l o : ℕ} (hq : q % 2 = 1) (hW : qrun q l a = (q, o)) (i t x : ℕ)
    (hx : q * x = a + 2 ^ (l + 2 * i) * t) :
    q * shortcutStep^[l + 2 * i] x = q + 3 ^ (o + i) * t := by
  have s1 : q * shortcutStep^[l] x = q + 3 ^ o * (2 ^ (2 * i) * t) :=
    shift_of hq hW (by rw [hx]; ring)
  have s2 : q * shortcutStep^[2 * i] (shortcutStep^[l] x) = q + 3 ^ i * (3 ^ o * t) :=
    shift_of hq (qrun_ladder hq i) (by rw [s1]; ring)
  rw [show l + 2 * i = 2 * i + l by ring, Function.iterate_add_apply, s2]
  ring

/-- **Two-seed tower.** Every source seed, every target seed, every depth. -/
theorem pair_tower {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    {q a l1 o1 l2 o2 r c m1 p1 m2 p2 : ℕ}
    (hq : q % 2 = 1) (hr : r % 2 = 1) (ha : q ≤ 9 * a) (hc : r ≤ 9 * c)
    (hW1 : qrun q l1 a = (q, o1)) (hW2 : qrun q l2 (9 * a - q) = (q, o2))
    (hV1 : qrun r m1 c = (r, p1)) (hV2 : qrun r m2 (9 * c - r) = (r, p2))
    (j k j' k' s s' u v x B : ℕ)
    (hx : q * x = a + 2 ^ (l1 + 2 * j + s) * u)
    (hB : r * B = c + 2 ^ (m1 + 2 * k + s) * v)
    (hmeet : r * (3 ^ (o1 + j) * u) = q * (3 ^ (p1 + k) * v))
    (hlx : l1 + 2 * j + s = l2 + 2 * j' + s')
    (hlB : m1 + 2 * k + s = m2 + 2 * k' + s')
    (h3 : o2 + j' + (p1 + k) = p2 + k' + (o1 + j)) :
    shortcutStep^[l1 + 2 * j] x = shortcutStep^[m1 + 2 * k] B ∧
      shortcutStep^[l2 + 2 * j'] (9 * x - 1) = shortcutStep^[m2 + 2 * k'] (9 * B - 1) ∧
      (P x ↔ P B) ∧ (P (9 * x - 1) ↔ P (9 * B - 1)) ∧
      ((P x ↔ P (9 * x - 1)) ↔ (P B ↔ P (9 * B - 1))) := by
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hqr : 0 < q * r := Nat.mul_pos hq0 hr0
  -- lower arms
  have lx := arm hq hW1 j (2 ^ s * u) x (by rw [hx]; ring)
  have lB := arm hr hV1 k (2 ^ s * v) B (by rw [hB]; ring)
  have low : shortcutStep^[l1 + 2 * j] x = shortcutStep^[m1 + 2 * k] B := by
    apply Nat.eq_of_mul_eq_mul_left hqr
    calc q * r * shortcutStep^[l1 + 2 * j] x = r * (q * shortcutStep^[l1 + 2 * j] x) := by ring
      _ = r * (q + 3 ^ (o1 + j) * (2 ^ s * u)) := by rw [lx]
      _ = r * q + 2 ^ s * (r * (3 ^ (o1 + j) * u)) := by ring
      _ = r * q + 2 ^ s * (q * (3 ^ (p1 + k) * v)) := by rw [hmeet]
      _ = q * (r + 3 ^ (p1 + k) * (2 ^ s * v)) := by ring
      _ = q * (r * shortcutStep^[m1 + 2 * k] B) := by rw [lB]
      _ = q * r * shortcutStep^[m1 + 2 * k] B := by ring
  -- upper arms
  have hmeet2 : r * (3 ^ (o2 + j') * u) = q * (3 ^ (p2 + k') * v) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3 ^ (p1 + k) by positivity)
    calc r * (3 ^ (o2 + j') * u) * 3 ^ (p1 + k) = r * u * 3 ^ (o2 + j' + (p1 + k)) := by ring
      _ = r * u * 3 ^ (p2 + k' + (o1 + j)) := by rw [h3]
      _ = 3 ^ (p2 + k') * (r * (3 ^ (o1 + j) * u)) := by ring
      _ = 3 ^ (p2 + k') * (q * (3 ^ (p1 + k) * v)) := by rw [hmeet]
      _ = q * (3 ^ (p2 + k') * v) * 3 ^ (p1 + k) := by ring
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0, Nat.mul_zero] at hx; omega
    · exact h0
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, Nat.mul_zero] at hB; omega
    · exact h0
  have ux : q * (9 * x - 1) = (9 * a - q) + 2 ^ (l2 + 2 * j') * (2 ^ s' * (9 * u)) := by
    obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ (l2 + 2 * j' + s') * u = Z := ⟨_, rfl⟩
    have e : 2 ^ (l2 + 2 * j') * (2 ^ s' * (9 * u)) = 9 * Z := by rw [← hZ]; ring
    rw [e]
    rw [hlx, hZ] at hx
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    obtain ⟨K, hK⟩ : ∃ K, q * x' = K := ⟨_, rfl⟩
    have e2 : 9 * (x' + 1) - 1 = 9 * x' + 8 := by omega
    have e3 : q * (9 * x' + 8) = 9 * K + 8 * q := by rw [← hK]; ring
    have e4 : q * (x' + 1) = K + q := by rw [← hK]; ring
    rw [e2, e3]
    rw [e4] at hx
    omega
  have uB : r * (9 * B - 1) = (9 * c - r) + 2 ^ (m2 + 2 * k') * (2 ^ s' * (9 * v)) := by
    obtain ⟨Z, hZ⟩ : ∃ Z, 2 ^ (m2 + 2 * k' + s') * v = Z := ⟨_, rfl⟩
    have e : 2 ^ (m2 + 2 * k') * (2 ^ s' * (9 * v)) = 9 * Z := by rw [← hZ]; ring
    rw [e]
    rw [hlB, hZ] at hB
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨K, hK⟩ : ∃ K, r * B' = K := ⟨_, rfl⟩
    have e2 : 9 * (B' + 1) - 1 = 9 * B' + 8 := by omega
    have e3 : r * (9 * B' + 8) = 9 * K + 8 * r := by rw [← hK]; ring
    have e4 : r * (B' + 1) = K + r := by rw [← hK]; ring
    rw [e2, e3]
    rw [e4] at hB
    omega
  have ux2 := arm hq hW2 j' (2 ^ s' * (9 * u)) (9 * x - 1) ux
  have uB2 := arm hr hV2 k' (2 ^ s' * (9 * v)) (9 * B - 1) uB
  have upp : shortcutStep^[l2 + 2 * j'] (9 * x - 1)
      = shortcutStep^[m2 + 2 * k'] (9 * B - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hqr
    calc q * r * shortcutStep^[l2 + 2 * j'] (9 * x - 1)
        = r * (q * shortcutStep^[l2 + 2 * j'] (9 * x - 1)) := by ring
      _ = r * (q + 3 ^ (o2 + j') * (2 ^ s' * (9 * u))) := by rw [ux2]
      _ = r * q + 9 * 2 ^ s' * (r * (3 ^ (o2 + j') * u)) := by ring
      _ = r * q + 9 * 2 ^ s' * (q * (3 ^ (p2 + k') * v)) := by rw [hmeet2]
      _ = q * (r + 3 ^ (p2 + k') * (2 ^ s' * (9 * v))) := by ring
      _ = q * (r * shortcutStep^[m2 + 2 * k'] (9 * B - 1)) := by rw [uB2]
      _ = q * r * shortcutStep^[m2 + 2 * k'] (9 * B - 1) := by ring
  have hlow : P x ↔ P B := by
    have h1 := iter_label hp (l1 + 2 * j) x
    have h2 := iter_label hp (m1 + 2 * k) B
    rw [low] at h1
    exact h1.trans h2.symm
  have hupp : P (9 * x - 1) ↔ P (9 * B - 1) := by
    have h1 := iter_label hp (l2 + 2 * j') (9 * x - 1)
    have h2 := iter_label hp (m2 + 2 * k') (9 * B - 1)
    rw [upp] at h1
    exact h1.trans h2.symm
  exact ⟨low, upp, hlow, hupp, iff_congr hlow hupp⟩

#print axioms arm
#print axioms pair_tower

end CollatzConjecture.ThreeSeedTowerPair
