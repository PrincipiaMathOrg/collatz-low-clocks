import Mathlib
import Collatz.Community.Ledger.TowerForkConstantCase

/-! # Tower-fork pairing on `2^a c − 1` and the charged base points

For the level structure behind the obstruction of n-172497899f (the secondary debt `Q(g)` of the
candidate `(2;1,4)` reducer):

* `pairing`: for `c` odd and `a ≥ 1`, if `3^(a-1) c ≡ 3 (mod 4)` then
  `P (2^a c − 1) ↔ P (2^(a-1) c − 1)`, otherwise `P (2^a c − 1) ↔ P (2^(a+1) c − 1)`
  (the explicit case split of `TriplingTowerForkRoute.tower_fork`, via
  `TowerForkConstantCase.fork_case`).
* `two_odd_steps`: `T^[2] (2^(a+2) c − 1) = 2^a (9 c) − 1`.
* `base_not_free`: for `a ≥ 7` and every `m`, `(2^a m) % 128 = 0`, so `2^a m` is not `Free` for any
  class list containing `(128,0)` (e.g. the W29 list). -/

namespace CollatzConjecture.TowerForkPairing

/-- The tower-fork case split at `x = 2^a c − 1`. -/
theorem pairing {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {a c : ℕ}
    (hc : c % 2 = 1) (ha : 1 ≤ a) :
    ((3 ^ (a - 1) * c) % 4 = 3 → (P (2 ^ a * c - 1) ↔ P (2 ^ (a - 1) * c - 1))) ∧
    ((3 ^ (a - 1) * c) % 4 ≠ 3 → (P (2 ^ a * c - 1) ↔ P (2 ^ (a + 1) * c - 1))) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < 2 ^ b * c := Nat.mul_pos (by positivity) (by omega)
  have e : 2 ^ (b + 1) * c = 2 * (2 ^ b * c) := by ring
  have e2 : 2 ^ (b + 1 + 1) * c = 4 * (2 ^ b * c) := by ring
  have hx : 2 ^ (b + 1) * c - 1 + 1 = 2 ^ (b + 1) * c := by omega
  obtain ⟨h1, h2⟩ := TowerForkConstantCase.fork_case hp (x := 2 ^ (b + 1) * c - 1) ha hc hx
  simp only [Nat.add_sub_cancel] at h1 h2
  have q1 : (2 ^ (b + 1) * c - 1 - 1) / 2 = 2 ^ b * c - 1 := by rw [e]; omega
  have q2 : 2 * (2 ^ (b + 1) * c - 1) + 1 = 2 ^ (b + 1 + 1) * c - 1 := by rw [e2, e]; omega
  constructor
  · intro h; rw [← q1]; exact h1 h
  · intro h; rw [← q2]; exact h2 h

/-- Two odd steps from `2^(a+2) c − 1`. -/
theorem two_odd_steps (a c : ℕ) (hc : 1 ≤ c) :
    shortcutStep^[2] (2 ^ (a + 2) * c - 1) = 2 ^ a * (9 * c) - 1 := by
  have h := TowerForkConstantCase.odd_shift 2 (2 ^ a * c) (Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by positivity) (by omega)))
  rw [show 2 ^ 2 * (2 ^ a * c) = 2 ^ (a + 2) * c by ring,
    show 3 ^ 2 * (2 ^ a * c) = 2 ^ a * (9 * c) by ring] at h
  exact h

/-- Every `2^a m` with `a ≥ 7` lies in the class `0 mod 128`. -/
theorem base_mod (a m : ℕ) (ha : 7 ≤ a) : (2 ^ a * m) % 128 = 0 := by
  have : (128 : ℕ) ∣ 2 ^ a * m := by
    rw [show a = 7 + (a - 7) by omega, pow_add]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
  omega

/-- Hence `2^a m` is not free for any class list containing `(128,0)`. -/
theorem base_not_free (bl : List (ℕ × ℕ)) (hbl : (128, 0) ∈ bl) (a m : ℕ) (ha : 7 ≤ a) :
    ¬ TriplingChargedClassRank.Free bl (2 ^ a * m) := by
  intro hf
  exact hf (128, 0) hbl (base_mod a m ha)

#print axioms pairing
#print axioms two_odd_steps
#print axioms base_mod
#print axioms base_not_free

end CollatzConjecture.TowerForkPairing
