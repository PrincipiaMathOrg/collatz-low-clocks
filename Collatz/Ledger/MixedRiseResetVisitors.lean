import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact

/-! An exact side visitor from a pure rise followed by a mixed reset. -/

namespace CollatzConjecture

open Function

private theorem mixedRise_allOdd (r m : ℕ) (hm : 0 < m) :
    shortcutStep^[r] (2 ^ r * m - 1) = 3 ^ r * m - 1 := by
  have hpos : 0 < 2 ^ r * m := by positivity
  have hn : 2 ^ r * m - 1 + 1 = 2 ^ r * m := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix r (2 ^ r * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ r * (2 ^ r * m) = 2 ^ r * (3 ^ r * m) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ r) h
  omega

/-- The fixed suffix pair reaches one odd contact through different parents. -/
theorem mixedRiseReset_suffixFork (k : ℕ) :
    shortcutStep^[6] (632 + 1024 * k) = 269 + 432 * k ∧
    shortcutStep^[8] (5696 + 9216 * k) = 67 + 108 * k ∧
    shortcutStep^[9] (632 + 1024 * k) = 101 + 162 * k ∧
    shortcutStep^[9] (5696 + 9216 * k) = 101 + 162 * k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 632 + 1024 * k = 632 + 2 ^ 6 * (16 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[6] 632 = 269 by decide,
      show shortcutSlope 6 632 = 27 by decide]
    ring
  · rw [show 5696 + 9216 * k = 5696 + 2 ^ 8 * (36 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[8] 5696 = 67 by decide,
      show shortcutSlope 8 5696 = 3 by decide]
    ring
  · rw [show 632 + 1024 * k = 632 + 2 ^ 9 * (2 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 632 = 101 by decide,
      show shortcutSlope 9 632 = 81 by decide]
    ring
  · rw [show 5696 + 9216 * k = 5696 + 2 ^ 9 * (18 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[9] 5696 = 101 by decide,
      show shortcutSlope 9 5696 = 9 by decide]
    ring

/-- The alternate origin comes from four times the earlier shifted old start. -/
theorem mixedRiseReset_visitor {r m : ℕ} (hm : 0 < m)
    (hgate : 3 ^ r * m % 1024 = 633) :
    let a := 2 ^ r * m - 1
    let x := 2 ^ (r + 2) * m - 1
    let k := (3 ^ r * m) / 1024
    x = 4 * a + 3 ∧ Odd x ∧ x % 3 = a % 3 ∧
      shortcutStep^[r + 6] a = 269 + 432 * k ∧
      shortcutStep^[(r + 2) + 8] x = 67 + 108 * k ∧
      shortcutStep^[r + 9] a = 101 + 162 * k ∧
      shortcutStep^[(r + 2) + 9] x = 101 + 162 * k := by
  let k := (3 ^ r * m) / 1024
  have hk : 3 ^ r * m = 633 + 1024 * k := by dsimp [k]; omega
  have hpos : 0 < 2 ^ r * m := by positivity
  have hmul : 2 ^ (r + 2) * m = 4 * (2 ^ r * m) := by rw [pow_add]; ring
  have hx : 2 ^ (r + 2) * m - 1 = 4 * (2 ^ r * m - 1) + 3 := by omega
  have hOld : shortcutStep^[r] (2 ^ r * m - 1) = 632 + 1024 * k := by
    rw [mixedRise_allOdd r m hm, hk]
    omega
  have hSide : shortcutStep^[r + 2] (2 ^ (r + 2) * m - 1) = 5696 + 9216 * k := by
    rw [mixedRise_allOdd (r + 2) m hm, pow_add,
      show 3 ^ r * 3 ^ 2 * m = 9 * (3 ^ r * m) by ring, hk]
    omega
  obtain ⟨hp, hq, ha, hc⟩ := mixedRiseReset_suffixFork k
  refine ⟨hx, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [hx, Nat.odd_iff]
    omega
  · rw [Nat.add_comm, iterate_add_apply, hOld, hp]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hq]
  · rw [Nat.add_comm, iterate_add_apply, hOld, ha]
  · rw [Nat.add_comm, iterate_add_apply, hSide, hc]

/-- At an unbounded contact, neither prefix has already joined the other. -/
theorem mixedRiseReset_firstContact {r m : ℕ} (hm : 0 < m)
    (hgate : 3 ^ r * m % 1024 = 633)
    (hescape : HasUnboundedOrbit (101 + 162 * ((3 ^ r * m) / 1024))) :
    ∀ i < r + 9, ∀ l < (r + 2) + 9,
      shortcutStep^[i] (2 ^ r * m - 1) ≠ shortcutStep^[l] (2 ^ (r + 2) * m - 1) := by
  let k := (3 ^ r * m) / 1024
  obtain ⟨_, _, _, hp, hq, _, _⟩ := mixedRiseReset_visitor hm hgate
  have hp' : Odd (269 + 432 * k) := by rw [Nat.odd_iff]; omega
  have hq' : Odd (67 + 108 * k) := by rw [Nat.odd_iff]; omega
  have hne : 67 + 108 * k ≠ 269 + 432 * k := by omega
  have he : 3 * (67 + 108 * k) + 1 = 2 ^ (0 + 1) * (101 + 162 * k) := by ring
  have hf : 3 * (269 + 432 * k) + 1 = 2 ^ (2 + 1) * (101 + 162 * k) := by ring
  have h := shortcutFork_firstContact_of_independent_prefixes hq' hp' hne hescape
    hq hp he hf (by decide)
  intro i hi l hl
  exact (h.2.2 l (by omega) i (by omega)).symm

#print axioms mixedRiseReset_suffixFork
#print axioms mixedRiseReset_visitor
#print axioms mixedRiseReset_firstContact

end CollatzConjecture
