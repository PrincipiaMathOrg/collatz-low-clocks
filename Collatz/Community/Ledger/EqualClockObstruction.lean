import Collatz.Community.Ledger.ParityWordCount

/-!
# An odd gap in arrival times at `1` rules out every equal-clock meeting

If `T^[a] x = 1` and `T^[b] y = 1` with `b - a` odd, the two orbits end on the cycle `1, 2`
out of phase. So if they also differ at each clock `i < max a b`, then `T^[i] x ≠ T^[i] y`
for every `i` (`never_eq_clock`).

Instances: the first ten starts `B = 11026 + 18432 k` of the height-one tracker tile `(2,5)`
(`k = 0, 1, 2, 5, 6, 7, 8, 17, 18, 19`) whose arms `B` and `9B - 1` never meet at an equal
clock. So no equal-clock rule can close tile `(2,5)` as a whole.
-/

namespace CollatzConjecture.EqualClockObstruction

open CollatzConjecture.ParityWordCount

theorem iter_one (j : ℕ) : T^[2 * j] 1 = 1 ∧ T^[2 * j + 1] 1 = 2 := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
    have h0 : T^[2 * (j + 1)] 1 = 1 := by
      rw [e, Function.iterate_succ_apply', ih.2]; rfl
    refine ⟨h0, ?_⟩
    rw [Function.iterate_succ_apply', h0]; rfl

theorem iter_one_ne (d g : ℕ) (hg : g % 2 = 1) : T^[d + g] 1 ≠ T^[d] 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d <;> obtain ⟨h, rfl⟩ : ∃ h, g = 2 * h + 1 :=
    ⟨g / 2, by omega⟩
  · rw [show 2 * j + (2 * h + 1) = 2 * (j + h) + 1 by ring, (iter_one _).2, (iter_one _).1]
    decide
  · rw [show 2 * j + 1 + (2 * h + 1) = 2 * (j + h + 1) by ring, (iter_one _).1, (iter_one _).2]
    decide

theorem never_eq_clock_le {x y a b : ℕ} (ha : T^[a] x = 1) (hb : T^[b] y = 1) (hab : a ≤ b)
    (hodd : (b - a) % 2 = 1) (hpre : ∀ i < b, T^[i] x ≠ T^[i] y) (i : ℕ) :
    T^[i] x ≠ T^[i] y := by
  by_cases hi : i < b
  · exact hpre i hi
  · obtain ⟨d, rfl⟩ : ∃ d, i = d + b := ⟨i - b, by omega⟩
    have L : T^[d + b] x = T^[d + (b - a)] 1 := by
      rw [show d + b = (d + (b - a)) + a by omega, Function.iterate_add_apply, ha]
    have R : T^[d + b] y = T^[d] 1 := by rw [Function.iterate_add_apply, hb]
    rw [L, R]
    exact iter_one_ne d _ hodd

/-- Arrival at `1` at clocks of odd difference, and no earlier equal-clock coincidence, rule out
every equal-clock meeting. -/
theorem never_eq_clock {x y a b : ℕ} (ha : T^[a] x = 1) (hb : T^[b] y = 1)
    (hodd : (a + b) % 2 = 1) (hpre : ∀ i < max a b, T^[i] x ≠ T^[i] y) (i : ℕ) :
    T^[i] x ≠ T^[i] y := by
  rcases le_total a b with h | h
  · exact never_eq_clock_le ha hb h (by omega) (fun i hi => hpre i (by omega)) i
  · exact (never_eq_clock_le hb ha h (by omega)
      (fun i hi => (hpre i (by omega)).symm) i).symm

/-- Starts of tile `(2,5)` whose two arms never meet at an equal clock. -/
def tileB (k : ℕ) : ℕ := 11026 + 18432 * k

theorem tile_2_5_obstructed :
    ∀ k ∈ ([0, 1, 2, 5, 6, 7, 8, 17, 18, 19] : List ℕ),
      ∀ i, T^[i] (tileB k) ≠ T^[i] (9 * tileB k - 1) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact never_eq_clock (a := 66) (b := 93) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 50) (b := 69) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 65) (b := 206) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 93) (b := 150) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 60) (b := 109) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 133) (b := 76) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 84) (b := 111) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 112) (b := 63) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 39) (b := 128) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact never_eq_clock (a := 98) (b := 63) (by decide +kernel) (by decide +kernel) (by norm_num)
      (by decide +kernel)

end CollatzConjecture.EqualClockObstruction
