import Mathlib
import Collatz.Ledger.CycleRealization
import Collatz.Community.Ledger.CollatzCyclePeriodTwoPow27

/-! # Integral cycle words with at most `15600` odd steps

`IntegralCycleWordExclusion` (`CycleBridge`) asks that every positive word with positive
denominator and integral root have root `1`. This file settles all words of length `≤ 15600`.

* `affineWord_prod`: along an affine word whose orbit stays `≥ m`,
  `2^sum · y · m^length ≤ (3m+1)^length · x`.
* `cycleRoot_eq_one_of_length_le`: a word of length `≤ 15600` with integral root has root `1`.
  Its realized cycle (`CycleRealization`) lies above `2^27` (`CollatzCyclePeriodTwoPow27.collatz_gt`),
  so `3^l < 2^s ≤ ((3m+1)/m)^l` with `m = 2^27 + 1`, which the product certificates
  (`CollatzCyclePeriodTwoPow27.numeric_all`, `CycleProductTwoPow27.numeric_odd`) exclude.
* `integralCycleWordExclusion_of_length_ge`: it suffices to exclude nontrivial integral roots of
  words with at least `15601` odd steps. -/

namespace CollatzConjecture.CycleWordShortExclusion

open CollatzConjecture

theorem affineWord_prod {w : List ℕ} {x y : ℕ} (m : ℕ) (h : AffineWord w x y)
    (ha : ∀ a ∈ w, 0 < a) (hm : ∀ i, m ≤ collatzStep^[i] x) :
    2 ^ w.sum * y * m ^ w.length ≤ (3 * m + 1) ^ w.length * x := by
  induction h with
  | nil => simp
  | @cons a w x y z hstep _ ih =>
    have ha0 : 0 < a := ha a (by simp)
    have hodd : ¬Even x := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
      rw [show (2 : ℕ) ^ (b + 1) * y = 2 * (2 ^ b * y) by rw [pow_succ]; ring] at hstep
      rw [Nat.even_iff]
      omega
    have hone : collatzStep^[a + 1] x = y := iterate_collatzStep_of_odd_affine hodd hstep.symm
    have ih' := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) fun i => by
      rw [← hone, ← Function.iterate_add_apply]
      exact hm _
    have hx : m ≤ x := by simpa using hm 0
    have key : 2 ^ a * y * m ≤ (3 * m + 1) * x := by
      rw [hstep]
      nlinarith
    simp only [List.sum_cons, List.length_cons]
    calc 2 ^ (a + w.sum) * z * m ^ (w.length + 1)
        = 2 ^ a * m * (2 ^ w.sum * z * m ^ w.length) := by ring
      _ ≤ 2 ^ a * m * ((3 * m + 1) ^ w.length * y) := Nat.mul_le_mul_left _ ih'
      _ = (3 * m + 1) ^ w.length * (2 ^ a * y * m) := by ring
      _ ≤ (3 * m + 1) ^ w.length * ((3 * m + 1) * x) := Nat.mul_le_mul_left _ key
      _ = (3 * m + 1) ^ (w.length + 1) * x := by ring

/-- The realized cycle of a nontrivial integral root lies above `2^27`, so the word obeys the
product window `2^sum · m^length ≤ (3m+1)^length` at `m = 2^27 + 1`. -/
theorem window {w : List ℕ} (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    2 ^ w.sum * 134217729 ^ w.length ≤ (3 * 134217729 + 1) ^ w.length := by
  have hx := cycleValue_pos hd hi
  have hodd := cycleValue_not_even hd hi ha
  have hw := affineWord_of_integral_root hd hi
  have hper := iterate_of_affineWord hw ha
  have hne : w ≠ [] := by
    intro h
    subst h
    simp [cycleDenominator] at hd
  have hk : 0 < w.length + w.sum := by
    have : 0 < w.length := List.length_pos_iff.mpr hne
    omega
  have hbad : ¬ReachesOne (cycleValue w) := fun hr => by
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut _).mp hr
    obtain ⟨i, hi'⟩ := NoShortCollatzCycle.shortcut_in_orbit _ j
    rcases CollatzCycleAboveMillion.of_reaches hk hper (hi' ▸ hj) with h | h | h
    · exact hroot (by simp [cycleRoot_eq_cycleValue hd hi, h])
    · exact hodd (h ▸ (by decide : Even (2 : ℕ)))
    · exact hodd (h ▸ (by decide : Even (4 : ℕ)))
  have hgt := CollatzCyclePeriodTwoPow27.collatz_gt hx hbad
  have hprod := affineWord_prod 134217729 hw ha fun i => hgt i
  refine Nat.le_of_mul_le_mul_right ?_ hx
  calc 2 ^ w.sum * 134217729 ^ w.length * cycleValue w
      = 2 ^ w.sum * cycleValue w * 134217729 ^ w.length := by ring
    _ ≤ _ := hprod

/-- A positive word with at most `15600` odd steps and integral root has root `1`. -/
theorem cycleRoot_eq_one_of_length_le {w : List ℕ} (hlen : w.length ≤ 15600)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    cycleRoot w = 1 := by
  by_contra hroot
  have hprod' := window ha hd hi hroot
  have h3 : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  rcases Nat.lt_or_ge w.sum 24727 with hs | hs
  · have hs0 : 0 < w.sum := by
      rcases Nat.eq_zero_or_pos w.sum with h0 | h0
      · rw [h0] at h3
        simp at h3
      · exact h0
    have h := CollatzCyclePeriodTwoPow27.numeric_all hs0 (by omega) h3
    rw [show (134217728 : ℕ) + 1 = 134217729 from rfl] at h
    exact absurd hprod' (not_le.2 h)
  · have h1 := CycleShortPeriodThousand.pow_mono hlen CycleProductTwoPow27.numeric_odd
    have h2 : 2 ^ 24727 * 134217729 ^ w.length ≤ 2 ^ w.sum * 134217729 ^ w.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hs)
    exact absurd hprod' (not_le.2 (lt_of_lt_of_le h1 h2))

/-- `IntegralCycleWordExclusion` reduces to words with at least `15601` odd steps. -/
theorem integralCycleWordExclusion_of_length_ge
    (hlong : ∀ w : List ℕ, 15601 ≤ w.length → (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w = 1) : IntegralCycleWordExclusion := by
  intro w _ ha hd hi
  rcases Nat.lt_or_ge w.length 15601 with h | h
  · exact cycleRoot_eq_one_of_length_le (by omega) ha hd hi
  · exact hlong w h ha hd hi

/-- `IntegralCycleWordExclusion` reduces to words with at least `15601` odd steps, at least
`24727` divisions, and divisions in the window `3^length < 2^sum`,
`2^sum · m^length ≤ (3m+1)^length` at `m = 2^27 + 1`. -/
theorem integralCycleWordExclusion_of_window
    (hlong : ∀ w : List ℕ, 15601 ≤ w.length → 24727 ≤ w.sum → (∀ a ∈ w, 0 < a) →
      3 ^ w.length < 2 ^ w.sum →
      2 ^ w.sum * 134217729 ^ w.length ≤ (3 * 134217729 + 1) ^ w.length →
      0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  refine integralCycleWordExclusion_of_length_ge fun w hl ha hd hi => ?_
  by_contra hroot
  have hwin := window ha hd hi hroot
  have h3 : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  have hs : 24727 ≤ w.sum := by
    by_contra hs
    have hs0 : 0 < w.sum := by
      rcases Nat.eq_zero_or_pos w.sum with h0 | h0
      · rw [h0] at h3
        simp at h3
      · exact h0
    have h := CollatzCyclePeriodTwoPow27.numeric_all hs0 (by omega) h3
    rw [show (134217728 : ℕ) + 1 = 134217729 from rfl] at h
    exact absurd hwin (not_le.2 h)
  exact hroot (hlong w hl hs ha h3 hwin hd hi)

end CollatzConjecture.CycleWordShortExclusion
