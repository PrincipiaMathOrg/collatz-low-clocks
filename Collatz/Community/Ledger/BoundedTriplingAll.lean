import Collatz.Community.Ledger.BoundedTriplingUnit

namespace CollatzConjecture.LocalQRadius
open Function
open private evenTripling_odd evenTripling_odd_step evenTripling_odd_sibling
  evenTripling_iterate evenTripling_halve evenTripling_shift_eq_nine_of_one_mod_eight
  from Collatz.Ledger.EvenTriplingReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem shift_three {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hm4 : m%4=3) (budget : 2^78*m ≤ R) :
    P (27*m+2) ↔ P (9*m) := by
  have hm2 := Nat.odd_iff.mp hm
  let x := (27 * m + 1) / 2
  have hx : 27 * m + 1 = 2 * x := by dsimp only [x]; omega
  have hxo : Odd x := by rw [Nat.odd_iff]; omega
  have h₁ : Odd (9 * m) := by rw [Nat.odd_iff]; omega
  have h₂ : Odd (18 * m + 1) := by rw [Nat.odd_iff]; omega
  have h₃ : Odd (3 * (18 * m + 1)) := by rw [Nat.odd_iff]; omega
  calc
    P (27 * m + 2) ↔ P (18 * m + 1) := (evenTripling_odd_step hp h₂ (by ring)).symm
    _ ↔ P (3 * (18 * m + 1)) := unit_one hp bank h₂ (by omega) (by norm_num1 at budget ⊢; omega)
    _ ↔ P (3 * (3 * (18 * m + 1)) + 1) := evenTripling_odd hp h₃
    _ ↔ P (3 * x + 1) := by
      rw [show 3 * (3 * (18 * m + 1)) + 1 = 2 ^ 2 * (3 * x + 1) by omega]
      exact evenTripling_halve hp 2 _
    _ ↔ P x := (evenTripling_odd hp hxo).symm
    _ ↔ P (9 * m) := (evenTripling_odd_step hp h₁ (by omega)).symm

private theorem shift_five {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hm3 : m%3=2) (hm8 : m%8=5) (budget : 2^78*m ≤ R) :
    P m ↔ P (27*m+2) := by
  let t := 32 * m + 1
  let v := 1944 * m + 61
  let a := shortcutStep^[2] (81 * m + 2)
  have hta : shortcutStep^[5] t = 27 * m + 2 := by
    rw [show t = 1 + 2 ^ 5 * m by dsimp only [t]; ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 1 = 2 by decide, show shortcutSlope 5 1 = 27 by decide, Nat.add_comm]
  have htv : shortcutStep^[2] (81 * t) = v := by
    rw [show 81 * t = 81 + 2 ^ 2 * (648 * m) by dsimp only [t]; ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 81 = 61 by decide,
      show shortcutSlope 2 81 = 3 by decide]
    dsimp only [v]
    ring
  have ha : 4 * a = 729 * m + 23 := by
    obtain ⟨j, hj⟩ : ∃ j, m = 8 * j + 5 := ⟨m / 8, by omega⟩
    dsimp only [a]
    rw [hj, show 81 * (8 * j + 5) + 2 = 407 + 2 ^ 2 * (162 * j) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 407 = 917 by decide,
      show shortcutSlope 2 407 = 9 by decide]
    ring
  have hvo : Odd v := by dsimp only [v]; rw [Nat.odd_iff]; omega
  have htb : Odd t := by dsimp only [t]; rw [Nat.odd_iff]; omega
  have ht3 : t % 3 ≠ 0 := by dsimp only [t]; omega
  have hva := evenTripling_odd hp hvo
  rw [show 3 * v + 1 = 2 ^ 5 * a by dsimp only [v]; omega] at hva
  have hphase := (phases hp bank (q := 3 * m)
    (by rw [Nat.odd_iff] at hm ⊢; omega) (dvd_mul_right 3 m) (by norm_num1 at budget; omega)).1
  have hnine : P (9 * m) ↔ P (81 * m + 2) := by
    simpa only [show 3 * (3 * m) = 9 * m by ring, show 27 * (3 * m) + 2 = 81 * m + 2 by ring]
      using hphase
  calc
    P m ↔ P (9 * m) := nine hp bank hm (by omega) (by norm_num1 at budget ⊢; omega)
    _ ↔ P (81 * m + 2) := hnine
    _ ↔ P a := evenTripling_iterate hp (show shortcutStep^[2] (81 * m + 2) = a from rfl)
    _ ↔ P v := (hva.trans (evenTripling_halve hp 5 a)).symm
    _ ↔ P (81 * t) := (evenTripling_iterate hp htv).symm
    _ ↔ P (9 * t) := powers hp bank htb 2 (by dsimp only [t]; norm_num1 at budget ⊢; omega)
    _ ↔ P t := (nine hp bank htb ht3 (by dsimp only [t]; norm_num1 at budget ⊢; omega)).symm
    _ ↔ P (27 * m + 2) := evenTripling_iterate hp hta

private theorem middle {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hu : m % 3 = 2) (budget : 2^78*m ≤ R) :
    P m ↔ P (27*m+2) := by
  have h := nine hp bank hm (by omega) (by norm_num1 at budget ⊢; omega)
  have ho := Nat.odd_iff.mp hm
  by_cases four : m % 4 = 3
  · exact h.trans (shift_three hp bank hm four budget).symm
  by_cases eight : m % 8 = 1
  · exact h.trans (evenTripling_shift_eq_nine_of_one_mod_eight hp hm eight).symm
  · exact shift_five hp bank hm hu (by omega) budget

private theorem two {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hm3 : m%3=2) (budget : 2^78*m ≤ R) : P m ↔ P (3*m) := by
  have hm2 := Nat.odd_iff.mp hm
  have h₁ : Odd (3 * m) := by rw [Nat.odd_iff]; omega
  have h₂ : Odd (12 * m + 1) := by rw [Nat.odd_iff]; omega
  have h₃ : Odd (9 * (12 * m + 1)) := by rw [Nat.odd_iff]; omega
  have h₄ : Odd (27 * m + 2) := by rw [Nat.odd_iff]; omega
  symm
  calc
    P (3 * m) ↔ P (12 * m + 1) := by
      simpa only [show 4 * (3 * m) + 1 = 12 * m + 1 by ring] using evenTripling_odd_sibling hp h₁
    _ ↔ P (9 * (12 * m + 1)) := nine hp bank h₂ (by omega) (by norm_num1 at budget ⊢; omega)
    _ ↔ P (3 * (9 * (12 * m + 1)) + 1) := evenTripling_odd hp h₃
    _ ↔ P (3 * (27 * m + 2) + 1) := by
      rw [show 3 * (9 * (12 * m + 1)) + 1 = 2 ^ 2 * (3 * (27 * m + 2) + 1) by ring]
      exact evenTripling_halve hp 2 _
    _ ↔ P (27 * m + 2) := (evenTripling_odd hp h₄).symm
    _ ↔ P m := (middle hp bank hm hm3 budget).symm

private theorem unit {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hu : m%3≠0) (budget : 2^78*m ≤ R) : P m ↔ P (3*m) := by
  by_cases h : m%3=1
  · exact unit_one hp bank hm h (by norm_num1 at budget ⊢; omega)
  · exact two hp bank hm (by omega) budget

theorem triple {P : ℕ → Prop} (hp : Inv P) {R q : ℕ} (bank : Bank P R)
    (ho : Odd q) (budget : 2^78*q ≤ R) : P q ↔ P (3*q) := by
  by_cases hu : 3 ∣ q
  · obtain ⟨m,rfl⟩ := hu
    have hm : Odd m := by rw [Nat.odd_iff] at ho ⊢; omega
    have pos : 0 < m := by have h := Nat.odd_iff.mp hm; omega
    have acc : P (3*m) ↔ P (9*m) := by
      by_cases hd : 3 ∣ m
      · have hh := phases hp bank hm hd (by norm_num1 at budget ⊢; omega)
        exact hh.1.trans hh.2
      · have hn : m%3 ≠ 0 := by rwa [Nat.dvd_iff_mod_eq_zero] at hd
        exact (unit hp bank hm hn (by norm_num1 at budget ⊢; omega)).symm.trans
          (nine hp bank hm hn (by norm_num1 at budget ⊢; omega))
    simpa only [show 3*(3*m)=9*m by ring] using acc
  · exact unit hp bank ho (by rwa [Nat.dvd_iff_mod_eq_zero] at hu) budget

#print axioms triple
end CollatzConjecture.LocalQRadius
