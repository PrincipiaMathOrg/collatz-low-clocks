import Collatz.Community.Ledger.BoundedTriplingNine

namespace CollatzConjecture.LocalQRadius
open Function
open private evenTripling_affine_merge evenTripling_odd evenTripling_odd_step
  evenTripling_odd_sibling evenTripling_halve evenTripling_iterate
  evenTripling_shift_eq_nine_of_one_mod_eight from Collatz.Ledger.EvenTriplingReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

private theorem nine_multiple {P : ℕ → Prop} (hp : Inv P) {R x : ℕ}
    (bank : Bank P R) (ho : Odd x) (hm : 9 ∣ x) (budget : 33*x ≤ R) :
    P x ↔ P (3*x) := by
  obtain ⟨u,rfl⟩ := hm
  have hpos : 0 < u := by have hh := Nat.odd_iff.mp ho; omega
  have huo : Odd (3*u) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hb : 1+32*(3*u) ≤ R := by omega
  have h := phases hp bank huo (dvd_mul_right 3 u) hb
  simpa only [show ∀ z : ℕ, 3*(3*z)=9*z by intro z; ring,
    show ∀ z : ℕ, 9*(3*z)=3*(9*z) by intro z; ring] using h.1.trans h.2

private theorem seven {P : ℕ → Prop} (hp : Inv P) {R : ℕ} (bank : Bank P R)
    (k : ℕ) (budget : 2^72 * (7+48*k) ≤ R) :
    P (7+48*k) ↔ P (3*(7+48*k)) := by
  let m := 7 + 48 * k
  let a := 85 + 576 * k
  let b := 169 + 1152 * k
  calc
    P m ↔ P (9 * m) := nine hp bank (m := m) (by dsimp only [m]; rw [Nat.odd_iff]; omega) (by dsimp only [m]; omega) (by dsimp only [m]; norm_num1 at budget ⊢; omega)
    _ ↔ P (3 * (9 * m)) := nine_multiple hp bank (x := 9*m) (by dsimp only [m]; rw [Nat.odd_iff]; omega) (dvd_mul_right 9 m) (by dsimp only [m]; norm_num1 at budget ⊢; omega)
    _ ↔ P (9 * b) := by
      convert evenTripling_affine_merge hp (a := 189) (b := 1521) (i := 4) (j := 7)
        (u := 81) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, b] <;> ring
    _ ↔ P b := (nine hp bank (m := b) (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega) (by dsimp only [b]; norm_num1 at budget ⊢; omega)).symm
    _ ↔ P (9 * a) := by
      convert evenTripling_affine_merge hp (a := 169) (b := 765) (i := 7) (j := 6)
        (u := 9) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P a := (nine hp bank (m := a) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega) (by dsimp only [a]; norm_num1 at budget ⊢; omega)).symm
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 85) (b := 21) (i := 6) (j := 4)
        (u := 9) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem nineteen {P : ℕ → Prop} (hp : Inv P) {R : ℕ} (bank : Bank P R)
    (k : ℕ) (budget : 2^72 * (19+48*k) ≤ R) :
    P (19+48*k) ↔ P (3*(19+48*k)) := by
  let m := 19 + 48 * k
  let a := 29 + 72 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 19) (b := 29) (i := 4) (j := 3)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := nine hp bank (m := a) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega) (by dsimp only [a]; norm_num1 at budget ⊢; omega)
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 261) (b := 57) (i := 3) (j := 4)
        (u := 81) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem thirtyOne {P : ℕ → Prop} (hp : Inv P) {R : ℕ} (bank : Bank P R)
    (k : ℕ) (budget : 2^72 * (31+48*k) ≤ R) :
    P (31+48*k) ↔ P (3*(31+48*k)) := by
  let m := 31 + 48 * k
  let a := 189 + 288 * k
  let b := 251 + 384 * k
  let c := 565 + 864 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 31) (b := 189) (i := 4) (j := 5)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (3 * a) := nine_multiple hp bank (x := a) (by dsimp only [a]; rw [Nat.odd_iff]; omega)
      (by dsimp only [a]; rw [Nat.dvd_iff_mod_eq_zero]; omega) (by dsimp only [a]; norm_num1 at budget ⊢; omega)
    _ ↔ P b := by
      convert evenTripling_affine_merge hp (a := 567) (b := 251) (i := 5) (j := 7)
        (u := 27) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P (9 * b) := nine hp bank (m := b) (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega) (by dsimp only [b]; norm_num1 at budget ⊢; omega)
    _ ↔ P (9 * c) := by
      convert evenTripling_affine_merge hp (a := 2259) (b := 5085) (i := 7) (j := 5)
        (u := 27) (v := 243) (k := k) (by decide) (by decide) using 1 <;> dsimp only [b, c] <;> ring
    _ ↔ P c := (nine hp bank (m := c) (by dsimp only [c]; rw [Nat.odd_iff]; omega) (by dsimp only [c]; omega) (by dsimp only [c]; norm_num1 at budget ⊢; omega)).symm
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 565) (b := 93) (i := 5) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, c] <;> ring

private theorem fortyThree {P : ℕ → Prop} (hp : Inv P) {R : ℕ} (bank : Bank P R)
    (k : ℕ) (budget : 2^72 * (43+48*k) ≤ R) :
    P (43+48*k) ↔ P (3*(43+48*k)) := by
  let m := 43 + 48 * k
  let a := 173 + 192 * k
  calc
    P m ↔ P a := by
      convert evenTripling_affine_merge hp (a := 43) (b := 173) (i := 4) (j := 6)
        (u := 3) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := nine hp bank (m := a) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega) (by dsimp only [a]; norm_num1 at budget ⊢; omega)
    _ ↔ P (3 * m) := by
      convert evenTripling_affine_merge hp (a := 1557) (b := 129) (i := 6) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

theorem unit_one {P : ℕ → Prop} (hp : Inv P) {R m : ℕ} (bank : Bank P R)
    (hm : Odd m) (hu : m % 3 = 1) (budget : 2^72*m ≤ R) : P m ↔ P (3*m) := by
  by_cases h4 : m % 4 = 1
  · exact one hp bank h4 hu (by norm_num1 at budget; omega)
  have ho := Nat.odd_iff.mp hm
  let k := m/48
  have cs : m%48=7 ∨ m%48=19 ∨ m%48=31 ∨ m%48=43 := by omega
  rcases cs with h|h|h|h
  · have eqn : m=7+48*k := by dsimp only [k]; omega
    exact eqn.symm ▸ seven hp bank k (eqn ▸ budget)
  · have eqn : m=19+48*k := by dsimp only [k]; omega
    exact eqn.symm ▸ nineteen hp bank k (eqn ▸ budget)
  · have eqn : m=31+48*k := by dsimp only [k]; omega
    exact eqn.symm ▸ thirtyOne hp bank k (eqn ▸ budget)
  · have eqn : m=43+48*k := by dsimp only [k]; omega
    exact eqn.symm ▸ fortyThree hp bank k (eqn ▸ budget)

#print axioms unit_one
end CollatzConjecture.LocalQRadius
