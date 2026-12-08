import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SingleHalving
import Collatz.Ledger.TriplingOddNineBudget

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 700

private theorem localTriplingLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem localTriplingHalve {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k x : ℕ) : P (2 ^ k * x) ↔ P x :=
  localTriplingLabel hp (shortcutFork_halvings k x)

private theorem localTriplingOddLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (hx : Odd x) : P x ↔ P (3 * x + 1) := by
  have ho := Nat.odd_iff.mp hx
  have he : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
  have h : shortcutStep x = shortcutStep (3 * x + 1) := by
    simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hx), ite_eq_left he]
  exact ((hp x).trans (Iff.of_eq (congrArg P h))).trans (hp (3 * x + 1)).symm

private theorem localTriplingOddStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hx : Odd x) (hy : 3 * x + 1 = 2 * y) : P x ↔ P y := by
  rw [← show shortcutStep x = y by rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hx), hy]; omega]
  exact hp x

private theorem localTriplingSibling {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (hx : Odd x) : P x ↔ P (4 * x + 1) := by
  have h := localTriplingOddLabel hp (x := 4 * x + 1) (by rw [Nat.odd_iff]; omega)
  rw [show 3 * (4 * x + 1) + 1 = 2 ^ 2 * (3 * x + 1) by ring] at h
  exact (localTriplingOddLabel hp hx).trans (h.trans (localTriplingHalve hp 2 _)).symm

private theorem localTriplingAffineMerge {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a b i j u v k : ℕ}
    (h : shortcutStep^[i] a = shortcutStep^[j] b)
    (hs : shortcutSlope i a * u = shortcutSlope j b * v) :
    P (a + 2 ^ i * (u * k)) ↔ P (b + 2 ^ j * (v * k)) := by
  have hl := localTriplingLabel hp (shortcutIterate_add_pow i a (u * k))
  have hr := localTriplingLabel hp (shortcutIterate_add_pow j b (v * k))
  have hscale : shortcutSlope i a * (u * k) = shortcutSlope j b * (v * k) := by
    simpa only [mul_assoc] using congrArg (fun n : ℕ => n * k) hs
  rw [h, hscale] at hl
  exact hl.trans hr.symm

private theorem localTriplingWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v z : ℕ} (hv : Odd v) (hz : 5 ≤ z) (hz' : z ≤ 8) (hprice : 2 ^ 33 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (9 * v) ↔ P (triplingMixedPhaseLabel v (z / 2) (z % 2)) := by
  have hsmall : 1048576 * triplingPositiveSmallPhaseBase v (z - 1) < 2 ^ 33 * v := by
    have hpos := hv.pos
    interval_cases z <;> norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc] <;> omega
  have hcap := hsmall.trans_le (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have h := triplingPositive_smallPhaseCapWindow hp hW.2.1 (a := 4) (z := z) hv
    (by decide) (by omega) hcap hbelow
  exact h

private theorem localTriplingMultipleNine {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b r : ℕ} (ho : Odd r) (h9 : 9 ∣ r) (hprice : 2 ^ 33 * r ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P r ↔ P (3 * r) := by
  obtain ⟨v, rfl⟩ := h9
  have hv : Odd v := by rw [Nat.odd_iff] at ho ⊢; omega
  have hvprice : 2 ^ 33 * v ≤ b := (Nat.mul_le_mul_left _ (by omega : v ≤ 9 * v)).trans hprice
  have h := localTriplingWindow hp hW (z := 6) hv (by decide) (by decide) hvprice hbelow
  change P (9 * v) ↔ P (27 * v) at h
  rwa [show 3 * (9 * v) = 27 * v by ring]

private theorem localTriplingDirectUnitOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b r : ℕ} (hr4 : r % 4 = 1) (hr3 : r % 3 = 1) (hprice : 2 ^ 21 * r ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P r ↔ P (3 * r) := by
  let c := (3 * r + 1) / 4
  have hr : 0 < r := by omega
  have hc : 0 < c := by dsimp [c]; omega
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hcsize : c ≤ r := by dsimp [c]; omega
  have hcost : W c < W b :=
    (hW.2.1 c).trans_lt (((Nat.mul_le_mul_left _ hcsize).trans_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : (1048576 : ℕ) < 2 ^ 21) hr)).trans_le
      (hprice.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have hrOdd : ¬ Even r := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hrEven : Even ((3 * r + 1) / 2) := by rw [Nat.even_iff]; omega
  have hl : shortcutStep^[2] r = c := by
    rw [show 2 = 1 + 1 by decide, iterate_succ_apply', iterate_one]
    simp only [shortcutStep, ite_eq_right hrOdd, ite_eq_left hrEven]
    dsimp [c]
    omega
  have h3rOdd : ¬ Even (3 * r) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have h3rNextOdd : ¬ Even ((3 * (3 * r) + 1) / 2) :=
    Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hh : shortcutStep^[2] (3 * r) = 9 * c - 1 := by
    rw [show 2 = 1 + 1 by decide, iterate_succ_apply', iterate_one]
    simp only [shortcutStep, ite_eq_right h3rOdd, ite_eq_right h3rNextOdd]
    dsimp [c]
    omega
  exact (localTriplingLabel hp hl).trans ((hbelow c hc hc9 hcost).trans (localTriplingLabel hp hh).symm)

private theorem localTriplingSeven {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (h₉ : ∀ a, a ≤ 25 * (7 + 48 * k) → Odd a → a % 3 ≠ 0 → (P a ↔ P (9 * a)))
    (h₃ : ∀ a, a ≤ 25 * (7 + 48 * k) → Odd a → 9 ∣ a → (P a ↔ P (3 * a))) :
    P (7 + 48 * k) ↔ P (3 * (7 + 48 * k)) := by
  let m := 7 + 48 * k
  let a := 85 + 576 * k
  let b := 169 + 1152 * k
  calc
    P m ↔ P (9 * m) := h₉ m (by dsimp only [m]; omega) (by dsimp only [m]; rw [Nat.odd_iff]; omega) (by dsimp only [m]; omega)
    _ ↔ P (3 * (9 * m)) := h₃ _ (by dsimp only [m]; omega) (by dsimp only [m]; rw [Nat.odd_iff]; omega) (dvd_mul_right 9 m)
    _ ↔ P (9 * b) := by
      convert localTriplingAffineMerge hp (a := 189) (b := 1521) (i := 4) (j := 7)
        (u := 81) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, b] <;> ring
    _ ↔ P b := (h₉ b (by dsimp only [b, m]; omega) (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega)).symm
    _ ↔ P (9 * a) := by
      convert localTriplingAffineMerge hp (a := 169) (b := 765) (i := 7) (j := 6)
        (u := 9) (v := 81) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P a := (h₉ a (by dsimp only [a, m]; omega) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)).symm
    _ ↔ P (3 * m) := by
      convert localTriplingAffineMerge hp (a := 85) (b := 21) (i := 6) (j := 4)
        (u := 9) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem localTriplingNineteen {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (h₉ : ∀ a, a ≤ 25 * (19 + 48 * k) → Odd a → a % 3 ≠ 0 → (P a ↔ P (9 * a))) :
    P (19 + 48 * k) ↔ P (3 * (19 + 48 * k)) := by
  let m := 19 + 48 * k
  let a := 29 + 72 * k
  calc
    P m ↔ P a := by
      convert localTriplingAffineMerge hp (a := 19) (b := 29) (i := 4) (j := 3)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := h₉ a (by dsimp only [a, m]; omega) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)
    _ ↔ P (3 * m) := by
      convert localTriplingAffineMerge hp (a := 261) (b := 57) (i := 3) (j := 4)
        (u := 81) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem localTriplingThirtyOne {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (h₉ : ∀ a, a ≤ 25 * (31 + 48 * k) → Odd a → a % 3 ≠ 0 → (P a ↔ P (9 * a)))
    (h₃ : ∀ a, a ≤ 25 * (31 + 48 * k) → Odd a → 9 ∣ a → (P a ↔ P (3 * a))) :
    P (31 + 48 * k) ↔ P (3 * (31 + 48 * k)) := by
  let m := 31 + 48 * k
  let a := 189 + 288 * k
  let b := 251 + 384 * k
  let c := 565 + 864 * k
  calc
    P m ↔ P a := by
      convert localTriplingAffineMerge hp (a := 31) (b := 189) (i := 4) (j := 5)
        (u := 3) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (3 * a) := h₃ a (by dsimp only [a, m]; omega) (by dsimp only [a]; rw [Nat.odd_iff]; omega)
      (by dsimp only [a]; rw [Nat.dvd_iff_mod_eq_zero]; omega)
    _ ↔ P b := by
      convert localTriplingAffineMerge hp (a := 567) (b := 251) (i := 5) (j := 7)
        (u := 27) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [a, b] <;> ring
    _ ↔ P (9 * b) := h₉ b (by dsimp only [b, m]; omega) (by dsimp only [b]; rw [Nat.odd_iff]; omega) (by dsimp only [b]; omega)
    _ ↔ P (9 * c) := by
      convert localTriplingAffineMerge hp (a := 2259) (b := 5085) (i := 7) (j := 5)
        (u := 27) (v := 243) (k := k) (by decide) (by decide) using 1 <;> dsimp only [b, c] <;> ring
    _ ↔ P c := (h₉ c (by dsimp only [c, m]; omega) (by dsimp only [c]; rw [Nat.odd_iff]; omega) (by dsimp only [c]; omega)).symm
    _ ↔ P (3 * m) := by
      convert localTriplingAffineMerge hp (a := 565) (b := 93) (i := 5) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, c] <;> ring

private theorem localTriplingFortyThree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (h₉ : ∀ a, a ≤ 25 * (43 + 48 * k) → Odd a → a % 3 ≠ 0 → (P a ↔ P (9 * a))) :
    P (43 + 48 * k) ↔ P (3 * (43 + 48 * k)) := by
  let m := 43 + 48 * k
  let a := 173 + 192 * k
  calc
    P m ↔ P a := by
      convert localTriplingAffineMerge hp (a := 43) (b := 173) (i := 4) (j := 6)
        (u := 3) (v := 3) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring
    _ ↔ P (9 * a) := h₉ a (by dsimp only [a, m]; omega) (by dsimp only [a]; rw [Nat.odd_iff]; omega) (by dsimp only [a]; omega)
    _ ↔ P (3 * m) := by
      convert localTriplingAffineMerge hp (a := 1557) (b := 129) (i := 6) (j := 4)
        (u := 27) (v := 9) (k := k) (by decide) (by decide) using 1 <;> dsimp only [m, a] <;> ring

private theorem localTriplingPriceLe {p q n b : ℕ} (hpq : p ≤ q) (h : q * n ≤ b) : p * n ≤ b :=
  (Nat.mul_le_mul_right n hpq).trans h

/-- Bounds on the references in the four affine mergers allow the original
one-mod-three argument to run with a variable target price. -/
private theorem localTriplingUnitOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m : ℕ} (hm : Odd m) (hm3 : m % 3 = 1) (hprice : 2 ^ 33 * (25 * m) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P m ↔ P (3 * m) := by
  by_cases hm4 : m % 4 = 1
  · apply localTriplingDirectUnitOne hp hW hm4 hm3 _ hbelow
    rw [← mul_assoc] at hprice
    exact localTriplingPriceLe (by decide) hprice
  have hnine (a : ℕ) (hsize : a ≤ 25 * m) (ha : Odd a) (hu : a % 3 ≠ 0) : P a ↔ P (9 * a) :=
    (triplingOddNine_of_unitWithBudget hp hW ha hu
      ((Nat.mul_le_mul_left _ hsize).trans hprice) hbelow).symm
  have hthree (a : ℕ) (hsize : a ≤ 25 * m) (ha : Odd a) (h₉ : 9 ∣ a) : P a ↔ P (3 * a) :=
    localTriplingMultipleNine hp hW ha h₉ ((Nat.mul_le_mul_left _ hsize).trans hprice) hbelow
  have hm2 := Nat.odd_iff.mp hm
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
      ∃ k, m = 7 + 48 * k ∨ m = 19 + 48 * k ∨ m = 31 + 48 * k ∨ m = 43 + 48 * k :=
    ⟨m / 48, by omega⟩
  · exact localTriplingSeven hp k hnine hthree
  · exact localTriplingNineteen hp k hnine
  · exact localTriplingThirtyOne hp k hnine hthree
  · exact localTriplingFortyThree hp k hnine

private theorem localTriplingMiddleFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m : ℕ} (hm : Odd m) (hm3 : m % 3 = 2) (hm8 : m % 8 = 5) (hprice : 2 ^ 41 * m ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P m ↔ P (27 * m + 2) := by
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
  have hva := localTriplingOddLabel hp hvo
  rw [show 3 * v + 1 = 2 ^ 5 * a by dsimp only [v]; omega] at hva
  have hpriceT : 2 ^ 33 * t ≤ b := by
    have hsize : t ≤ 33 * m := by dsimp [t]; have := hm.pos; omega
    have hc : (2 : ℕ) ^ 33 * (33 * m) ≤ 2 ^ 41 * m := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    exact (Nat.mul_le_mul_left _ hsize).trans (hc.trans hprice)
  have hwindow := localTriplingWindow hp hW (z := 5) hm (by decide) (by decide)
    (localTriplingPriceLe (by decide : 2 ^ 33 ≤ 2 ^ 41) hprice) hbelow
  have hnine : P (9 * m) ↔ P (81 * m + 2) := by
    change P (9 * m) ↔ P (2 + 81 * m) at hwindow
    simpa only [add_comm] using hwindow
  have hlast := localTriplingWindow hp hW (z := 8) htb (by decide) (by decide) hpriceT hbelow
  change P (9 * t) ↔ P (81 * t) at hlast
  calc
    P m ↔ P (9 * m) := (triplingOddNine_of_unitWithBudget hp hW hm (by omega)
      (localTriplingPriceLe (by decide : 2 ^ 33 ≤ 2 ^ 41) hprice) hbelow).symm
    _ ↔ P (81 * m + 2) := hnine
    _ ↔ P a := localTriplingLabel hp (show shortcutStep^[2] (81 * m + 2) = a from rfl)
    _ ↔ P v := (hva.trans (localTriplingHalve hp 5 a)).symm
    _ ↔ P (81 * t) := (localTriplingLabel hp htv).symm
    _ ↔ P (9 * t) := hlast.symm
    _ ↔ P t := triplingOddNine_of_unitWithBudget hp hW htb ht3 hpriceT hbelow
    _ ↔ P (27 * m + 2) := localTriplingLabel hp hta

private theorem localTriplingFirstPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m : ℕ} (hm : Odd m) (hprice : 2 ^ 41 * m ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * m) ↔ P (27 * m + 2) := by
  let v := 12 * m + 1
  have hm2 := Nat.odd_iff.mp hm
  have hv : Odd v := by dsimp only [v]; rw [Nat.odd_iff]; omega
  have hvu : v % 3 ≠ 0 := by dsimp only [v]; omega
  have hvsize : v ≤ 13 * m := by dsimp only [v]; have := hm.pos; omega
  have hcost : 2 ^ 33 * v ≤ b := calc
    _ ≤ 2 ^ 33 * (13 * m) := Nat.mul_le_mul_left _ hvsize
    _ ≤ 2 ^ 41 * m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ b := hprice
  have h27 : Odd (27 * m + 2) := by rw [Nat.odd_iff]; omega
  have h9 : Odd (9 * v) := (by decide : Odd 9).mul hv
  have hj : 3 * (9 * v) + 1 = 2 ^ 2 * (3 * (27 * m + 2) + 1) := by dsimp only [v]; ring
  have h := localTriplingOddLabel hp h9
  rw [hj] at h
  have hs := localTriplingSibling hp (x := 3 * m) ((by decide : Odd 3).mul hm)
  rw [show 4 * (3 * m) + 1 = v by dsimp only [v]; ring] at hs
  exact hs.trans
    ((triplingOddNine_of_unitWithBudget hp hW hv hvu hcost hbelow).symm.trans
      (h.trans ((localTriplingHalve hp 2 _).trans (localTriplingOddLabel hp h27).symm)))

private theorem localTriplingShiftOne {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {m : ℕ}
    (hm : Odd m) (hm8 : m % 8 = 1) : P (27 * m + 2) ↔ P (9 * m) := by
  let a := (27 * m + 1) / 4
  have ha : 27 * m + 1 = 4 * a := by dsimp only [a]; omega
  have hao : Odd a := by rw [Nat.odd_iff]; omega
  calc
    P (27 * m + 2) ↔ P a := by
      rw [show 27 * m + 2 = 4 * a + 1 by omega]
      exact (localTriplingSibling hp hao).symm
    _ ↔ P (3 * (9 * m) + 1) := by
      rw [show 3 * (9 * m) + 1 = 2 ^ 2 * a by omega]
      exact (localTriplingHalve hp 2 a).symm
    _ ↔ P (9 * m) := (localTriplingOddLabel hp ((by decide : Odd 9).mul hm)).symm

private theorem localTriplingShiftThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m : ℕ} (hm : Odd m) (hm4 : m % 4 = 3) (hprice : 2 ^ 42 * m ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (27 * m + 2) ↔ P (9 * m) := by
  have hm2 := Nat.odd_iff.mp hm
  let x := (27 * m + 1) / 2
  have hx : 27 * m + 1 = 2 * x := by dsimp only [x]; omega
  have hxo : Odd x := by rw [Nat.odd_iff]; omega
  have h₂ : Odd (18 * m + 1) := by rw [Nat.odd_iff]; omega
  have h₃ : Odd (3 * (18 * m + 1)) := (by decide : Odd 3).mul h₂
  have hsize : 25 * (18 * m + 1) ≤ 475 * m := by have := hm.pos; omega
  have hcost : 2 ^ 33 * (25 * (18 * m + 1)) ≤ b := calc
    _ ≤ 2 ^ 33 * (475 * m) := Nat.mul_le_mul_left _ hsize
    _ ≤ 2 ^ 42 * m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ b := hprice
  calc
    P (27 * m + 2) ↔ P (18 * m + 1) := (localTriplingOddStep hp h₂ (by ring)).symm
    _ ↔ P (3 * (18 * m + 1)) := localTriplingUnitOne hp hW h₂ (by omega) hcost hbelow
    _ ↔ P (3 * (3 * (18 * m + 1)) + 1) := localTriplingOddLabel hp h₃
    _ ↔ P (3 * x + 1) := by
      rw [show 3 * (3 * (18 * m + 1)) + 1 = 2 ^ 2 * (3 * x + 1) by omega]
      exact localTriplingHalve hp 2 _
    _ ↔ P x := (localTriplingOddLabel hp hxo).symm
    _ ↔ P (9 * m) := (localTriplingOddStep hp ((by decide : Odd 9).mul hm) (by omega)).symm

private theorem localTriplingUnitTwo {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b m : ℕ} (hm : Odd m) (hm3 : m % 3 = 2)
    (hprice : 2 ^ 42 * m ≤ b ∨ (m % 8 = 1 ∧ 2 ^ 41 * m ≤ b))
    (hbelow : TriplingAgreementBelowWith W P b) : P m ↔ P (3 * m) := by
  have hsmall : 2 ^ 41 * m ≤ b := hprice.elim (localTriplingPriceLe (by decide)) And.right
  have hfirst := localTriplingFirstPhase hp hW hm hsmall hbelow
  have h9 := triplingOddNine_of_unitWithBudget hp hW hm (by omega)
    (localTriplingPriceLe (by decide : 2 ^ 33 ≤ 2 ^ 41) hsmall) hbelow
  by_cases h8 : m % 8 = 1
  · exact (h9.symm.trans (localTriplingShiftOne hp hm h8).symm).trans hfirst.symm
  by_cases h5 : m % 8 = 5
  · exact (localTriplingMiddleFive hp hW hm hm3 h5 hsmall hbelow).trans hfirst.symm
  have hm2 := Nat.odd_iff.mp hm
  have hlarge : 2 ^ 42 * m ≤ b := hprice.resolve_right fun h => h8 h.1
  exact (h9.symm.trans (localTriplingShiftThree hp hW hm (by omega) hlarge hbelow).symm).trans hfirst.symm

/-- Threefold agreement within a finite allowance of the current target.
The `1 mod 8` row has the smaller price needed by the descent induction. -/
theorem triplingAgreement_of_localOddPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b q : ℕ} (ho : Odd q)
    (hprice : 2 ^ 42 * q ≤ b ∨ (q % 8 = 1 ∧ 2 ^ 41 * q ≤ b))
    (hbelow : TriplingAgreementBelowWith W P b) : P q ↔ P (3 * q) := by
  have hsmall : 2 ^ 41 * q ≤ b := hprice.elim (localTriplingPriceLe (by decide)) And.right
  by_cases hq1 : q % 3 = 1
  · apply localTriplingUnitOne hp hW ho hq1 _ hbelow
    rw [← mul_assoc]
    exact localTriplingPriceLe (by decide) hsmall
  by_cases hq2 : q % 3 = 2
  · exact localTriplingUnitTwo hp hW ho hq2 hprice hbelow
  by_cases h9 : 9 ∣ q
  · exact localTriplingMultipleNine hp hW ho h9 (localTriplingPriceLe (by decide) hsmall) hbelow
  have hq3 : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨m, rfl⟩ := hq3
  have hmo : Odd m := by rw [Nat.odd_iff] at ho ⊢; omega
  have hunit : m % 3 ≠ 0 := by
    intro hzero
    apply h9
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hcost : 2 ^ 42 * m ≤ b := by
    rw [← mul_assoc] at hsmall
    exact localTriplingPriceLe (by decide) hsmall
  have h3 : P m ↔ P (3 * m) := by
    by_cases hm1 : m % 3 = 1
    · apply localTriplingUnitOne hp hW hmo hm1 _ hbelow
      rw [← mul_assoc]
      exact localTriplingPriceLe (by decide) hcost
    · exact localTriplingUnitTwo hp hW hmo (by omega) (Or.inl hcost) hbelow
  have h9' := triplingOddNine_of_unitWithBudget hp hW hmo hunit
    (localTriplingPriceLe (by decide : 2 ^ 33 ≤ 2 ^ 42) hcost) hbelow
  rw [show 3 * (3 * m) = 9 * m by ring]
  exact h3.symm.trans h9'.symm

private theorem localTriplingLabelFromOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hone : P 1) (hbelow : TriplingAgreementBelowWith W P b)
    {n : ℕ} (hn : 0 < n) (hprice : 2 ^ 41 * n ≤ b) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have small (a : ℕ) (ha : 0 < a) (hlt : a < n) : P a :=
      ih a hlt ha ((Nat.mul_le_mul_left _ hlt.le).trans hprice)
    have halfPrice (q : ℕ) (hq : 2 * q ≤ n) : 2 ^ 42 * q ≤ b := calc
      _ = 2 ^ 41 * (2 * q) := by rw [← mul_assoc]; rfl
      _ ≤ 2 ^ 41 * n := Nat.mul_le_mul_left _ hq
      _ ≤ b := hprice
    by_cases h : n = 1
    · simpa only [h] using hone
    by_cases hne : Even n
    · let a := n / 2
      have he := Nat.even_iff.mp hne
      have ha : n = 2 * a := by dsimp only [a]; omega
      exact ((Iff.of_eq (congrArg P ha)).trans (localTriplingHalve hp 1 a)).mpr
        (small a (by omega) (by omega))
    have hno := Nat.not_even_iff_odd.mp hne
    have hn2 := Nat.odd_iff.mp hno
    by_cases h4 : n % 4 = 1
    · let a := (3 * n + 1) / 4
      have ha : 3 * n + 1 = 4 * a := by dsimp only [a]; omega
      have hl := localTriplingOddLabel hp hno
      rw [ha] at hl
      exact hl.mpr ((localTriplingHalve hp 2 a).mpr (small a (by omega) (by omega)))
    have hn4 : n % 4 = 3 := by omega
    by_cases hz : n % 3 = 0
    · let a := n / 3
      have ha : n = 3 * a := by dsimp only [a]; omega
      have htrip := triplingAgreement_of_localOddPrice hp hW
        (q := a) (by rw [Nat.odd_iff]; omega) (Or.inl (halfPrice a (by omega))) hbelow
      rw [ha]
      exact htrip.mp (small a (by omega) (by omega))
    by_cases ht : n % 3 = 2
    · let a := n / 3
      have hs : 3 * (2 * a + 1) + 1 = 2 * n := by dsimp only [a]; omega
      have ho : Odd (2 * a + 1) := by rw [Nat.odd_iff]; omega
      exact (localTriplingOddStep hp ho hs).mp (small _ (by omega) (by omega))
    let t := n / 18
    have hforms : n = 18 * t + 13 ∨ n = 18 * t + 7 ∨ n = 18 * t + 1 := by
      dsimp only [t]
      omega
    rcases hforms with h₁₃ | h₇ | h₁
    · have hs : shortcutStep^[3] (16 * t + 11) = n := by
        rw [h₁₃, show 16 * t + 11 = 11 + 2 ^ 3 * (2 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[3] 11 = 13 by decide,
          show shortcutSlope 3 11 = 9 by decide]
        ring
      exact (localTriplingLabel hp hs).mp (small _ (by omega) (by omega))
    · have htrip := triplingAgreement_of_localOddPrice hp hW
        (q := 8 * t + 3) (by rw [Nat.odd_iff]; omega) (Or.inl (halfPrice _ (by omega))) hbelow
      have hs : shortcutStep^[2] (3 * (8 * t + 3)) = n := by
        rw [h₇, show 3 * (8 * t + 3) = 9 + 2 ^ 2 * (6 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[2] 9 = 7 by decide,
          show shortcutSlope 2 9 = 3 by decide]
        ring
      exact (localTriplingLabel hp hs).mp (htrip.mp (small _ (by omega) (by omega)))
    · have htp : 0 < t := by omega
      have hq : 16 * t + 1 < n := by omega
      have hpq : 2 ^ 41 * (16 * t + 1) ≤ b := (Nat.mul_le_mul_left _ hq.le).trans hprice
      have htrip := triplingAgreement_of_localOddPrice hp hW (q := 16 * t + 1)
        (by rw [Nat.odd_iff]; omega) (Or.inr ⟨by omega, hpq⟩) hbelow
      have hs : shortcutStep^[4] (3 * (16 * t + 1)) = 27 * t + 2 := by
        rw [show 3 * (16 * t + 1) = 3 + 2 ^ 4 * (3 * t) by ring,
          shortcutIterate_add_pow, show shortcutStep^[4] 3 = 2 by decide,
          show shortcutSlope 4 3 = 9 by decide]
        ring
      exact (localTriplingOddStep hp hno (y := 27 * t + 2) (by omega)).mpr
        ((localTriplingLabel hp hs).mp (htrip.mp (small _ (by omega) hq)))

/-- A shortcut-invariant predicate has the label at 1 throughout the stated
local range, using only the target's strict agreement hypothesis. -/
theorem triplingAgreement_of_localBase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b n : ℕ} (hn : 0 < n) (hprice : 2 ^ 41 * n ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P n ↔ P 1 := by
  refine ⟨?_, fun h => localTriplingLabelFromOne hp hW h hbelow hn hprice⟩
  intro he
  by_contra h₁
  have hp' (a : ℕ) : (¬ P a) ↔ ¬ P (shortcutStep a) := not_congr (hp a)
  have hbelow' : TriplingAgreementBelowWith W (fun a => ¬ P a) b :=
    fun a ha hm hw => not_congr (hbelow a ha hm hw)
  exact (localTriplingLabelFromOne hp' hW h₁ hbelow' hn hprice) he


/-- For a width-149 phase-three pair the free arms reduce directly to the
two small cofactors when both are within the local agreement range. -/
theorem triplingLowerPhaseThirtyFour149_localTerminalOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b R h w r q : ℕ} (hw : Odd w) (hq : Odd q)
    (hR : R = 2 ^ h * w) (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) (hr : 2 ≤ r)
    (hprice : 2 ^ 41 * max w q ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (R - 1) ↔ P R := by
  have hnext : 3 * (3 ^ h * w) = 3 ^ (h + 1) * w := by rw [pow_succ]; ring
  have hdiv : (4 : ℕ) ∣ 2 ^ r * q :=
    (show 2 ^ 2 ∣ 2 ^ r from pow_dvd_pow 2 hr).trans (dvd_mul_right _ _)
  have hphase : (3 ^ h * w) % 4 = 3 := by
    have he : (3 * (3 ^ h * w)) % 4 = 1 := by
      rw [hnext, hshape, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv]
    rw [Nat.mul_mod, show (3 : ℕ) % 4 = 3 by decide] at he
    omega
  have hfree := adaptive_free_phase hp hphase
  rw [hnext] at hfree
  have hleft : P (R - 1) ↔ P (3 ^ h * w - 1) := by
    rw [hR]
    exact localTriplingLabel hp (adaptive_odd_shift h w hw.pos)
  have hneg : P (3 ^ (h + 1) * w - 1) ↔ P q := by
    rw [hshape, Nat.add_comm 1, Nat.add_sub_cancel]
    exact localTriplingHalve hp r q
  have hwprice : 2 ^ 41 * w ≤ b := (Nat.mul_le_mul_left _ (le_max_left w q)).trans hprice
  have hqprice : 2 ^ 41 * q ≤ b := (Nat.mul_le_mul_left _ (le_max_right w q)).trans hprice
  have hqone := triplingAgreement_of_localBase hp hW hq.pos hqprice hbelow
  have hwone := triplingAgreement_of_localBase hp hW hw.pos hwprice hbelow
  rw [hR]
  rw [hR] at hleft
  exact hleft.trans (hfree.trans (hneg.trans (hqone.trans
    (hwone.symm.trans (localTriplingHalve hp h w).symm))))

private theorem localTriplingPhaseThreeCoefficient {h r : ℕ}
    (hr : 3 * (h / 5) + h % 5 + 43 ≤ r) :
    (2 : ℕ) ^ 41 * 3 ^ (h + 1) ≤ 2 ^ (r + h) := by
  let k := h / 5
  let j := h % 5
  have hj : h = 5 * k + j := by dsimp only [k, j]; omega
  have hpow : (3 : ℕ) ^ (h + 1) = (3 ^ 5) ^ k * 3 ^ (j + 1) := by
    rw [show h + 1 = 5 * k + (j + 1) by omega, pow_add, pow_mul]
  calc
    _ = 2 ^ 41 * ((3 ^ 5) ^ k * 3 ^ (j + 1)) := by rw [hpow]
    _ ≤ 2 ^ 41 * ((2 ^ 8) ^ k * (2 ^ 2) ^ (j + 1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _))
    _ = 2 ^ (43 + 8 * k + 2 * j) := by
      rw [← pow_mul (2 : ℕ) 8 k, ← pow_mul (2 : ℕ) 2 (j + 1), ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [k, j] at *; omega)

theorem triplingLowerPhaseThirtyFour149_localTerminalFunding {h r q w : ℕ}
    (hh : 41 ≤ h) (hr : 3 * (h / 5) + h % 5 + 43 ≤ r)
    (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) :
    2 ^ 41 * max w q ≤ 2 ^ h * w := by
  have hw : 2 ^ 41 * w ≤ 2 ^ h * w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh)
  have hq : 2 ^ 41 * q ≤ 2 ^ h * w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ r)
    calc
      _ = 2 ^ 41 * (2 ^ r * q) := by ring
      _ ≤ 2 ^ 41 * (3 ^ (h + 1) * w) := Nat.mul_le_mul_left _ (by rw [hshape]; omega)
      _ = (2 ^ 41 * 3 ^ (h + 1)) * w := by ring
      _ ≤ 2 ^ (r + h) * w := Nat.mul_le_mul_right _ (localTriplingPhaseThreeCoefficient hr)
      _ = _ := by rw [pow_add, mul_assoc]
  rcases le_total w q with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

def TriplingLowerPhaseThirtyFour149LocalConvergenceCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w r q : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ (h + 1) * w = 1 + 2 ^ r * q ∧ Odd q ∧ 2 ≤ r ∧
    2 ^ 41 * max w q ≤ b

/-- The sufficient depth guard is computed from the input and the exact
coverage predicate retains the larger domain of the raw budget test. -/
theorem triplingLowerPhaseThirtyFour149_localTerminalBudget {δ t h r w q b : ℕ}
    (hδ : δ ≤ 1) (ht : 0 < t) (hh : 41 ≤ h) (hr : 3 * (h / 5) + h % 5 + 43 ≤ r)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) (hbudget : 2 ^ (180 - δ) * t ≤ b) :
    2 ^ 41 * max w q ≤ b := by
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  calc
    _ ≤ 2 ^ h * w := triplingLowerPhaseThirtyFour149_localTerminalFunding hh hr hshape
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
    _ ≤ b := (Nat.mul_le_mul_right _ hcoef).trans hbudget

theorem triplingAgreement_of_lowerPhaseThirtyFour149LocalConvergenceCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149LocalConvergenceCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, r, q, hδ, hM, hd, rfl, hu, ht, hR, hw, hshape, hq, hr, hprice⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun _ => triplingLowerPhaseThirtyFour149_localTerminalOfPrices hp hW hw hq hR hshape hr hprice hbelow)
    hbelow

#print axioms triplingAgreement_of_localBase
#print axioms triplingLowerPhaseThirtyFour149_localTerminalOfPrices
#print axioms triplingLowerPhaseThirtyFour149_localTerminalFunding
#print axioms triplingLowerPhaseThirtyFour149_localTerminalBudget
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149LocalConvergenceCovered

end CollatzConjecture
