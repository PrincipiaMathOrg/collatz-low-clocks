import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 11 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p11
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

theorem mod_fact (α β m q : ℕ) (hβ : β % q = 0) : (α + β*m) % q = α % q := by
  rw [Nat.add_mod, Nat.mul_mod, hβ, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem nine (α β α9 β9 m : ℕ) (h1 : 1 ≤ α) (ha : α9 = 9*α - 1) (hb : β9 = 9*β) :
    9*(α + β*m) - 1 = α9 + β9*m := by
  subst ha hb
  have e : 9*β*m = 9*(β*m) := by ring
  rw [e]; omega

/-- A bottom parent below a bottom parent is bought at the original rank. -/
theorem buy {P : ℕ → Prop} (Bv c : ℕ) (hB : Bottom Bv) (hc : Bottom c) (m9 : c % 9 = 1) (hlt : c < Bv)
    (below : TriplingAgreementBelowWith rank P Bv) : P c ↔ P (9*c - 1) := by
  apply below c (by omega) m9
  rw [rank_bottom _ hc, rank_bottom _ hB]; exact hlt

/-- `a` shortcut steps on `c + 2^a 3^b m` end at `ρ + 3^(o+b) m`. -/
theorem form_run {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (c a o ρ b β γ m : ℕ)
    (hr : shortcutStep^[a] c = ρ) (ho : oddc a c = o) (hβ : β = 2^a*3^b) (hγ : γ = 3^(o+b)) :
    P (c + β*m) ↔ P (ρ + γ*m) := by
  subst hβ hγ
  have e1 : c + 2^a*3^b*m = c + 2^a*(3^b*m) := by ring
  have e2 : ρ + 3^(o+b)*m = ρ + 3^o*(3^b*m) := by ring
  rw [e1, e2, affine_run hp a, hr, ho]

/-! ### Class n = 14531 mod 18432  (B = 60947431444 + 77309411328 m), 2 helpers -/
namespace c18432_14531
theorem r1021 : shortcutStep^[33] 60947431444 = 11312065 ∧ oddc 33 60947431444 = 13 := by decide
theorem r1022 : shortcutStep^[33] 548526882995 = 916277204 ∧ oddc 33 548526882995 = 15 := by decide
theorem r1023 : shortcutStep^[30] 22855286836 = 11312065 ∧ oddc 30 22855286836 = 12 := by decide
theorem r1024 : shortcutStep^[30] 205697581523 = 2748831611 ∧ oddc 30 205697581523 = 15 := by decide
theorem r1025 : shortcutStep^[12] 15444738379 = 916277204 ∧ oddc 12 15444738379 = 5 := by decide
theorem r1026 : shortcutStep^[12] 139002645410 = 2748831611 ∧ oddc 12 139002645410 = 4 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (60947431444 + 77309411328*m)) :
    P (60947431444 + 77309411328*m) ↔ P (9*(60947431444 + 77309411328*m) - 1) := by
  have hB : Bottom (60947431444 + 77309411328*m) := Or.inl ((mod_fact 60947431444 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (60947431444 + 77309411328*m) ↔ P (11312065 + 14348907*m) := form_run hp 60947431444 33 13 11312065 2 77309411328 14348907 m r1021.1 r1021.2 (by norm_num) (by norm_num)
  have s9 : P (548526882995 + 695784701952*m) ↔ P (916277204 + 1162261467*m) := form_run hp 548526882995 33 15 916277204 4 695784701952 1162261467 m r1022.1 r1022.2 (by norm_num) (by norm_num)
  have q1 : P (22855286836 + 28991029248*m) ↔ P (205697581523 + 260919263232*m) := by
    rw [← nine 22855286836 28991029248 205697581523 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 22855286836 28991029248 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 22855286836 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (22855286836 + 28991029248*m) ↔ P (11312065 + 14348907*m) := form_run hp 22855286836 30 12 11312065 3 28991029248 14348907 m r1023.1 r1023.2 (by norm_num) (by norm_num)
  have up1 : P (205697581523 + 260919263232*m) ↔ P (2748831611 + 3486784401*m) := form_run hp 205697581523 30 15 2748831611 5 260919263232 3486784401 m r1024.1 r1024.2 (by norm_num) (by norm_num)
  have t1 : P (11312065 + 14348907*m) ↔ P (2748831611 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (15444738379 + 19591041024*m) ↔ P (139002645410 + 176319369216*m) := by
    rw [← nine 15444738379 19591041024 139002645410 176319369216 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 15444738379 19591041024 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 15444738379 19591041024 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (15444738379 + 19591041024*m) ↔ P (916277204 + 1162261467*m) := form_run hp 15444738379 12 5 916277204 14 19591041024 1162261467 m r1025.1 r1025.2 (by norm_num) (by norm_num)
  have up2 : P (139002645410 + 176319369216*m) ↔ P (2748831611 + 3486784401*m) := form_run hp 139002645410 12 4 2748831611 16 176319369216 3486784401 m r1026.1 r1026.2 (by norm_num) (by norm_num)
  have t2 : P (2748831611 + 3486784401*m) ↔ P (916277204 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 60947431444 77309411328 548526882995 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c18432_14531

/-! ### Class n = 15017 mod 18432  (B = 62985863188 + 77309411328 m), 3 helpers -/
namespace c18432_15017
theorem r1027 : shortcutStep^[33] 62985863188 = 105213644 ∧ oddc 33 62985863188 = 15 := by decide
theorem r1028 : shortcutStep^[33] 566872768691 = 315640925 ∧ oddc 33 566872768691 = 14 := by decide
theorem r1029 : shortcutStep^[30] 7873232914 = 105213644 ∧ oddc 30 7873232914 = 15 := by decide
theorem r1030 : shortcutStep^[30] 70859096225 = 946922770 ∧ oddc 30 70859096225 = 15 := by decide
theorem r1031 : shortcutStep^[29] 35429548114 = 946922770 ∧ oddc 29 35429548114 = 15 := by decide
theorem r1032 : shortcutStep^[29] 318865933025 = 2840768309 ∧ oddc 29 318865933025 = 14 := by decide
theorem r1033 : shortcutStep^[30] 23619698731 = 315640925 ∧ oddc 30 23619698731 = 15 := by decide
theorem r1034 : shortcutStep^[30] 212577288578 = 2840768309 ∧ oddc 30 212577288578 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (62985863188 + 77309411328*m)) :
    P (62985863188 + 77309411328*m) ↔ P (9*(62985863188 + 77309411328*m) - 1) := by
  have hB : Bottom (62985863188 + 77309411328*m) := Or.inl ((mod_fact 62985863188 77309411328 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (62985863188 + 77309411328*m) ↔ P (105213644 + 129140163*m) := form_run hp 62985863188 33 15 105213644 2 77309411328 129140163 m r1027.1 r1027.2 (by norm_num) (by norm_num)
  have s9 : P (566872768691 + 695784701952*m) ↔ P (315640925 + 387420489*m) := form_run hp 566872768691 33 14 315640925 4 695784701952 387420489 m r1028.1 r1028.2 (by norm_num) (by norm_num)
  have q1 : P (7873232914 + 9663676416*m) ↔ P (70859096225 + 86973087744*m) := by
    rw [← nine 7873232914 9663676416 70859096225 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 7873232914 9663676416 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7873232914 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (7873232914 + 9663676416*m) ↔ P (105213644 + 129140163*m) := form_run hp 7873232914 30 15 105213644 2 9663676416 129140163 m r1029.1 r1029.2 (by norm_num) (by norm_num)
  have up1 : P (70859096225 + 86973087744*m) ↔ P (946922770 + 1162261467*m) := form_run hp 70859096225 30 15 946922770 4 86973087744 1162261467 m r1030.1 r1030.2 (by norm_num) (by norm_num)
  have t1 : P (105213644 + 129140163*m) ↔ P (946922770 + 1162261467*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (35429548114 + 43486543872*m) ↔ P (318865933025 + 391378894848*m) := by
    rw [← nine 35429548114 43486543872 318865933025 391378894848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 35429548114 43486543872 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 35429548114 43486543872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (35429548114 + 43486543872*m) ↔ P (946922770 + 1162261467*m) := form_run hp 35429548114 29 15 946922770 4 43486543872 1162261467 m r1031.1 r1031.2 (by norm_num) (by norm_num)
  have up2 : P (318865933025 + 391378894848*m) ↔ P (2840768309 + 3486784401*m) := form_run hp 318865933025 29 14 2840768309 6 391378894848 3486784401 m r1032.1 r1032.2 (by norm_num) (by norm_num)
  have t2 : P (946922770 + 1162261467*m) ↔ P (2840768309 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (23619698731 + 28991029248*m) ↔ P (212577288578 + 260919263232*m) := by
    rw [← nine 23619698731 28991029248 212577288578 260919263232 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 23619698731 28991029248 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 23619698731 28991029248 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (23619698731 + 28991029248*m) ↔ P (315640925 + 387420489*m) := form_run hp 23619698731 30 15 315640925 3 28991029248 387420489 m r1033.1 r1033.2 (by norm_num) (by norm_num)
  have up3 : P (212577288578 + 260919263232*m) ↔ P (2840768309 + 3486784401*m) := form_run hp 212577288578 30 15 2840768309 5 260919263232 3486784401 m r1034.1 r1034.2 (by norm_num) (by norm_num)
  have t3 : P (2840768309 + 3486784401*m) ↔ P (315640925 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 62985863188 77309411328 566872768691 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c18432_15017

/-! ### Class n = 3875 mod 36864  (B = 16252928020 + 154618822656 m), 2 helpers -/
namespace c36864_3875
theorem r1035 : shortcutStep^[34] 16252928020 = 4524905 ∧ oddc 34 16252928020 = 14 := by decide
theorem r1036 : shortcutStep^[34] 146276352179 = 1099551566 ∧ oddc 34 146276352179 = 17 := by decide
theorem r1037 : shortcutStep^[25] 857087947 = 4524905 ∧ oddc 25 857087947 = 11 := by decide
theorem r1038 : shortcutStep^[25] 7713791522 = 13574711 ∧ oddc 25 7713791522 = 10 := by decide
theorem r1039 : shortcutStep^[34] 16252928011 = 13574711 ∧ oddc 34 16252928011 = 15 := by decide
theorem r1040 : shortcutStep^[34] 146276352098 = 1099551566 ∧ oddc 34 146276352098 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (16252928020 + 154618822656*m)) :
    P (16252928020 + 154618822656*m) ↔ P (9*(16252928020 + 154618822656*m) - 1) := by
  have hB : Bottom (16252928020 + 154618822656*m) := Or.inl ((mod_fact 16252928020 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (16252928020 + 154618822656*m) ↔ P (4524905 + 43046721*m) := form_run hp 16252928020 34 14 4524905 2 154618822656 43046721 m r1035.1 r1035.2 (by norm_num) (by norm_num)
  have s9 : P (146276352179 + 1391569403904*m) ↔ P (1099551566 + 10460353203*m) := form_run hp 146276352179 34 17 1099551566 4 1391569403904 10460353203 m r1036.1 r1036.2 (by norm_num) (by norm_num)
  have q1 : P (857087947 + 8153726976*m) ↔ P (7713791522 + 73383542784*m) := by
    rw [← nine 857087947 8153726976 7713791522 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 857087947 8153726976 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 857087947 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (857087947 + 8153726976*m) ↔ P (4524905 + 43046721*m) := form_run hp 857087947 25 11 4524905 5 8153726976 43046721 m r1037.1 r1037.2 (by norm_num) (by norm_num)
  have up1 : P (7713791522 + 73383542784*m) ↔ P (13574711 + 129140163*m) := form_run hp 7713791522 25 10 13574711 7 73383542784 129140163 m r1038.1 r1038.2 (by norm_num) (by norm_num)
  have t1 : P (4524905 + 43046721*m) ↔ P (13574711 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (16252928011 + 154618822656*m) ↔ P (146276352098 + 1391569403904*m) := by
    rw [← nine 16252928011 154618822656 146276352098 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 16252928011 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 16252928011 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (16252928011 + 154618822656*m) ↔ P (13574711 + 129140163*m) := form_run hp 16252928011 34 15 13574711 2 154618822656 129140163 m r1039.1 r1039.2 (by norm_num) (by norm_num)
  have up2 : P (146276352098 + 1391569403904*m) ↔ P (1099551566 + 10460353203*m) := form_run hp 146276352098 34 17 1099551566 4 1391569403904 10460353203 m r1040.1 r1040.2 (by norm_num) (by norm_num)
  have t2 : P (13574711 + 129140163*m) ↔ P (1099551566 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 16252928020 154618822656 146276352179 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c36864_3875

/-! ### Class n = 4739 mod 36864  (B = 19876806676 + 154618822656 m), 4 helpers -/
namespace c36864_4739
theorem r1041 : shortcutStep^[34] 19876806676 = 204956 ∧ oddc 34 19876806676 = 11 := by decide
theorem r1042 : shortcutStep^[34] 178891260083 = 49804300 ∧ oddc 34 178891260083 = 14 := by decide
theorem r1043 : shortcutStep^[31] 7453802548 = 204956 ∧ oddc 31 7453802548 = 10 := by decide
theorem r1044 : shortcutStep^[31] 67084222931 = 1344716099 ∧ oddc 31 67084222931 = 16 := by decide
theorem r1045 : shortcutStep^[13] 5036997835 = 1344716099 ∧ oddc 13 5036997835 = 7 := by decide
theorem r1046 : shortcutStep^[13] 45332980514 = 448238699 ∧ oddc 13 45332980514 = 4 := by decide
theorem r1047 : shortcutStep^[31] 7453802539 = 448238704 ∧ oddc 31 7453802539 = 17 := by decide
theorem r1048 : shortcutStep^[31] 67084222850 = 448238699 ∧ oddc 31 67084222850 = 15 := by decide
theorem r1049 : shortcutStep^[34] 19876806667 = 448238704 ∧ oddc 34 19876806667 = 18 := by decide
theorem r1050 : shortcutStep^[34] 178891260002 = 49804300 ∧ oddc 34 178891260002 = 14 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (19876806676 + 154618822656*m)) :
    P (19876806676 + 154618822656*m) ↔ P (9*(19876806676 + 154618822656*m) - 1) := by
  have hB : Bottom (19876806676 + 154618822656*m) := Or.inl ((mod_fact 19876806676 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (19876806676 + 154618822656*m) ↔ P (204956 + 1594323*m) := form_run hp 19876806676 34 11 204956 2 154618822656 1594323 m r1041.1 r1041.2 (by norm_num) (by norm_num)
  have s9 : P (178891260083 + 1391569403904*m) ↔ P (49804300 + 387420489*m) := form_run hp 178891260083 34 14 49804300 4 1391569403904 387420489 m r1042.1 r1042.2 (by norm_num) (by norm_num)
  have q1 : P (7453802548 + 57982058496*m) ↔ P (67084222931 + 521838526464*m) := by
    rw [← nine 7453802548 57982058496 67084222931 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 7453802548 57982058496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 7453802548 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (7453802548 + 57982058496*m) ↔ P (204956 + 1594323*m) := form_run hp 7453802548 31 10 204956 3 57982058496 1594323 m r1043.1 r1043.2 (by norm_num) (by norm_num)
  have up1 : P (67084222931 + 521838526464*m) ↔ P (1344716099 + 10460353203*m) := form_run hp 67084222931 31 16 1344716099 5 521838526464 10460353203 m r1044.1 r1044.2 (by norm_num) (by norm_num)
  have t1 : P (204956 + 1594323*m) ↔ P (1344716099 + 10460353203*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (5036997835 + 39182082048*m) ↔ P (45332980514 + 352638738432*m) := by
    rw [← nine 5036997835 39182082048 45332980514 352638738432 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 5036997835 39182082048 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 5036997835 39182082048 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (5036997835 + 39182082048*m) ↔ P (1344716099 + 10460353203*m) := form_run hp 5036997835 13 7 1344716099 14 39182082048 10460353203 m r1045.1 r1045.2 (by norm_num) (by norm_num)
  have up2 : P (45332980514 + 352638738432*m) ↔ P (448238699 + 3486784401*m) := form_run hp 45332980514 13 4 448238699 16 352638738432 3486784401 m r1046.1 r1046.2 (by norm_num) (by norm_num)
  have t2 : P (1344716099 + 10460353203*m) ↔ P (448238699 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (7453802539 + 57982058496*m) ↔ P (67084222850 + 521838526464*m) := by
    rw [← nine 7453802539 57982058496 67084222850 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7453802539 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7453802539 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7453802539 + 57982058496*m) ↔ P (448238704 + 3486784401*m) := form_run hp 7453802539 31 17 448238704 3 57982058496 3486784401 m r1047.1 r1047.2 (by norm_num) (by norm_num)
  have up3 : P (67084222850 + 521838526464*m) ↔ P (448238699 + 3486784401*m) := form_run hp 67084222850 31 15 448238699 5 521838526464 3486784401 m r1048.1 r1048.2 (by norm_num) (by norm_num)
  have t3 : P (448238699 + 3486784401*m) ↔ P (448238704 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (19876806667 + 154618822656*m) ↔ P (178891260002 + 1391569403904*m) := by
    rw [← nine 19876806667 154618822656 178891260002 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 19876806667 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 19876806667 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (19876806667 + 154618822656*m) ↔ P (448238704 + 3486784401*m) := form_run hp 19876806667 34 18 448238704 2 154618822656 3486784401 m r1049.1 r1049.2 (by norm_num) (by norm_num)
  have up4 : P (178891260002 + 1391569403904*m) ↔ P (49804300 + 387420489*m) := form_run hp 178891260002 34 14 49804300 4 1391569403904 387420489 m r1050.1 r1050.2 (by norm_num) (by norm_num)
  have t4 : P (448238704 + 3486784401*m) ↔ P (49804300 + 387420489*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 19876806676 154618822656 178891260083 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c36864_4739

/-! ### Class n = 11939 mod 36864  (B = 50075795476 + 154618822656 m), 5 helpers -/
namespace c36864_11939
theorem r1051 : shortcutStep^[34] 50075795476 = 4647125 ∧ oddc 34 50075795476 = 13 := by decide
theorem r1052 : shortcutStep^[34] 450682159283 = 125472364 ∧ oddc 34 450682159283 = 14 := by decide
theorem r1053 : shortcutStep^[30] 3129737131 = 13941374 ∧ oddc 30 3129737131 = 14 := by decide
theorem r1054 : shortcutStep^[30] 28167634178 = 4647125 ∧ oddc 30 28167634178 = 11 := by decide
theorem r1055 : shortcutStep^[27] 31688589259 = 13941374 ∧ oddc 27 31688589259 = 10 := by decide
theorem r1056 : shortcutStep^[27] 285197303330 = 3387753818 ∧ oddc 27 285197303330 = 13 := by decide
theorem r1057 : shortcutStep^[30] 28167634900 = 3387753823 ∧ oddc 30 28167634900 = 17 := by decide
theorem r1058 : shortcutStep^[30] 253508714099 = 3387753818 ∧ oddc 30 253508714099 = 15 := by decide
theorem r1059 : shortcutStep^[11] 28551933451 = 3387753823 ∧ oddc 11 28551933451 = 5 := by decide
theorem r1060 : shortcutStep^[11] 256967401058 = 10163261468 ∧ oddc 11 256967401058 = 4 := by decide
theorem r1061 : shortcutStep^[12] 6344874100 = 125472364 ∧ oddc 12 6344874100 = 4 := by decide
theorem r1062 : shortcutStep^[12] 57103866899 = 10163261468 ∧ oddc 12 57103866899 = 6 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (50075795476 + 154618822656*m)) :
    P (50075795476 + 154618822656*m) ↔ P (9*(50075795476 + 154618822656*m) - 1) := by
  have hB : Bottom (50075795476 + 154618822656*m) := Or.inl ((mod_fact 50075795476 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (50075795476 + 154618822656*m) ↔ P (4647125 + 14348907*m) := form_run hp 50075795476 34 13 4647125 2 154618822656 14348907 m r1051.1 r1051.2 (by norm_num) (by norm_num)
  have s9 : P (450682159283 + 1391569403904*m) ↔ P (125472364 + 387420489*m) := form_run hp 450682159283 34 14 125472364 4 1391569403904 387420489 m r1052.1 r1052.2 (by norm_num) (by norm_num)
  have q1 : P (3129737131 + 9663676416*m) ↔ P (28167634178 + 86973087744*m) := by
    rw [← nine 3129737131 9663676416 28167634178 86973087744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3129737131 9663676416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3129737131 9663676416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (3129737131 + 9663676416*m) ↔ P (13941374 + 43046721*m) := form_run hp 3129737131 30 14 13941374 2 9663676416 43046721 m r1053.1 r1053.2 (by norm_num) (by norm_num)
  have up1 : P (28167634178 + 86973087744*m) ↔ P (4647125 + 14348907*m) := form_run hp 28167634178 30 11 4647125 4 86973087744 14348907 m r1054.1 r1054.2 (by norm_num) (by norm_num)
  have t1 : P (4647125 + 14348907*m) ↔ P (13941374 + 43046721*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (31688589259 + 97844723712*m) ↔ P (285197303330 + 880602513408*m) := by
    rw [← nine 31688589259 97844723712 285197303330 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 31688589259 97844723712 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 31688589259 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (31688589259 + 97844723712*m) ↔ P (13941374 + 43046721*m) := form_run hp 31688589259 27 10 13941374 6 97844723712 43046721 m r1055.1 r1055.2 (by norm_num) (by norm_num)
  have up2 : P (285197303330 + 880602513408*m) ↔ P (3387753818 + 10460353203*m) := form_run hp 285197303330 27 13 3387753818 8 880602513408 10460353203 m r1056.1 r1056.2 (by norm_num) (by norm_num)
  have t2 : P (13941374 + 43046721*m) ↔ P (3387753818 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (28167634900 + 86973087744*m) ↔ P (253508714099 + 782757789696*m) := by
    rw [← nine 28167634900 86973087744 253508714099 782757789696 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 28167634900 86973087744 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 28167634900 86973087744 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (28167634900 + 86973087744*m) ↔ P (3387753823 + 10460353203*m) := form_run hp 28167634900 30 17 3387753823 4 86973087744 10460353203 m r1057.1 r1057.2 (by norm_num) (by norm_num)
  have up3 : P (253508714099 + 782757789696*m) ↔ P (3387753818 + 10460353203*m) := form_run hp 253508714099 30 15 3387753818 6 782757789696 10460353203 m r1058.1 r1058.2 (by norm_num) (by norm_num)
  have t3 : P (3387753818 + 10460353203*m) ↔ P (3387753823 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (28551933451 + 88159684608*m) ↔ P (256967401058 + 793437161472*m) := by
    rw [← nine 28551933451 88159684608 256967401058 793437161472 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 28551933451 88159684608 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 28551933451 88159684608 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (28551933451 + 88159684608*m) ↔ P (3387753823 + 10460353203*m) := form_run hp 28551933451 11 5 3387753823 16 88159684608 10460353203 m r1059.1 r1059.2 (by norm_num) (by norm_num)
  have up4 : P (256967401058 + 793437161472*m) ↔ P (10163261468 + 31381059609*m) := form_run hp 256967401058 11 4 10163261468 18 793437161472 31381059609 m r1060.1 r1060.2 (by norm_num) (by norm_num)
  have t4 : P (3387753823 + 10460353203*m) ↔ P (10163261468 + 31381059609*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (6344874100 + 19591041024*m) ↔ P (57103866899 + 176319369216*m) := by
    rw [← nine 6344874100 19591041024 57103866899 176319369216 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6344874100 19591041024 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6344874100 19591041024 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (6344874100 + 19591041024*m) ↔ P (125472364 + 387420489*m) := form_run hp 6344874100 12 4 125472364 14 19591041024 387420489 m r1061.1 r1061.2 (by norm_num) (by norm_num)
  have up5 : P (57103866899 + 176319369216*m) ↔ P (10163261468 + 31381059609*m) := form_run hp 57103866899 12 6 10163261468 16 176319369216 31381059609 m r1062.1 r1062.2 (by norm_num) (by norm_num)
  have t5 : P (10163261468 + 31381059609*m) ↔ P (125472364 + 387420489*m) := up5.symm.trans (q5.symm.trans lo5)
  rw [nine 50075795476 154618822656 450682159283 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c36864_11939

/-! ### Class n = 15395 mod 36864  (B = 64571310100 + 154618822656 m), 3 helpers -/
namespace c36864_15395
theorem r1063 : shortcutStep^[34] 64571310100 = 161793044 ∧ oddc 34 64571310100 = 16 := by decide
theorem r1064 : shortcutStep^[34] 581141790899 = 13105235825 ∧ oddc 34 581141790899 = 18 := by decide
theorem r1065 : shortcutStep^[24] 567521236 = 161793044 ∧ oddc 24 567521236 = 14 := by decide
theorem r1066 : shortcutStep^[24] 5107691123 = 17977004 ∧ oddc 24 5107691123 = 10 := by decide
theorem r1067 : shortcutStep^[27] 13620510811 = 17977004 ∧ oddc 27 13620510811 = 11 := by decide
theorem r1068 : shortcutStep^[27] 122584597298 = 1456137323 ∧ oddc 27 122584597298 = 13 := by decide
theorem r1069 : shortcutStep^[34] 64571310091 = 1456137323 ∧ oddc 34 64571310091 = 18 := by decide
theorem r1070 : shortcutStep^[34] 581141790818 = 13105235825 ∧ oddc 34 581141790818 = 18 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (64571310100 + 154618822656*m)) :
    P (64571310100 + 154618822656*m) ↔ P (9*(64571310100 + 154618822656*m) - 1) := by
  have hB : Bottom (64571310100 + 154618822656*m) := Or.inl ((mod_fact 64571310100 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (64571310100 + 154618822656*m) ↔ P (161793044 + 387420489*m) := form_run hp 64571310100 34 16 161793044 2 154618822656 387420489 m r1063.1 r1063.2 (by norm_num) (by norm_num)
  have s9 : P (581141790899 + 1391569403904*m) ↔ P (13105235825 + 31381059609*m) := form_run hp 581141790899 34 18 13105235825 4 1391569403904 31381059609 m r1064.1 r1064.2 (by norm_num) (by norm_num)
  have q1 : P (567521236 + 1358954496*m) ↔ P (5107691123 + 12230590464*m) := by
    rw [← nine 567521236 1358954496 5107691123 12230590464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 567521236 1358954496 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 567521236 1358954496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (567521236 + 1358954496*m) ↔ P (161793044 + 387420489*m) := form_run hp 567521236 24 14 161793044 4 1358954496 387420489 m r1065.1 r1065.2 (by norm_num) (by norm_num)
  have up1 : P (5107691123 + 12230590464*m) ↔ P (17977004 + 43046721*m) := form_run hp 5107691123 24 10 17977004 6 12230590464 43046721 m r1066.1 r1066.2 (by norm_num) (by norm_num)
  have t1 : P (161793044 + 387420489*m) ↔ P (17977004 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (13620510811 + 32614907904*m) ↔ P (122584597298 + 293534171136*m) := by
    rw [← nine 13620510811 32614907904 122584597298 293534171136 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 13620510811 32614907904 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 13620510811 32614907904 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (13620510811 + 32614907904*m) ↔ P (17977004 + 43046721*m) := form_run hp 13620510811 27 11 17977004 5 32614907904 43046721 m r1067.1 r1067.2 (by norm_num) (by norm_num)
  have up2 : P (122584597298 + 293534171136*m) ↔ P (1456137323 + 3486784401*m) := form_run hp 122584597298 27 13 1456137323 7 293534171136 3486784401 m r1068.1 r1068.2 (by norm_num) (by norm_num)
  have t2 : P (17977004 + 43046721*m) ↔ P (1456137323 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (64571310091 + 154618822656*m) ↔ P (581141790818 + 1391569403904*m) := by
    rw [← nine 64571310091 154618822656 581141790818 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 64571310091 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 64571310091 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (64571310091 + 154618822656*m) ↔ P (1456137323 + 3486784401*m) := form_run hp 64571310091 34 18 1456137323 2 154618822656 3486784401 m r1069.1 r1069.2 (by norm_num) (by norm_num)
  have up3 : P (581141790818 + 1391569403904*m) ↔ P (13105235825 + 31381059609*m) := form_run hp 581141790818 34 18 13105235825 4 1391569403904 31381059609 m r1070.1 r1070.2 (by norm_num) (by norm_num)
  have t3 : P (1456137323 + 3486784401*m) ↔ P (13105235825 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 64571310100 154618822656 581141790899 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c36864_15395

/-! ### Class n = 18851 mod 36864  (B = 79066824724 + 154618822656 m), 3 helpers -/
namespace c36864_18851
theorem r1071 : shortcutStep^[34] 79066824724 = 7337546 ∧ oddc 34 79066824724 = 13 := by decide
theorem r1072 : shortcutStep^[34] 711601422515 = 5349070055 ∧ oddc 34 711601422515 = 17 := by decide
theorem r1073 : shortcutStep^[32] 59300119099 = 7337546 ∧ oddc 32 59300119099 = 12 := by decide
theorem r1074 : shortcutStep^[32] 533701071890 = 198113708 ∧ oddc 32 533701071890 = 13 := by decide
theorem r1075 : shortcutStep^[29] 7412514859 = 198113708 ∧ oddc 29 7412514859 = 15 := by decide
theorem r1076 : shortcutStep^[29] 66712633730 = 594341120 ∧ oddc 29 66712633730 = 14 := by decide
theorem r1077 : shortcutStep^[34] 79066824715 = 594341120 ∧ oddc 34 79066824715 = 17 := by decide
theorem r1078 : shortcutStep^[34] 711601422434 = 5349070055 ∧ oddc 34 711601422434 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (79066824724 + 154618822656*m)) :
    P (79066824724 + 154618822656*m) ↔ P (9*(79066824724 + 154618822656*m) - 1) := by
  have hB : Bottom (79066824724 + 154618822656*m) := Or.inl ((mod_fact 79066824724 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (79066824724 + 154618822656*m) ↔ P (7337546 + 14348907*m) := form_run hp 79066824724 34 13 7337546 2 154618822656 14348907 m r1071.1 r1071.2 (by norm_num) (by norm_num)
  have s9 : P (711601422515 + 1391569403904*m) ↔ P (5349070055 + 10460353203*m) := form_run hp 711601422515 34 17 5349070055 4 1391569403904 10460353203 m r1072.1 r1072.2 (by norm_num) (by norm_num)
  have q1 : P (59300119099 + 115964116992*m) ↔ P (533701071890 + 1043677052928*m) := by
    rw [← nine 59300119099 115964116992 533701071890 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 59300119099 115964116992 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 59300119099 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (59300119099 + 115964116992*m) ↔ P (7337546 + 14348907*m) := form_run hp 59300119099 32 12 7337546 3 115964116992 14348907 m r1073.1 r1073.2 (by norm_num) (by norm_num)
  have up1 : P (533701071890 + 1043677052928*m) ↔ P (198113708 + 387420489*m) := form_run hp 533701071890 32 13 198113708 5 1043677052928 387420489 m r1074.1 r1074.2 (by norm_num) (by norm_num)
  have t1 : P (7337546 + 14348907*m) ↔ P (198113708 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (7412514859 + 14495514624*m) ↔ P (66712633730 + 130459631616*m) := by
    rw [← nine 7412514859 14495514624 66712633730 130459631616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7412514859 14495514624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7412514859 14495514624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (7412514859 + 14495514624*m) ↔ P (198113708 + 387420489*m) := form_run hp 7412514859 29 15 198113708 3 14495514624 387420489 m r1075.1 r1075.2 (by norm_num) (by norm_num)
  have up2 : P (66712633730 + 130459631616*m) ↔ P (594341120 + 1162261467*m) := form_run hp 66712633730 29 14 594341120 5 130459631616 1162261467 m r1076.1 r1076.2 (by norm_num) (by norm_num)
  have t2 : P (198113708 + 387420489*m) ↔ P (594341120 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (79066824715 + 154618822656*m) ↔ P (711601422434 + 1391569403904*m) := by
    rw [← nine 79066824715 154618822656 711601422434 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 79066824715 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 79066824715 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (79066824715 + 154618822656*m) ↔ P (594341120 + 1162261467*m) := form_run hp 79066824715 34 17 594341120 2 154618822656 1162261467 m r1077.1 r1077.2 (by norm_num) (by norm_num)
  have up3 : P (711601422434 + 1391569403904*m) ↔ P (5349070055 + 10460353203*m) := form_run hp 711601422434 34 17 5349070055 4 1391569403904 10460353203 m r1078.1 r1078.2 (by norm_num) (by norm_num)
  have t3 : P (594341120 + 1162261467*m) ↔ P (5349070055 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 79066824724 154618822656 711601422515 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c36864_18851

/-! ### Class n = 22307 mod 36864  (B = 93562339348 + 154618822656 m), 4 helpers -/
namespace c36864_22307
theorem r1079 : shortcutStep^[34] 93562339348 = 8682755 ∧ oddc 34 93562339348 = 13 := by decide
theorem r1080 : shortcutStep^[34] 842061054131 = 2109909389 ∧ oddc 34 842061054131 = 16 := by decide
theorem r1081 : shortcutStep^[25] 4933951435 = 8682755 ∧ oddc 25 4933951435 = 10 := by decide
theorem r1082 : shortcutStep^[25] 44405562914 = 26048264 ∧ oddc 25 44405562914 = 9 := by decide
theorem r1083 : shortcutStep^[28] 4385734642 = 703303130 ∧ oddc 28 4385734642 = 16 := by decide
theorem r1084 : shortcutStep^[28] 39471611777 = 26048264 ∧ oddc 28 39471611777 = 11 := by decide
theorem r1085 : shortcutStep^[31] 35085877291 = 234434378 ∧ oddc 31 35085877291 = 15 := by decide
theorem r1086 : shortcutStep^[31] 315772895618 = 703303130 ∧ oddc 31 315772895618 = 14 := by decide
theorem r1087 : shortcutStep^[34] 93562339339 = 234434378 ∧ oddc 34 93562339339 = 16 := by decide
theorem r1088 : shortcutStep^[34] 842061054050 = 2109909389 ∧ oddc 34 842061054050 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (93562339348 + 154618822656*m)) :
    P (93562339348 + 154618822656*m) ↔ P (9*(93562339348 + 154618822656*m) - 1) := by
  have hB : Bottom (93562339348 + 154618822656*m) := Or.inl ((mod_fact 93562339348 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (93562339348 + 154618822656*m) ↔ P (8682755 + 14348907*m) := form_run hp 93562339348 34 13 8682755 2 154618822656 14348907 m r1079.1 r1079.2 (by norm_num) (by norm_num)
  have s9 : P (842061054131 + 1391569403904*m) ↔ P (2109909389 + 3486784401*m) := form_run hp 842061054131 34 16 2109909389 4 1391569403904 3486784401 m r1080.1 r1080.2 (by norm_num) (by norm_num)
  have q1 : P (4933951435 + 8153726976*m) ↔ P (44405562914 + 73383542784*m) := by
    rw [← nine 4933951435 8153726976 44405562914 73383542784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4933951435 8153726976 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4933951435 8153726976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4933951435 + 8153726976*m) ↔ P (8682755 + 14348907*m) := form_run hp 4933951435 25 10 8682755 5 8153726976 14348907 m r1081.1 r1081.2 (by norm_num) (by norm_num)
  have up1 : P (44405562914 + 73383542784*m) ↔ P (26048264 + 43046721*m) := form_run hp 44405562914 25 9 26048264 7 73383542784 43046721 m r1082.1 r1082.2 (by norm_num) (by norm_num)
  have t1 : P (8682755 + 14348907*m) ↔ P (26048264 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (4385734642 + 7247757312*m) ↔ P (39471611777 + 65229815808*m) := by
    rw [← nine 4385734642 7247757312 39471611777 65229815808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4385734642 7247757312 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4385734642 7247757312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4385734642 + 7247757312*m) ↔ P (703303130 + 1162261467*m) := form_run hp 4385734642 28 16 703303130 3 7247757312 1162261467 m r1083.1 r1083.2 (by norm_num) (by norm_num)
  have up2 : P (39471611777 + 65229815808*m) ↔ P (26048264 + 43046721*m) := form_run hp 39471611777 28 11 26048264 5 65229815808 43046721 m r1084.1 r1084.2 (by norm_num) (by norm_num)
  have t2 : P (26048264 + 43046721*m) ↔ P (703303130 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (35085877291 + 57982058496*m) ↔ P (315772895618 + 521838526464*m) := by
    rw [← nine 35085877291 57982058496 315772895618 521838526464 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 35085877291 57982058496 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 35085877291 57982058496 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (35085877291 + 57982058496*m) ↔ P (234434378 + 387420489*m) := form_run hp 35085877291 31 15 234434378 3 57982058496 387420489 m r1085.1 r1085.2 (by norm_num) (by norm_num)
  have up3 : P (315772895618 + 521838526464*m) ↔ P (703303130 + 1162261467*m) := form_run hp 315772895618 31 14 703303130 5 521838526464 1162261467 m r1086.1 r1086.2 (by norm_num) (by norm_num)
  have t3 : P (703303130 + 1162261467*m) ↔ P (234434378 + 387420489*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (93562339339 + 154618822656*m) ↔ P (842061054050 + 1391569403904*m) := by
    rw [← nine 93562339339 154618822656 842061054050 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 93562339339 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 93562339339 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (93562339339 + 154618822656*m) ↔ P (234434378 + 387420489*m) := form_run hp 93562339339 34 16 234434378 2 154618822656 387420489 m r1087.1 r1087.2 (by norm_num) (by norm_num)
  have up4 : P (842061054050 + 1391569403904*m) ↔ P (2109909389 + 3486784401*m) := form_run hp 842061054050 34 16 2109909389 4 1391569403904 3486784401 m r1088.1 r1088.2 (by norm_num) (by norm_num)
  have t4 : P (234434378 + 387420489*m) ↔ P (2109909389 + 3486784401*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 93562339348 154618822656 842061054131 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c36864_22307

/-! ### Class n = 23171 mod 36864  (B = 97186218004 + 154618822656 m), 9 helpers -/
namespace c36864_23171
theorem r1089 : shortcutStep^[34] 97186218004 = 3006353 ∧ oddc 34 97186218004 = 12 := by decide
theorem r1090 : shortcutStep^[34] 874675962035 = 730543634 ∧ oddc 34 874675962035 = 15 := by decide
theorem r1091 : shortcutStep^[7] 42757012 = 3006353 ∧ oddc 7 42757012 = 2 := by decide
theorem r1092 : shortcutStep^[7] 384813107 = 81171515 ∧ oddc 7 384813107 = 3 := by decide
theorem r1093 : shortcutStep^[27] 61500653803 = 81171515 ∧ oddc 27 61500653803 = 11 := by decide
theorem r1094 : shortcutStep^[27] 553505884226 = 59174034434 ∧ oddc 27 553505884226 = 15 := by decide
theorem r1095 : shortcutStep^[32] 72889663762 = 59174034434 ∧ oddc 32 72889663762 = 20 := by decide
theorem r1096 : shortcutStep^[32] 656006973857 = 19724678144 ∧ oddc 32 656006973857 = 17 := by decide
theorem r1097 : shortcutStep^[24] 23062745170 = 19724678144 ∧ oddc 24 23062745170 = 15 := by decide
theorem r1098 : shortcutStep^[24] 207564706529 = 532566309665 ∧ oddc 24 207564706529 = 16 := by decide
theorem r1099 : shortcutStep^[7] 93509585236 = 2191630904 ∧ oddc 7 93509585236 = 1 := by decide
theorem r1100 : shortcutStep^[7] 841586267123 = 532566309665 ∧ oddc 7 841586267123 = 4 := by decide
theorem r1101 : shortcutStep^[18] 29188786834 = 2191630904 ∧ oddc 18 29188786834 = 9 := by decide
theorem r1102 : shortcutStep^[18] 262699081505 = 6574892708 ∧ oddc 18 262699081505 = 8 := by decide
theorem r1103 : shortcutStep^[4] 3896232715 = 6574892708 ∧ oddc 4 3896232715 = 3 := by decide
theorem r1104 : shortcutStep^[4] 35066094434 = 19724678120 ∧ oddc 4 35066094434 = 2 := by decide
theorem r1105 : shortcutStep^[14] 49256077780 = 6574892714 ∧ oddc 14 49256077780 = 7 := by decide
theorem r1106 : shortcutStep^[14] 443304700019 = 19724678120 ∧ oddc 14 443304700019 = 6 := by decide
theorem r1107 : shortcutStep^[34] 97186217995 = 6574892714 ∧ oddc 34 97186217995 = 19 := by decide
theorem r1108 : shortcutStep^[34] 874675961954 = 730543634 ∧ oddc 34 874675961954 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (97186218004 + 154618822656*m)) :
    P (97186218004 + 154618822656*m) ↔ P (9*(97186218004 + 154618822656*m) - 1) := by
  have hB : Bottom (97186218004 + 154618822656*m) := Or.inl ((mod_fact 97186218004 154618822656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (97186218004 + 154618822656*m) ↔ P (3006353 + 4782969*m) := form_run hp 97186218004 34 12 3006353 2 154618822656 4782969 m r1089.1 r1089.2 (by norm_num) (by norm_num)
  have s9 : P (874675962035 + 1391569403904*m) ↔ P (730543634 + 1162261467*m) := form_run hp 874675962035 34 15 730543634 4 1391569403904 1162261467 m r1090.1 r1090.2 (by norm_num) (by norm_num)
  have q1 : P (42757012 + 68024448*m) ↔ P (384813107 + 612220032*m) := by
    rw [← nine 42757012 68024448 384813107 612220032 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 42757012 68024448 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 42757012 68024448 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (42757012 + 68024448*m) ↔ P (3006353 + 4782969*m) := form_run hp 42757012 7 2 3006353 12 68024448 4782969 m r1091.1 r1091.2 (by norm_num) (by norm_num)
  have up1 : P (384813107 + 612220032*m) ↔ P (81171515 + 129140163*m) := form_run hp 384813107 7 3 81171515 14 612220032 129140163 m r1092.1 r1092.2 (by norm_num) (by norm_num)
  have t1 : P (3006353 + 4782969*m) ↔ P (81171515 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (61500653803 + 97844723712*m) ↔ P (553505884226 + 880602513408*m) := by
    rw [← nine 61500653803 97844723712 553505884226 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 61500653803 97844723712 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 61500653803 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (61500653803 + 97844723712*m) ↔ P (81171515 + 129140163*m) := form_run hp 61500653803 27 11 81171515 6 97844723712 129140163 m r1093.1 r1093.2 (by norm_num) (by norm_num)
  have up2 : P (553505884226 + 880602513408*m) ↔ P (59174034434 + 94143178827*m) := form_run hp 553505884226 27 15 59174034434 8 880602513408 94143178827 m r1094.1 r1094.2 (by norm_num) (by norm_num)
  have t2 : P (81171515 + 129140163*m) ↔ P (59174034434 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (72889663762 + 115964116992*m) ↔ P (656006973857 + 1043677052928*m) := by
    rw [← nine 72889663762 115964116992 656006973857 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 72889663762 115964116992 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 72889663762 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (72889663762 + 115964116992*m) ↔ P (59174034434 + 94143178827*m) := form_run hp 72889663762 32 20 59174034434 3 115964116992 94143178827 m r1095.1 r1095.2 (by norm_num) (by norm_num)
  have up3 : P (656006973857 + 1043677052928*m) ↔ P (19724678144 + 31381059609*m) := form_run hp 656006973857 32 17 19724678144 5 1043677052928 31381059609 m r1096.1 r1096.2 (by norm_num) (by norm_num)
  have t3 : P (59174034434 + 94143178827*m) ↔ P (19724678144 + 31381059609*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (23062745170 + 36691771392*m) ↔ P (207564706529 + 330225942528*m) := by
    rw [← nine 23062745170 36691771392 207564706529 330225942528 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 23062745170 36691771392 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 23062745170 36691771392 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (23062745170 + 36691771392*m) ↔ P (19724678144 + 31381059609*m) := form_run hp 23062745170 24 15 19724678144 7 36691771392 31381059609 m r1097.1 r1097.2 (by norm_num) (by norm_num)
  have up4 : P (207564706529 + 330225942528*m) ↔ P (532566309665 + 847288609443*m) := form_run hp 207564706529 24 16 532566309665 9 330225942528 847288609443 m r1098.1 r1098.2 (by norm_num) (by norm_num)
  have t4 : P (19724678144 + 31381059609*m) ↔ P (532566309665 + 847288609443*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (93509585236 + 148769467776*m) ↔ P (841586267123 + 1338925209984*m) := by
    rw [← nine 93509585236 148769467776 841586267123 1338925209984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 93509585236 148769467776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 93509585236 148769467776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (93509585236 + 148769467776*m) ↔ P (2191630904 + 3486784401*m) := form_run hp 93509585236 7 1 2191630904 19 148769467776 3486784401 m r1099.1 r1099.2 (by norm_num) (by norm_num)
  have up5 : P (841586267123 + 1338925209984*m) ↔ P (532566309665 + 847288609443*m) := form_run hp 841586267123 7 4 532566309665 21 1338925209984 847288609443 m r1100.1 r1100.2 (by norm_num) (by norm_num)
  have t5 : P (532566309665 + 847288609443*m) ↔ P (2191630904 + 3486784401*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (29188786834 + 46438023168*m) ↔ P (262699081505 + 417942208512*m) := by
    rw [← nine 29188786834 46438023168 262699081505 417942208512 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 29188786834 46438023168 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 29188786834 46438023168 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (29188786834 + 46438023168*m) ↔ P (2191630904 + 3486784401*m) := form_run hp 29188786834 18 9 2191630904 11 46438023168 3486784401 m r1101.1 r1101.2 (by norm_num) (by norm_num)
  have up6 : P (262699081505 + 417942208512*m) ↔ P (6574892708 + 10460353203*m) := form_run hp 262699081505 18 8 6574892708 13 417942208512 10460353203 m r1102.1 r1102.2 (by norm_num) (by norm_num)
  have t6 : P (2191630904 + 3486784401*m) ↔ P (6574892708 + 10460353203*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (3896232715 + 6198727824*m) ↔ P (35066094434 + 55788550416*m) := by
    rw [← nine 3896232715 6198727824 35066094434 55788550416 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3896232715 6198727824 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3896232715 6198727824 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (3896232715 + 6198727824*m) ↔ P (6574892708 + 10460353203*m) := form_run hp 3896232715 4 3 6574892708 18 6198727824 10460353203 m r1103.1 r1103.2 (by norm_num) (by norm_num)
  have up7 : P (35066094434 + 55788550416*m) ↔ P (19724678120 + 31381059609*m) := form_run hp 35066094434 4 2 19724678120 20 55788550416 31381059609 m r1104.1 r1104.2 (by norm_num) (by norm_num)
  have t7 : P (6574892708 + 10460353203*m) ↔ P (19724678120 + 31381059609*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (49256077780 + 78364164096*m) ↔ P (443304700019 + 705277476864*m) := by
    rw [← nine 49256077780 78364164096 443304700019 705277476864 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 49256077780 78364164096 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 49256077780 78364164096 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (49256077780 + 78364164096*m) ↔ P (6574892714 + 10460353203*m) := form_run hp 49256077780 14 7 6574892714 14 78364164096 10460353203 m r1105.1 r1105.2 (by norm_num) (by norm_num)
  have up8 : P (443304700019 + 705277476864*m) ↔ P (19724678120 + 31381059609*m) := form_run hp 443304700019 14 6 19724678120 16 705277476864 31381059609 m r1106.1 r1106.2 (by norm_num) (by norm_num)
  have t8 : P (19724678120 + 31381059609*m) ↔ P (6574892714 + 10460353203*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (97186217995 + 154618822656*m) ↔ P (874675961954 + 1391569403904*m) := by
    rw [← nine 97186217995 154618822656 874675961954 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 97186217995 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 97186217995 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (97186217995 + 154618822656*m) ↔ P (6574892714 + 10460353203*m) := form_run hp 97186217995 34 19 6574892714 2 154618822656 10460353203 m r1107.1 r1107.2 (by norm_num) (by norm_num)
  have up9 : P (874675961954 + 1391569403904*m) ↔ P (730543634 + 1162261467*m) := form_run hp 874675961954 34 15 730543634 4 1391569403904 1162261467 m r1108.1 r1108.2 (by norm_num) (by norm_num)
  have t9 : P (6574892714 + 10460353203*m) ↔ P (730543634 + 1162261467*m) := lo9.symm.trans (q9.trans up9)
  rw [nine 97186218004 154618822656 874675962035 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (s9.symm))))))))))
end c36864_23171

end CollatzConjecture.ThreeRow224Height20p11
