import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 20: class theorems, part 1 of 14

Generated chain certificates consumed by `ThreeRow224Height20.q224_height20`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height20p1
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

/-! ### Class n = 5 mod 72  (B = 20971540 + 301989888 m), 3 helpers -/
namespace c72_5
theorem r1 : shortcutStep^[25] 20971540 = 12302 ∧ oddc 25 20971540 = 9 := by decide
theorem r2 : shortcutStep^[25] 188743859 = 110717 ∧ oddc 25 188743859 = 9 := by decide
theorem r3 : shortcutStep^[16] 368587 = 12302 ∧ oddc 16 368587 = 7 := by decide
theorem r4 : shortcutStep^[16] 3317282 = 110702 ∧ oddc 16 3317282 = 7 := by decide
theorem r5 : shortcutStep^[19] 982900 = 36902 ∧ oddc 19 982900 = 9 := by decide
theorem r6 : shortcutStep^[19] 8846099 = 110702 ∧ oddc 19 8846099 = 8 := by decide
theorem r7 : shortcutStep^[20] 1965844 = 110717 ∧ oddc 20 1965844 = 10 := by decide
theorem r8 : shortcutStep^[20] 17692595 = 36902 ∧ oddc 20 17692595 = 7 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (20971540 + 301989888*m)) :
    P (20971540 + 301989888*m) ↔ P (9*(20971540 + 301989888*m) - 1) := by
  have hB : Bottom (20971540 + 301989888*m) := Or.inl ((mod_fact 20971540 301989888 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (20971540 + 301989888*m) ↔ P (12302 + 177147*m) := form_run hp 20971540 25 9 12302 2 301989888 177147 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (188743859 + 2717908992*m) ↔ P (110717 + 1594323*m) := form_run hp 188743859 25 9 110717 4 2717908992 1594323 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (368587 + 5308416*m) ↔ P (3317282 + 47775744*m) := by
    rw [← nine 368587 5308416 3317282 47775744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 368587 5308416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 368587 5308416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (368587 + 5308416*m) ↔ P (12302 + 177147*m) := form_run hp 368587 16 7 12302 4 5308416 177147 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (3317282 + 47775744*m) ↔ P (110702 + 1594323*m) := form_run hp 3317282 16 7 110702 6 47775744 1594323 m r4.1 r4.2 (by norm_num) (by norm_num)
  have t1 : P (12302 + 177147*m) ↔ P (110702 + 1594323*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (982900 + 14155776*m) ↔ P (8846099 + 127401984*m) := by
    rw [← nine 982900 14155776 8846099 127401984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 982900 14155776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 982900 14155776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (982900 + 14155776*m) ↔ P (36902 + 531441*m) := form_run hp 982900 19 9 36902 3 14155776 531441 m r5.1 r5.2 (by norm_num) (by norm_num)
  have up2 : P (8846099 + 127401984*m) ↔ P (110702 + 1594323*m) := form_run hp 8846099 19 8 110702 5 127401984 1594323 m r6.1 r6.2 (by norm_num) (by norm_num)
  have t2 : P (110702 + 1594323*m) ↔ P (36902 + 531441*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1965844 + 28311552*m) ↔ P (17692595 + 254803968*m) := by
    rw [← nine 1965844 28311552 17692595 254803968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1965844 28311552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1965844 28311552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1965844 + 28311552*m) ↔ P (110717 + 1594323*m) := form_run hp 1965844 20 10 110717 3 28311552 1594323 m r7.1 r7.2 (by norm_num) (by norm_num)
  have up3 : P (17692595 + 254803968*m) ↔ P (36902 + 531441*m) := form_run hp 17692595 20 7 36902 5 254803968 531441 m r8.1 r8.2 (by norm_num) (by norm_num)
  have t3 : P (36902 + 531441*m) ↔ P (110717 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 20971540 301989888 188743859 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c72_5

/-! ### Class n = 23 mod 288  (B = 96469012 + 1207959552 m), 1 helpers -/
namespace c288_23
theorem r9 : shortcutStep^[27] 96469012 = 127325 ∧ oddc 27 96469012 = 11 := by decide
theorem r10 : shortcutStep^[27] 868221107 = 3437761 ∧ oddc 27 868221107 = 12 := by decide
theorem r11 : shortcutStep^[27] 96469003 = 127325 ∧ oddc 27 96469003 = 11 := by decide
theorem r12 : shortcutStep^[27] 868221026 = 3437761 ∧ oddc 27 868221026 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (96469012 + 1207959552*m)) :
    P (96469012 + 1207959552*m) ↔ P (9*(96469012 + 1207959552*m) - 1) := by
  have hB : Bottom (96469012 + 1207959552*m) := Or.inl ((mod_fact 96469012 1207959552 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (96469012 + 1207959552*m) ↔ P (127325 + 1594323*m) := form_run hp 96469012 27 11 127325 2 1207959552 1594323 m r9.1 r9.2 (by norm_num) (by norm_num)
  have s9 : P (868221107 + 10871635968*m) ↔ P (3437761 + 43046721*m) := form_run hp 868221107 27 12 3437761 4 10871635968 43046721 m r10.1 r10.2 (by norm_num) (by norm_num)
  have q1 : P (96469003 + 1207959552*m) ↔ P (868221026 + 10871635968*m) := by
    rw [← nine 96469003 1207959552 868221026 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 96469003 1207959552 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 96469003 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (96469003 + 1207959552*m) ↔ P (127325 + 1594323*m) := form_run hp 96469003 27 11 127325 2 1207959552 1594323 m r11.1 r11.2 (by norm_num) (by norm_num)
  have up1 : P (868221026 + 10871635968*m) ↔ P (3437761 + 43046721*m) := form_run hp 868221026 27 12 3437761 4 10871635968 43046721 m r12.1 r12.2 (by norm_num) (by norm_num)
  have t1 : P (127325 + 1594323*m) ↔ P (3437761 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 96469012 1207959552 868221107 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c288_23

/-! ### Class n = 59 mod 576  (B = 247463956 + 2415919104 m), 4 helpers -/
namespace c576_59
theorem r13 : shortcutStep^[28] 247463956 = 1469771 ∧ oddc 28 247463956 = 13 := by decide
theorem r14 : shortcutStep^[28] 2227175603 = 1469767 ∧ oddc 28 2227175603 = 11 := by decide
theorem r15 : shortcutStep^[26] 185598514 = 13227947 ∧ oddc 26 185598514 = 14 := by decide
theorem r16 : shortcutStep^[26] 1670386625 = 1469771 ∧ oddc 26 1670386625 = 10 := by decide
theorem r17 : shortcutStep^[24] 46399627 = 13227947 ∧ oddc 24 46399627 = 14 := by decide
theorem r18 : shortcutStep^[24] 417596642 = 54436 ∧ oddc 24 417596642 = 7 := by decide
theorem r19 : shortcutStep^[20] 8699851 = 54436 ∧ oddc 20 8699851 = 8 := by decide
theorem r20 : shortcutStep^[20] 78298658 = 4409275 ∧ oddc 20 78298658 = 10 := by decide
theorem r21 : shortcutStep^[21] 1933300 = 1469767 ∧ oddc 21 1933300 = 13 := by decide
theorem r22 : shortcutStep^[21] 17399699 = 4409275 ∧ oddc 21 17399699 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (247463956 + 2415919104*m)) :
    P (247463956 + 2415919104*m) ↔ P (9*(247463956 + 2415919104*m) - 1) := by
  have hB : Bottom (247463956 + 2415919104*m) := Or.inl ((mod_fact 247463956 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (247463956 + 2415919104*m) ↔ P (1469771 + 14348907*m) := form_run hp 247463956 28 13 1469771 2 2415919104 14348907 m r13.1 r13.2 (by norm_num) (by norm_num)
  have s9 : P (2227175603 + 21743271936*m) ↔ P (1469767 + 14348907*m) := form_run hp 2227175603 28 11 1469767 4 21743271936 14348907 m r14.1 r14.2 (by norm_num) (by norm_num)
  have q1 : P (185598514 + 1811939328*m) ↔ P (1670386625 + 16307453952*m) := by
    rw [← nine 185598514 1811939328 1670386625 16307453952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 185598514 1811939328 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 185598514 1811939328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (185598514 + 1811939328*m) ↔ P (13227947 + 129140163*m) := form_run hp 185598514 26 14 13227947 3 1811939328 129140163 m r15.1 r15.2 (by norm_num) (by norm_num)
  have up1 : P (1670386625 + 16307453952*m) ↔ P (1469771 + 14348907*m) := form_run hp 1670386625 26 10 1469771 5 16307453952 14348907 m r16.1 r16.2 (by norm_num) (by norm_num)
  have t1 : P (1469771 + 14348907*m) ↔ P (13227947 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (46399627 + 452984832*m) ↔ P (417596642 + 4076863488*m) := by
    rw [← nine 46399627 452984832 417596642 4076863488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 46399627 452984832 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 46399627 452984832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (46399627 + 452984832*m) ↔ P (13227947 + 129140163*m) := form_run hp 46399627 24 14 13227947 3 452984832 129140163 m r17.1 r17.2 (by norm_num) (by norm_num)
  have up2 : P (417596642 + 4076863488*m) ↔ P (54436 + 531441*m) := form_run hp 417596642 24 7 54436 5 4076863488 531441 m r18.1 r18.2 (by norm_num) (by norm_num)
  have t2 : P (13227947 + 129140163*m) ↔ P (54436 + 531441*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (8699851 + 84934656*m) ↔ P (78298658 + 764411904*m) := by
    rw [← nine 8699851 84934656 78298658 764411904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 8699851 84934656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8699851 84934656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (8699851 + 84934656*m) ↔ P (54436 + 531441*m) := form_run hp 8699851 20 8 54436 4 84934656 531441 m r19.1 r19.2 (by norm_num) (by norm_num)
  have up3 : P (78298658 + 764411904*m) ↔ P (4409275 + 43046721*m) := form_run hp 78298658 20 10 4409275 6 764411904 43046721 m r20.1 r20.2 (by norm_num) (by norm_num)
  have t3 : P (54436 + 531441*m) ↔ P (4409275 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (1933300 + 18874368*m) ↔ P (17399699 + 169869312*m) := by
    rw [← nine 1933300 18874368 17399699 169869312 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 1933300 18874368 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 1933300 18874368 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1933300 + 18874368*m) ↔ P (1469767 + 14348907*m) := form_run hp 1933300 21 13 1469767 2 18874368 14348907 m r21.1 r21.2 (by norm_num) (by norm_num)
  have up4 : P (17399699 + 169869312*m) ↔ P (4409275 + 43046721*m) := form_run hp 17399699 21 12 4409275 4 169869312 43046721 m r22.1 r22.2 (by norm_num) (by norm_num)
  have t4 : P (4409275 + 43046721*m) ↔ P (1469767 + 14348907*m) := up4.symm.trans (q4.symm.trans lo4)
  rw [nine 247463956 2415919104 2227175603 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_59

/-! ### Class n = 95 mod 576  (B = 398458900 + 2415919104 m), 6 helpers -/
namespace c576_95
theorem r23 : shortcutStep^[28] 398458900 = 7099730 ∧ oddc 28 398458900 = 14 := by decide
theorem r24 : shortcutStep^[28] 3586130099 = 7099721 ∧ oddc 28 3586130099 = 12 := by decide
theorem r25 : shortcutStep^[12] 359018443 = 7099730 ∧ oddc 12 359018443 = 4 := by decide
theorem r26 : shortcutStep^[12] 3231165986 = 575078129 ∧ oddc 12 3231165986 = 6 := by decide
theorem r27 : shortcutStep^[22] 168100084 = 9739 ∧ oddc 22 168100084 = 5 := by decide
theorem r28 : shortcutStep^[22] 1512900755 = 575078129 ∧ oddc 22 1512900755 = 13 := by decide
theorem r29 : shortcutStep^[19] 7004107 = 9739 ∧ oddc 19 7004107 = 6 := by decide
theorem r30 : shortcutStep^[19] 63036962 = 7099670 ∧ oddc 19 63036962 = 10 := by decide
theorem r31 : shortcutStep^[22] 18677620 = 788854 ∧ oddc 22 18677620 = 11 := by decide
theorem r32 : shortcutStep^[22] 168098579 = 7099670 ∧ oddc 22 168098579 = 11 := by decide
theorem r33 : shortcutStep^[23] 37355284 = 2366576 ∧ oddc 23 37355284 = 12 := by decide
theorem r34 : shortcutStep^[23] 336197555 = 788854 ∧ oddc 23 336197555 = 9 := by decide
theorem r35 : shortcutStep^[28] 398458891 = 2366576 ∧ oddc 28 398458891 = 13 := by decide
theorem r36 : shortcutStep^[28] 3586130018 = 7099721 ∧ oddc 28 3586130018 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (398458900 + 2415919104*m)) :
    P (398458900 + 2415919104*m) ↔ P (9*(398458900 + 2415919104*m) - 1) := by
  have hB : Bottom (398458900 + 2415919104*m) := Or.inl ((mod_fact 398458900 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (398458900 + 2415919104*m) ↔ P (7099730 + 43046721*m) := form_run hp 398458900 28 14 7099730 2 2415919104 43046721 m r23.1 r23.2 (by norm_num) (by norm_num)
  have s9 : P (3586130099 + 21743271936*m) ↔ P (7099721 + 43046721*m) := form_run hp 3586130099 28 12 7099721 4 21743271936 43046721 m r24.1 r24.2 (by norm_num) (by norm_num)
  have q1 : P (359018443 + 2176782336*m) ↔ P (3231165986 + 19591041024*m) := by
    rw [← nine 359018443 2176782336 3231165986 19591041024 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 359018443 2176782336 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 359018443 2176782336 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (359018443 + 2176782336*m) ↔ P (7099730 + 43046721*m) := form_run hp 359018443 12 4 7099730 12 2176782336 43046721 m r25.1 r25.2 (by norm_num) (by norm_num)
  have up1 : P (3231165986 + 19591041024*m) ↔ P (575078129 + 3486784401*m) := form_run hp 3231165986 12 6 575078129 14 19591041024 3486784401 m r26.1 r26.2 (by norm_num) (by norm_num)
  have t1 : P (7099730 + 43046721*m) ↔ P (575078129 + 3486784401*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (168100084 + 1019215872*m) ↔ P (1512900755 + 9172942848*m) := by
    rw [← nine 168100084 1019215872 1512900755 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 168100084 1019215872 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 168100084 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (168100084 + 1019215872*m) ↔ P (9739 + 59049*m) := form_run hp 168100084 22 5 9739 5 1019215872 59049 m r27.1 r27.2 (by norm_num) (by norm_num)
  have up2 : P (1512900755 + 9172942848*m) ↔ P (575078129 + 3486784401*m) := form_run hp 1512900755 22 13 575078129 7 9172942848 3486784401 m r28.1 r28.2 (by norm_num) (by norm_num)
  have t2 : P (575078129 + 3486784401*m) ↔ P (9739 + 59049*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (7004107 + 42467328*m) ↔ P (63036962 + 382205952*m) := by
    rw [← nine 7004107 42467328 63036962 382205952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7004107 42467328 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7004107 42467328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7004107 + 42467328*m) ↔ P (9739 + 59049*m) := form_run hp 7004107 19 6 9739 4 42467328 59049 m r29.1 r29.2 (by norm_num) (by norm_num)
  have up3 : P (63036962 + 382205952*m) ↔ P (7099670 + 43046721*m) := form_run hp 63036962 19 10 7099670 6 382205952 43046721 m r30.1 r30.2 (by norm_num) (by norm_num)
  have t3 : P (9739 + 59049*m) ↔ P (7099670 + 43046721*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (18677620 + 113246208*m) ↔ P (168098579 + 1019215872*m) := by
    rw [← nine 18677620 113246208 168098579 1019215872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 18677620 113246208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 18677620 113246208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (18677620 + 113246208*m) ↔ P (788854 + 4782969*m) := form_run hp 18677620 22 11 788854 3 113246208 4782969 m r31.1 r31.2 (by norm_num) (by norm_num)
  have up4 : P (168098579 + 1019215872*m) ↔ P (7099670 + 43046721*m) := form_run hp 168098579 22 11 7099670 5 1019215872 43046721 m r32.1 r32.2 (by norm_num) (by norm_num)
  have t4 : P (7099670 + 43046721*m) ↔ P (788854 + 4782969*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (37355284 + 226492416*m) ↔ P (336197555 + 2038431744*m) := by
    rw [← nine 37355284 226492416 336197555 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 37355284 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 37355284 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (37355284 + 226492416*m) ↔ P (2366576 + 14348907*m) := form_run hp 37355284 23 12 2366576 3 226492416 14348907 m r33.1 r33.2 (by norm_num) (by norm_num)
  have up5 : P (336197555 + 2038431744*m) ↔ P (788854 + 4782969*m) := form_run hp 336197555 23 9 788854 5 2038431744 4782969 m r34.1 r34.2 (by norm_num) (by norm_num)
  have t5 : P (788854 + 4782969*m) ↔ P (2366576 + 14348907*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (398458891 + 2415919104*m) ↔ P (3586130018 + 21743271936*m) := by
    rw [← nine 398458891 2415919104 3586130018 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 398458891 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 398458891 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (398458891 + 2415919104*m) ↔ P (2366576 + 14348907*m) := form_run hp 398458891 28 13 2366576 2 2415919104 14348907 m r35.1 r35.2 (by norm_num) (by norm_num)
  have up6 : P (3586130018 + 21743271936*m) ↔ P (7099721 + 43046721*m) := form_run hp 3586130018 28 12 7099721 4 21743271936 43046721 m r36.1 r36.2 (by norm_num) (by norm_num)
  have t6 : P (2366576 + 14348907*m) ↔ P (7099721 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 398458900 2415919104 3586130099 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c576_95

/-! ### Class n = 203 mod 576  (B = 851443732 + 2415919104 m), 7 helpers -/
namespace c576_203
theorem r37 : shortcutStep^[28] 851443732 = 1685666 ∧ oddc 28 851443732 = 12 := by decide
theorem r38 : shortcutStep^[28] 7662993587 = 5056994 ∧ oddc 28 7662993587 = 11 := by decide
theorem r39 : shortcutStep^[24] 159645844 = 561890 ∧ oddc 24 159645844 = 10 := by decide
theorem r40 : shortcutStep^[24] 1436812595 = 1685666 ∧ oddc 24 1436812595 = 9 := by decide
theorem r41 : shortcutStep^[26] 212861044 = 561890 ∧ oddc 26 212861044 = 11 := by decide
theorem r42 : shortcutStep^[26] 1915749395 = 409616686 ∧ oddc 26 1915749395 = 15 := by decide
theorem r43 : shortcutStep^[23] 79822891 = 5056997 ∧ oddc 23 79822891 = 12 := by decide
theorem r44 : shortcutStep^[23] 718406018 = 409616686 ∧ oddc 23 718406018 = 14 := by decide
theorem r45 : shortcutStep^[27] 425722132 = 187298 ∧ oddc 27 425722132 = 10 := by decide
theorem r46 : shortcutStep^[27] 3831499187 = 5056997 ∧ oddc 27 3831499187 = 11 := by decide
theorem r47 : shortcutStep^[21] 19955476 = 187298 ∧ oddc 21 19955476 = 9 := by decide
theorem r48 : shortcutStep^[21] 179599283 = 62432 ∧ oddc 21 179599283 = 6 := by decide
theorem r49 : shortcutStep^[15] 25256404 = 62432 ∧ oddc 15 25256404 = 4 := by decide
theorem r50 : shortcutStep^[15] 227307635 = 5056985 ∧ oddc 15 227307635 = 6 := by decide
theorem r51 : shortcutStep^[21] 6651892 = 5056994 ∧ oddc 21 6651892 = 13 := by decide
theorem r52 : shortcutStep^[21] 59867027 = 5056985 ∧ oddc 21 59867027 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (851443732 + 2415919104*m)) :
    P (851443732 + 2415919104*m) ↔ P (9*(851443732 + 2415919104*m) - 1) := by
  have hB : Bottom (851443732 + 2415919104*m) := Or.inl ((mod_fact 851443732 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (851443732 + 2415919104*m) ↔ P (1685666 + 4782969*m) := form_run hp 851443732 28 12 1685666 2 2415919104 4782969 m r37.1 r37.2 (by norm_num) (by norm_num)
  have s9 : P (7662993587 + 21743271936*m) ↔ P (5056994 + 14348907*m) := form_run hp 7662993587 28 11 5056994 4 21743271936 14348907 m r38.1 r38.2 (by norm_num) (by norm_num)
  have q1 : P (159645844 + 452984832*m) ↔ P (1436812595 + 4076863488*m) := by
    rw [← nine 159645844 452984832 1436812595 4076863488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 159645844 452984832 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 159645844 452984832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (159645844 + 452984832*m) ↔ P (561890 + 1594323*m) := form_run hp 159645844 24 10 561890 3 452984832 1594323 m r39.1 r39.2 (by norm_num) (by norm_num)
  have up1 : P (1436812595 + 4076863488*m) ↔ P (1685666 + 4782969*m) := form_run hp 1436812595 24 9 1685666 5 4076863488 4782969 m r40.1 r40.2 (by norm_num) (by norm_num)
  have t1 : P (1685666 + 4782969*m) ↔ P (561890 + 1594323*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (212861044 + 603979776*m) ↔ P (1915749395 + 5435817984*m) := by
    rw [← nine 212861044 603979776 1915749395 5435817984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 212861044 603979776 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 212861044 603979776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (212861044 + 603979776*m) ↔ P (561890 + 1594323*m) := form_run hp 212861044 26 11 561890 2 603979776 1594323 m r41.1 r41.2 (by norm_num) (by norm_num)
  have up2 : P (1915749395 + 5435817984*m) ↔ P (409616686 + 1162261467*m) := form_run hp 1915749395 26 15 409616686 4 5435817984 1162261467 m r42.1 r42.2 (by norm_num) (by norm_num)
  have t2 : P (561890 + 1594323*m) ↔ P (409616686 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (79822891 + 226492416*m) ↔ P (718406018 + 2038431744*m) := by
    rw [← nine 79822891 226492416 718406018 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 79822891 226492416 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 79822891 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (79822891 + 226492416*m) ↔ P (5056997 + 14348907*m) := form_run hp 79822891 23 12 5056997 3 226492416 14348907 m r43.1 r43.2 (by norm_num) (by norm_num)
  have up3 : P (718406018 + 2038431744*m) ↔ P (409616686 + 1162261467*m) := form_run hp 718406018 23 14 409616686 5 2038431744 1162261467 m r44.1 r44.2 (by norm_num) (by norm_num)
  have t3 : P (409616686 + 1162261467*m) ↔ P (5056997 + 14348907*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (425722132 + 1207959552*m) ↔ P (3831499187 + 10871635968*m) := by
    rw [← nine 425722132 1207959552 3831499187 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 425722132 1207959552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 425722132 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (425722132 + 1207959552*m) ↔ P (187298 + 531441*m) := form_run hp 425722132 27 10 187298 2 1207959552 531441 m r45.1 r45.2 (by norm_num) (by norm_num)
  have up4 : P (3831499187 + 10871635968*m) ↔ P (5056997 + 14348907*m) := form_run hp 3831499187 27 11 5056997 4 10871635968 14348907 m r46.1 r46.2 (by norm_num) (by norm_num)
  have t4 : P (5056997 + 14348907*m) ↔ P (187298 + 531441*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (19955476 + 56623104*m) ↔ P (179599283 + 509607936*m) := by
    rw [← nine 19955476 56623104 179599283 509607936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 19955476 56623104 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 19955476 56623104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (19955476 + 56623104*m) ↔ P (187298 + 531441*m) := form_run hp 19955476 21 9 187298 3 56623104 531441 m r47.1 r47.2 (by norm_num) (by norm_num)
  have up5 : P (179599283 + 509607936*m) ↔ P (62432 + 177147*m) := form_run hp 179599283 21 6 62432 5 509607936 177147 m r48.1 r48.2 (by norm_num) (by norm_num)
  have t5 : P (187298 + 531441*m) ↔ P (62432 + 177147*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (25256404 + 71663616*m) ↔ P (227307635 + 644972544*m) := by
    rw [← nine 25256404 71663616 227307635 644972544 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 25256404 71663616 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 25256404 71663616 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (25256404 + 71663616*m) ↔ P (62432 + 177147*m) := form_run hp 25256404 15 4 62432 7 71663616 177147 m r49.1 r49.2 (by norm_num) (by norm_num)
  have up6 : P (227307635 + 644972544*m) ↔ P (5056985 + 14348907*m) := form_run hp 227307635 15 6 5056985 9 644972544 14348907 m r50.1 r50.2 (by norm_num) (by norm_num)
  have t6 : P (62432 + 177147*m) ↔ P (5056985 + 14348907*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (6651892 + 18874368*m) ↔ P (59867027 + 169869312*m) := by
    rw [← nine 6651892 18874368 59867027 169869312 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 6651892 18874368 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 6651892 18874368 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (6651892 + 18874368*m) ↔ P (5056994 + 14348907*m) := form_run hp 6651892 21 13 5056994 2 18874368 14348907 m r51.1 r51.2 (by norm_num) (by norm_num)
  have up7 : P (59867027 + 169869312*m) ↔ P (5056985 + 14348907*m) := form_run hp 59867027 21 11 5056985 4 169869312 14348907 m r52.1 r52.2 (by norm_num) (by norm_num)
  have t7 : P (5056985 + 14348907*m) ↔ P (5056994 + 14348907*m) := up7.symm.trans (q7.symm.trans lo7)
  rw [nine 851443732 2415919104 7662993587 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (s9.symm))))))))
end c576_203

/-! ### Class n = 239 mod 576  (B = 1002438676 + 2415919104 m), 1 helpers -/
namespace c576_239
theorem r53 : shortcutStep^[28] 1002438676 = 1984601 ∧ oddc 28 1002438676 = 12 := by decide
theorem r54 : shortcutStep^[28] 9021948083 = 17861401 ∧ oddc 28 9021948083 = 12 := by decide
theorem r55 : shortcutStep^[28] 1002438667 = 1984601 ∧ oddc 28 1002438667 = 12 := by decide
theorem r56 : shortcutStep^[28] 9021948002 = 17861401 ∧ oddc 28 9021948002 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1002438676 + 2415919104*m)) :
    P (1002438676 + 2415919104*m) ↔ P (9*(1002438676 + 2415919104*m) - 1) := by
  have hB : Bottom (1002438676 + 2415919104*m) := Or.inl ((mod_fact 1002438676 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1002438676 + 2415919104*m) ↔ P (1984601 + 4782969*m) := form_run hp 1002438676 28 12 1984601 2 2415919104 4782969 m r53.1 r53.2 (by norm_num) (by norm_num)
  have s9 : P (9021948083 + 21743271936*m) ↔ P (17861401 + 43046721*m) := form_run hp 9021948083 28 12 17861401 4 21743271936 43046721 m r54.1 r54.2 (by norm_num) (by norm_num)
  have q1 : P (1002438667 + 2415919104*m) ↔ P (9021948002 + 21743271936*m) := by
    rw [← nine 1002438667 2415919104 9021948002 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1002438667 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1002438667 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1002438667 + 2415919104*m) ↔ P (1984601 + 4782969*m) := form_run hp 1002438667 28 12 1984601 2 2415919104 4782969 m r55.1 r55.2 (by norm_num) (by norm_num)
  have up1 : P (9021948002 + 21743271936*m) ↔ P (17861401 + 43046721*m) := form_run hp 9021948002 28 12 17861401 4 21743271936 43046721 m r56.1 r56.2 (by norm_num) (by norm_num)
  have t1 : P (1984601 + 4782969*m) ↔ P (17861401 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  rw [nine 1002438676 2415919104 9021948083 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (s9.symm))
end c576_239

/-! ### Class n = 257 mod 576  (B = 1077936148 + 2415919104 m), 4 helpers -/
namespace c576_257
theorem r57 : shortcutStep^[28] 1077936148 = 2134070 ∧ oddc 28 1077936148 = 12 := by decide
theorem r58 : shortcutStep^[28] 9701425331 = 57619835 ∧ oddc 28 9701425331 = 13 := by decide
theorem r59 : shortcutStep^[27] 538968628 = 79040 ∧ oddc 27 538968628 = 9 := by decide
theorem r60 : shortcutStep^[27] 4850717651 = 2134070 ∧ oddc 27 4850717651 = 10 := by decide
theorem r61 : shortcutStep^[23] 33685435 = 79040 ∧ oddc 23 33685435 = 9 := by decide
theorem r62 : shortcutStep^[23] 303168914 = 2134064 ∧ oddc 23 303168914 = 10 := by decide
theorem r63 : shortcutStep^[23] 101056276 = 711356 ∧ oddc 23 101056276 = 10 := by decide
theorem r64 : shortcutStep^[23] 909506483 = 2134064 ∧ oddc 23 909506483 = 9 := by decide
theorem r65 : shortcutStep^[28] 1077936139 = 711356 ∧ oddc 28 1077936139 = 11 := by decide
theorem r66 : shortcutStep^[28] 9701425250 = 57619835 ∧ oddc 28 9701425250 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1077936148 + 2415919104*m)) :
    P (1077936148 + 2415919104*m) ↔ P (9*(1077936148 + 2415919104*m) - 1) := by
  have hB : Bottom (1077936148 + 2415919104*m) := Or.inl ((mod_fact 1077936148 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1077936148 + 2415919104*m) ↔ P (2134070 + 4782969*m) := form_run hp 1077936148 28 12 2134070 2 2415919104 4782969 m r57.1 r57.2 (by norm_num) (by norm_num)
  have s9 : P (9701425331 + 21743271936*m) ↔ P (57619835 + 129140163*m) := form_run hp 9701425331 28 13 57619835 4 21743271936 129140163 m r58.1 r58.2 (by norm_num) (by norm_num)
  have q1 : P (538968628 + 1207959552*m) ↔ P (4850717651 + 10871635968*m) := by
    rw [← nine 538968628 1207959552 4850717651 10871635968 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 538968628 1207959552 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 538968628 1207959552 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (538968628 + 1207959552*m) ↔ P (79040 + 177147*m) := form_run hp 538968628 27 9 79040 2 1207959552 177147 m r59.1 r59.2 (by norm_num) (by norm_num)
  have up1 : P (4850717651 + 10871635968*m) ↔ P (2134070 + 4782969*m) := form_run hp 4850717651 27 10 2134070 4 10871635968 4782969 m r60.1 r60.2 (by norm_num) (by norm_num)
  have t1 : P (2134070 + 4782969*m) ↔ P (79040 + 177147*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (33685435 + 75497472*m) ↔ P (303168914 + 679477248*m) := by
    rw [← nine 33685435 75497472 303168914 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 33685435 75497472 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33685435 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (33685435 + 75497472*m) ↔ P (79040 + 177147*m) := form_run hp 33685435 23 9 79040 2 75497472 177147 m r61.1 r61.2 (by norm_num) (by norm_num)
  have up2 : P (303168914 + 679477248*m) ↔ P (2134064 + 4782969*m) := form_run hp 303168914 23 10 2134064 4 679477248 4782969 m r62.1 r62.2 (by norm_num) (by norm_num)
  have t2 : P (79040 + 177147*m) ↔ P (2134064 + 4782969*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (101056276 + 226492416*m) ↔ P (909506483 + 2038431744*m) := by
    rw [← nine 101056276 226492416 909506483 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 101056276 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 101056276 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (101056276 + 226492416*m) ↔ P (711356 + 1594323*m) := form_run hp 101056276 23 10 711356 3 226492416 1594323 m r63.1 r63.2 (by norm_num) (by norm_num)
  have up3 : P (909506483 + 2038431744*m) ↔ P (2134064 + 4782969*m) := form_run hp 909506483 23 9 2134064 5 2038431744 4782969 m r64.1 r64.2 (by norm_num) (by norm_num)
  have t3 : P (2134064 + 4782969*m) ↔ P (711356 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (1077936139 + 2415919104*m) ↔ P (9701425250 + 21743271936*m) := by
    rw [← nine 1077936139 2415919104 9701425250 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1077936139 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1077936139 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (1077936139 + 2415919104*m) ↔ P (711356 + 1594323*m) := form_run hp 1077936139 28 11 711356 2 2415919104 1594323 m r65.1 r65.2 (by norm_num) (by norm_num)
  have up4 : P (9701425250 + 21743271936*m) ↔ P (57619835 + 129140163*m) := form_run hp 9701425250 28 13 57619835 4 21743271936 129140163 m r66.1 r66.2 (by norm_num) (by norm_num)
  have t4 : P (711356 + 1594323*m) ↔ P (57619835 + 129140163*m) := lo4.symm.trans (q4.trans up4)
  rw [nine 1077936148 2415919104 9701425331 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (s9.symm)))))
end c576_257

/-! ### Class n = 275 mod 576  (B = 1153433620 + 2415919104 m), 3 helpers -/
namespace c576_275
theorem r67 : shortcutStep^[28] 1153433620 = 761179 ∧ oddc 28 1153433620 = 11 := by decide
theorem r68 : shortcutStep^[28] 10380902579 = 6850607 ∧ oddc 28 10380902579 = 11 := by decide
theorem r69 : shortcutStep^[20] 40550347 = 761179 ∧ oddc 20 40550347 = 9 := by decide
theorem r70 : shortcutStep^[20] 364953122 = 20551796 ∧ oddc 20 364953122 = 10 := by decide
theorem r71 : shortcutStep^[21] 9011188 = 2283536 ∧ oddc 21 9011188 = 12 := by decide
theorem r72 : shortcutStep^[21] 81100691 = 20551796 ∧ oddc 21 81100691 = 12 := by decide
theorem r73 : shortcutStep^[28] 1153433611 = 2283536 ∧ oddc 28 1153433611 = 12 := by decide
theorem r74 : shortcutStep^[28] 10380902498 = 6850607 ∧ oddc 28 10380902498 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1153433620 + 2415919104*m)) :
    P (1153433620 + 2415919104*m) ↔ P (9*(1153433620 + 2415919104*m) - 1) := by
  have hB : Bottom (1153433620 + 2415919104*m) := Or.inl ((mod_fact 1153433620 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1153433620 + 2415919104*m) ↔ P (761179 + 1594323*m) := form_run hp 1153433620 28 11 761179 2 2415919104 1594323 m r67.1 r67.2 (by norm_num) (by norm_num)
  have s9 : P (10380902579 + 21743271936*m) ↔ P (6850607 + 14348907*m) := form_run hp 10380902579 28 11 6850607 4 21743271936 14348907 m r68.1 r68.2 (by norm_num) (by norm_num)
  have q1 : P (40550347 + 84934656*m) ↔ P (364953122 + 764411904*m) := by
    rw [← nine 40550347 84934656 364953122 764411904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 40550347 84934656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 40550347 84934656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (40550347 + 84934656*m) ↔ P (761179 + 1594323*m) := form_run hp 40550347 20 9 761179 4 84934656 1594323 m r69.1 r69.2 (by norm_num) (by norm_num)
  have up1 : P (364953122 + 764411904*m) ↔ P (20551796 + 43046721*m) := form_run hp 364953122 20 10 20551796 6 764411904 43046721 m r70.1 r70.2 (by norm_num) (by norm_num)
  have t1 : P (761179 + 1594323*m) ↔ P (20551796 + 43046721*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (9011188 + 18874368*m) ↔ P (81100691 + 169869312*m) := by
    rw [← nine 9011188 18874368 81100691 169869312 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 9011188 18874368 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 9011188 18874368 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (9011188 + 18874368*m) ↔ P (2283536 + 4782969*m) := form_run hp 9011188 21 12 2283536 2 18874368 4782969 m r71.1 r71.2 (by norm_num) (by norm_num)
  have up2 : P (81100691 + 169869312*m) ↔ P (20551796 + 43046721*m) := form_run hp 81100691 21 12 20551796 4 169869312 43046721 m r72.1 r72.2 (by norm_num) (by norm_num)
  have t2 : P (20551796 + 43046721*m) ↔ P (2283536 + 4782969*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (1153433611 + 2415919104*m) ↔ P (10380902498 + 21743271936*m) := by
    rw [← nine 1153433611 2415919104 10380902498 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1153433611 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1153433611 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (1153433611 + 2415919104*m) ↔ P (2283536 + 4782969*m) := form_run hp 1153433611 28 12 2283536 2 2415919104 4782969 m r73.1 r73.2 (by norm_num) (by norm_num)
  have up3 : P (10380902498 + 21743271936*m) ↔ P (6850607 + 14348907*m) := form_run hp 10380902498 28 11 6850607 4 21743271936 14348907 m r74.1 r74.2 (by norm_num) (by norm_num)
  have t3 : P (2283536 + 4782969*m) ↔ P (6850607 + 14348907*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 1153433620 2415919104 10380902579 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c576_275

/-! ### Class n = 383 mod 576  (B = 1606418452 + 2415919104 m), 15 helpers -/
namespace c576_383
theorem r75 : shortcutStep^[28] 1606418452 = 9541030 ∧ oddc 28 1606418452 = 13 := by decide
theorem r76 : shortcutStep^[28] 14457766067 = 9541027 ∧ oddc 28 14457766067 = 11 := by decide
theorem r77 : shortcutStep^[20] 1524843019 = 85869271 ∧ oddc 20 1524843019 = 10 := by decide
theorem r78 : shortcutStep^[20] 13723587170 = 9541030 ∧ oddc 20 13723587170 = 6 := by decide
theorem r79 : shortcutStep^[22] 677708011 = 85869271 ∧ oddc 22 677708011 = 12 := by decide
theorem r80 : shortcutStep^[22] 6099372098 = 257607811 ∧ oddc 22 6099372098 = 11 := by decide
theorem r81 : shortcutStep^[23] 150601780 = 1060118 ∧ oddc 23 150601780 = 10 := by decide
theorem r82 : shortcutStep^[23] 1355416019 = 257607811 ∧ oddc 23 1355416019 = 13 := by decide
theorem r83 : shortcutStep^[25] 200802484 = 1060118 ∧ oddc 25 200802484 = 11 := by decide
theorem r84 : shortcutStep^[25] 1807222355 = 28623107 ∧ oddc 25 1807222355 = 12 := by decide
theorem r85 : shortcutStep^[22] 25100308 = 13088 ∧ oddc 22 25100308 = 7 := by decide
theorem r86 : shortcutStep^[22] 225902771 = 28623107 ∧ oddc 22 225902771 = 12 := by decide
theorem r87 : shortcutStep^[25] 200802772 = 13088 ∧ oddc 25 200802772 = 7 := by decide
theorem r88 : shortcutStep^[25] 1807224947 = 28623149 ∧ oddc 25 1807224947 = 12 := by decide
theorem r89 : shortcutStep^[22] 225903115 = 28623149 ∧ oddc 22 225903115 = 12 := by decide
theorem r90 : shortcutStep^[22] 2033128034 = 3180350 ∧ oddc 22 2033128034 = 8 := by decide
theorem r91 : shortcutStep^[24] 100401364 = 1060127 ∧ oddc 24 100401364 = 11 := by decide
theorem r92 : shortcutStep^[24] 903612275 = 3180350 ∧ oddc 24 903612275 = 10 := by decide
theorem r93 : shortcutStep^[7] 186139 = 1060127 ∧ oddc 7 186139 = 6 := by decide
theorem r94 : shortcutStep^[7] 1675250 = 1060121 ∧ oddc 7 1675250 = 4 := by decide
theorem r95 : shortcutStep^[19] 9412651 = 1060121 ∧ oddc 19 9412651 = 10 := by decide
theorem r96 : shortcutStep^[19] 84713858 = 9541073 ∧ oddc 19 84713858 = 10 := by decide
theorem r97 : shortcutStep^[21] 112951819 = 9541073 ∧ oddc 21 112951819 = 11 := by decide
theorem r98 : shortcutStep^[21] 1016566370 = 117791 ∧ oddc 21 1016566370 = 5 := by decide
theorem r99 : shortcutStep^[14] 23825620 = 117791 ∧ oddc 14 23825620 = 4 := by decide
theorem r100 : shortcutStep^[14] 214430579 = 9541010 ∧ oddc 14 214430579 = 6 := by decide
theorem r101 : shortcutStep^[22] 75300724 = 9541016 ∧ oddc 22 75300724 = 12 := by decide
theorem r102 : shortcutStep^[22] 677706515 = 9541010 ∧ oddc 22 677706515 = 10 := by decide
theorem r103 : shortcutStep^[23] 150601492 = 3180343 ∧ oddc 23 150601492 = 11 := by decide
theorem r104 : shortcutStep^[23] 1355413427 = 9541016 ∧ oddc 23 1355413427 = 10 := by decide
theorem r105 : shortcutStep^[28] 1606418443 = 3180343 ∧ oddc 28 1606418443 = 12 := by decide
theorem r106 : shortcutStep^[28] 14457765986 = 9541027 ∧ oddc 28 14457765986 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (1606418452 + 2415919104*m)) :
    P (1606418452 + 2415919104*m) ↔ P (9*(1606418452 + 2415919104*m) - 1) := by
  have hB : Bottom (1606418452 + 2415919104*m) := Or.inl ((mod_fact 1606418452 2415919104 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (1606418452 + 2415919104*m) ↔ P (9541030 + 14348907*m) := form_run hp 1606418452 28 13 9541030 2 2415919104 14348907 m r75.1 r75.2 (by norm_num) (by norm_num)
  have s9 : P (14457766067 + 21743271936*m) ↔ P (9541027 + 14348907*m) := form_run hp 14457766067 28 11 9541027 4 21743271936 14348907 m r76.1 r76.2 (by norm_num) (by norm_num)
  have q1 : P (1524843019 + 2293235712*m) ↔ P (13723587170 + 20639121408*m) := by
    rw [← nine 1524843019 2293235712 13723587170 20639121408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1524843019 2293235712 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1524843019 2293235712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1524843019 + 2293235712*m) ↔ P (85869271 + 129140163*m) := form_run hp 1524843019 20 10 85869271 7 2293235712 129140163 m r77.1 r77.2 (by norm_num) (by norm_num)
  have up1 : P (13723587170 + 20639121408*m) ↔ P (9541030 + 14348907*m) := form_run hp 13723587170 20 6 9541030 9 20639121408 14348907 m r78.1 r78.2 (by norm_num) (by norm_num)
  have t1 : P (9541030 + 14348907*m) ↔ P (85869271 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (677708011 + 1019215872*m) ↔ P (6099372098 + 9172942848*m) := by
    rw [← nine 677708011 1019215872 6099372098 9172942848 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 677708011 1019215872 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 677708011 1019215872 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (677708011 + 1019215872*m) ↔ P (85869271 + 129140163*m) := form_run hp 677708011 22 12 85869271 5 1019215872 129140163 m r79.1 r79.2 (by norm_num) (by norm_num)
  have up2 : P (6099372098 + 9172942848*m) ↔ P (257607811 + 387420489*m) := form_run hp 6099372098 22 11 257607811 7 9172942848 387420489 m r80.1 r80.2 (by norm_num) (by norm_num)
  have t2 : P (85869271 + 129140163*m) ↔ P (257607811 + 387420489*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (150601780 + 226492416*m) ↔ P (1355416019 + 2038431744*m) := by
    rw [← nine 150601780 226492416 1355416019 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 150601780 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 150601780 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (150601780 + 226492416*m) ↔ P (1060118 + 1594323*m) := form_run hp 150601780 23 10 1060118 3 226492416 1594323 m r81.1 r81.2 (by norm_num) (by norm_num)
  have up3 : P (1355416019 + 2038431744*m) ↔ P (257607811 + 387420489*m) := form_run hp 1355416019 23 13 257607811 5 2038431744 387420489 m r82.1 r82.2 (by norm_num) (by norm_num)
  have t3 : P (257607811 + 387420489*m) ↔ P (1060118 + 1594323*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (200802484 + 301989888*m) ↔ P (1807222355 + 2717908992*m) := by
    rw [← nine 200802484 301989888 1807222355 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 200802484 301989888 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 200802484 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (200802484 + 301989888*m) ↔ P (1060118 + 1594323*m) := form_run hp 200802484 25 11 1060118 2 301989888 1594323 m r83.1 r83.2 (by norm_num) (by norm_num)
  have up4 : P (1807222355 + 2717908992*m) ↔ P (28623107 + 43046721*m) := form_run hp 1807222355 25 12 28623107 4 2717908992 43046721 m r84.1 r84.2 (by norm_num) (by norm_num)
  have t4 : P (1060118 + 1594323*m) ↔ P (28623107 + 43046721*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (25100308 + 37748736*m) ↔ P (225902771 + 339738624*m) := by
    rw [← nine 25100308 37748736 225902771 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 25100308 37748736 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 25100308 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (25100308 + 37748736*m) ↔ P (13088 + 19683*m) := form_run hp 25100308 22 7 13088 2 37748736 19683 m r85.1 r85.2 (by norm_num) (by norm_num)
  have up5 : P (225902771 + 339738624*m) ↔ P (28623107 + 43046721*m) := form_run hp 225902771 22 12 28623107 4 339738624 43046721 m r86.1 r86.2 (by norm_num) (by norm_num)
  have t5 : P (28623107 + 43046721*m) ↔ P (13088 + 19683*m) := up5.symm.trans (q5.symm.trans lo5)
  have q6 : P (200802772 + 301989888*m) ↔ P (1807224947 + 2717908992*m) := by
    rw [← nine 200802772 301989888 1807224947 2717908992 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 200802772 301989888 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 200802772 301989888 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (200802772 + 301989888*m) ↔ P (13088 + 19683*m) := form_run hp 200802772 25 7 13088 2 301989888 19683 m r87.1 r87.2 (by norm_num) (by norm_num)
  have up6 : P (1807224947 + 2717908992*m) ↔ P (28623149 + 43046721*m) := form_run hp 1807224947 25 12 28623149 4 2717908992 43046721 m r88.1 r88.2 (by norm_num) (by norm_num)
  have t6 : P (13088 + 19683*m) ↔ P (28623149 + 43046721*m) := lo6.symm.trans (q6.trans up6)
  have q7 : P (225903115 + 339738624*m) ↔ P (2033128034 + 3057647616*m) := by
    rw [← nine 225903115 339738624 2033128034 3057647616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 225903115 339738624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 225903115 339738624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo7 : P (225903115 + 339738624*m) ↔ P (28623149 + 43046721*m) := form_run hp 225903115 22 12 28623149 4 339738624 43046721 m r89.1 r89.2 (by norm_num) (by norm_num)
  have up7 : P (2033128034 + 3057647616*m) ↔ P (3180350 + 4782969*m) := form_run hp 2033128034 22 8 3180350 6 3057647616 4782969 m r90.1 r90.2 (by norm_num) (by norm_num)
  have t7 : P (28623149 + 43046721*m) ↔ P (3180350 + 4782969*m) := lo7.symm.trans (q7.trans up7)
  have q8 : P (100401364 + 150994944*m) ↔ P (903612275 + 1358954496*m) := by
    rw [← nine 100401364 150994944 903612275 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 100401364 150994944 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 100401364 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo8 : P (100401364 + 150994944*m) ↔ P (1060127 + 1594323*m) := form_run hp 100401364 24 11 1060127 2 150994944 1594323 m r91.1 r91.2 (by norm_num) (by norm_num)
  have up8 : P (903612275 + 1358954496*m) ↔ P (3180350 + 4782969*m) := form_run hp 903612275 24 10 3180350 4 1358954496 4782969 m r92.1 r92.2 (by norm_num) (by norm_num)
  have t8 : P (3180350 + 4782969*m) ↔ P (1060127 + 1594323*m) := up8.symm.trans (q8.symm.trans lo8)
  have q9 : P (186139 + 279936*m) ↔ P (1675250 + 2519424*m) := by
    rw [← nine 186139 279936 1675250 2519424 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 186139 279936 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 186139 279936 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo9 : P (186139 + 279936*m) ↔ P (1060127 + 1594323*m) := form_run hp 186139 7 6 1060127 7 279936 1594323 m r93.1 r93.2 (by norm_num) (by norm_num)
  have up9 : P (1675250 + 2519424*m) ↔ P (1060121 + 1594323*m) := form_run hp 1675250 7 4 1060121 9 2519424 1594323 m r94.1 r94.2 (by norm_num) (by norm_num)
  have t9 : P (1060127 + 1594323*m) ↔ P (1060121 + 1594323*m) := lo9.symm.trans (q9.trans up9)
  have q10 : P (9412651 + 14155776*m) ↔ P (84713858 + 127401984*m) := by
    rw [← nine 9412651 14155776 84713858 127401984 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9412651 14155776 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9412651 14155776 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo10 : P (9412651 + 14155776*m) ↔ P (1060121 + 1594323*m) := form_run hp 9412651 19 10 1060121 3 14155776 1594323 m r95.1 r95.2 (by norm_num) (by norm_num)
  have up10 : P (84713858 + 127401984*m) ↔ P (9541073 + 14348907*m) := form_run hp 84713858 19 10 9541073 5 127401984 14348907 m r96.1 r96.2 (by norm_num) (by norm_num)
  have t10 : P (1060121 + 1594323*m) ↔ P (9541073 + 14348907*m) := lo10.symm.trans (q10.trans up10)
  have q11 : P (112951819 + 169869312*m) ↔ P (1016566370 + 1528823808*m) := by
    rw [← nine 112951819 169869312 1016566370 1528823808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 112951819 169869312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 112951819 169869312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo11 : P (112951819 + 169869312*m) ↔ P (9541073 + 14348907*m) := form_run hp 112951819 21 11 9541073 4 169869312 14348907 m r97.1 r97.2 (by norm_num) (by norm_num)
  have up11 : P (1016566370 + 1528823808*m) ↔ P (117791 + 177147*m) := form_run hp 1016566370 21 5 117791 6 1528823808 177147 m r98.1 r98.2 (by norm_num) (by norm_num)
  have t11 : P (9541073 + 14348907*m) ↔ P (117791 + 177147*m) := lo11.symm.trans (q11.trans up11)
  have q12 : P (23825620 + 35831808*m) ↔ P (214430579 + 322486272*m) := by
    rw [← nine 23825620 35831808 214430579 322486272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 23825620 35831808 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 23825620 35831808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo12 : P (23825620 + 35831808*m) ↔ P (117791 + 177147*m) := form_run hp 23825620 14 4 117791 7 35831808 177147 m r99.1 r99.2 (by norm_num) (by norm_num)
  have up12 : P (214430579 + 322486272*m) ↔ P (9541010 + 14348907*m) := form_run hp 214430579 14 6 9541010 9 322486272 14348907 m r100.1 r100.2 (by norm_num) (by norm_num)
  have t12 : P (117791 + 177147*m) ↔ P (9541010 + 14348907*m) := lo12.symm.trans (q12.trans up12)
  have q13 : P (75300724 + 113246208*m) ↔ P (677706515 + 1019215872*m) := by
    rw [← nine 75300724 113246208 677706515 1019215872 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 75300724 113246208 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 75300724 113246208 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo13 : P (75300724 + 113246208*m) ↔ P (9541016 + 14348907*m) := form_run hp 75300724 22 12 9541016 3 113246208 14348907 m r101.1 r101.2 (by norm_num) (by norm_num)
  have up13 : P (677706515 + 1019215872*m) ↔ P (9541010 + 14348907*m) := form_run hp 677706515 22 10 9541010 5 1019215872 14348907 m r102.1 r102.2 (by norm_num) (by norm_num)
  have t13 : P (9541010 + 14348907*m) ↔ P (9541016 + 14348907*m) := up13.symm.trans (q13.symm.trans lo13)
  have q14 : P (150601492 + 226492416*m) ↔ P (1355413427 + 2038431744*m) := by
    rw [← nine 150601492 226492416 1355413427 2038431744 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 150601492 226492416 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 150601492 226492416 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo14 : P (150601492 + 226492416*m) ↔ P (3180343 + 4782969*m) := form_run hp 150601492 23 11 3180343 3 226492416 4782969 m r103.1 r103.2 (by norm_num) (by norm_num)
  have up14 : P (1355413427 + 2038431744*m) ↔ P (9541016 + 14348907*m) := form_run hp 1355413427 23 10 9541016 5 2038431744 14348907 m r104.1 r104.2 (by norm_num) (by norm_num)
  have t14 : P (9541016 + 14348907*m) ↔ P (3180343 + 4782969*m) := up14.symm.trans (q14.symm.trans lo14)
  have q15 : P (1606418443 + 2415919104*m) ↔ P (14457765986 + 21743271936*m) := by
    rw [← nine 1606418443 2415919104 14457765986 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1606418443 2415919104 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1606418443 2415919104 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo15 : P (1606418443 + 2415919104*m) ↔ P (3180343 + 4782969*m) := form_run hp 1606418443 28 12 3180343 2 2415919104 4782969 m r105.1 r105.2 (by norm_num) (by norm_num)
  have up15 : P (14457765986 + 21743271936*m) ↔ P (9541027 + 14348907*m) := form_run hp 14457765986 28 11 9541027 4 21743271936 14348907 m r106.1 r106.2 (by norm_num) (by norm_num)
  have t15 : P (3180343 + 4782969*m) ↔ P (9541027 + 14348907*m) := lo15.symm.trans (q15.trans up15)
  rw [nine 1606418452 2415919104 14457766067 21743271936 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (t7.trans (t8.trans (t9.trans (t10.trans (t11.trans (t12.trans (t13.trans (t14.trans (t15.trans (s9.symm))))))))))))))))
end c576_383

end CollatzConjecture.ThreeRow224Height20p1
