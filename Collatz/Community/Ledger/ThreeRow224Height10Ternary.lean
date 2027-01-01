import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 10: eleven pure ternary classes of the cofactor

For `B = 244 + 288k` with `56 + 72k = 2^10 n`, `n` odd, the height is walled for finite cofactor splits
(notes n-78b7cdda3d, n-66856aae2f). On eleven classes of `n` modulo a power of 3 one bottom parent
`b = (c + 2^mu n)/3^k < B` joins both arms of `B` by affine shortcut runs, for every odd `n` of the class:
`T^13 B = T^a b` and `T^13 (9B-1) = T^a (9b-1)`. Each `q224_height10_rN` is the row-224 callback from
`TriplingAgreementBelowWith rank P B` on that class; together they cover 155/2187 of the height. The height
is NOT closed by this file. Certificates: worker wj10, note n-00f7859e9a (exact engine, independent replay).
Format of `ThreeRow224Height24` (worker wlow). No Low0, no rank change. -/

namespace CollatzConjecture.ThreeRow224Height10Ternary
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

/-! ### Class n = 17 mod 3^5, n odd  (n = 17 + 486 m, B = 69652 + 1990656 m, helper (313 + 2^16 n)/3^3 = 41275 + 1179648 m) -/
namespace r17
theorem r1 : shortcutStep^[13] 69652 = 689 ∧ oddc 13 69652 = 4 := by decide
theorem r2 : shortcutStep^[13] 626867 = 18595 ∧ oddc 13 626867 = 5 := by decide
theorem r3 : shortcutStep^[17] 41275 = 689 ∧ oddc 17 41275 = 7 := by decide
theorem r4 : shortcutStep^[17] 371474 = 18595 ∧ oddc 17 371474 = 8 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (69652 + 1990656*m)) :
    P (69652 + 1990656*m) ↔ P (9*(69652 + 1990656*m) - 1) := by
  have hB : Bottom (69652 + 1990656*m) := Or.inl ((mod_fact 69652 1990656 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (69652 + 1990656*m) ↔ P (689 + 19683*m) := form_run hp 69652 13 4 689 5 1990656 19683 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (626867 + 17915904*m) ↔ P (18595 + 531441*m) := form_run hp 626867 13 5 18595 7 17915904 531441 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (41275 + 1179648*m) ↔ P (371474 + 10616832*m) := by
    rw [← nine 41275 1179648 371474 10616832 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 41275 1179648 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 41275 1179648 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (41275 + 1179648*m) ↔ P (689 + 19683*m) := form_run hp 41275 17 7 689 2 1179648 19683 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (371474 + 10616832*m) ↔ P (18595 + 531441*m) := form_run hp 371474 17 8 18595 4 10616832 531441 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 69652 1990656 626867 17915904 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r17

/-- Row 224, exact height 10, cofactor `n` odd with `n % 243 = 17`: the callback at the original wallet. -/
theorem q224_height10_r17 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 243 = 17) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 17 + 486*m := ⟨(n - 17)/486, by clear h below e; omega⟩
  have hB : 244 + 288*k = 69652 + 1990656*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r17.close hp m below

/-! ### Class n = 314 mod 3^6, n odd  (n = 1043 + 1458 m, B = 4272148 + 5971968 m, helper (626 + 2^17 n)/3^4 = 1687762 + 2359296 m) -/
namespace r314
theorem r1 : shortcutStep^[13] 4272148 = 42242 ∧ oddc 13 4272148 = 4 := by decide
theorem r2 : shortcutStep^[13] 38449331 = 1140526 ∧ oddc 13 38449331 = 5 := by decide
theorem r3 : shortcutStep^[18] 1687762 = 42242 ∧ oddc 18 1687762 = 8 := by decide
theorem r4 : shortcutStep^[18] 15189857 = 1140526 ∧ oddc 18 15189857 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (4272148 + 5971968*m)) :
    P (4272148 + 5971968*m) ↔ P (9*(4272148 + 5971968*m) - 1) := by
  have hB : Bottom (4272148 + 5971968*m) := Or.inl ((mod_fact 4272148 5971968 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (4272148 + 5971968*m) ↔ P (42242 + 59049*m) := form_run hp 4272148 13 4 42242 6 5971968 59049 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (38449331 + 53747712*m) ↔ P (1140526 + 1594323*m) := form_run hp 38449331 13 5 1140526 8 53747712 1594323 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (1687762 + 2359296*m) ↔ P (15189857 + 21233664*m) := by
    rw [← nine 1687762 2359296 15189857 21233664 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 1687762 2359296 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1687762 2359296 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1687762 + 2359296*m) ↔ P (42242 + 59049*m) := form_run hp 1687762 18 8 42242 2 2359296 59049 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (15189857 + 21233664*m) ↔ P (1140526 + 1594323*m) := form_run hp 15189857 18 9 1140526 4 21233664 1594323 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 4272148 5971968 38449331 53747712 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r314

/-- Row 224, exact height 10, cofactor `n` odd with `n % 729 = 314`: the callback at the original wallet. -/
theorem q224_height10_r314 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 729 = 314) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 1043 + 1458*m := ⟨(n - 1043)/1458, by clear h below e; omega⟩
  have hB : 244 + 288*k = 4272148 + 5971968*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r314.close hp m below

/-! ### Class n = 728 mod 3^6, n odd  (n = 1457 + 1458 m, B = 5967892 + 5971968 m, helper (1243 + 2^18 n)/3^4 = 4715371 + 4718592 m) -/
namespace r728
theorem r1 : shortcutStep^[13] 5967892 = 59009 ∧ oddc 13 5967892 = 4 := by decide
theorem r2 : shortcutStep^[13] 53711027 = 1593235 ∧ oddc 13 53711027 = 5 := by decide
theorem r3 : shortcutStep^[19] 4715371 = 59009 ∧ oddc 19 4715371 = 8 := by decide
theorem r4 : shortcutStep^[19] 42438338 = 1593235 ∧ oddc 19 42438338 = 9 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (5967892 + 5971968*m)) :
    P (5967892 + 5971968*m) ↔ P (9*(5967892 + 5971968*m) - 1) := by
  have hB : Bottom (5967892 + 5971968*m) := Or.inl ((mod_fact 5967892 5971968 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (5967892 + 5971968*m) ↔ P (59009 + 59049*m) := form_run hp 5967892 13 4 59009 6 5971968 59049 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (53711027 + 53747712*m) ↔ P (1593235 + 1594323*m) := form_run hp 53711027 13 5 1593235 8 53747712 1594323 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (4715371 + 4718592*m) ↔ P (42438338 + 42467328*m) := by
    rw [← nine 4715371 4718592 42438338 42467328 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 4715371 4718592 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4715371 4718592 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (4715371 + 4718592*m) ↔ P (59009 + 59049*m) := form_run hp 4715371 19 8 59009 2 4718592 59049 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (42438338 + 42467328*m) ↔ P (1593235 + 1594323*m) := form_run hp 42438338 19 9 1593235 4 42467328 1594323 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 5967892 5971968 53711027 53747712 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r728

/-- Row 224, exact height 10, cofactor `n` odd with `n % 729 = 728`: the callback at the original wallet. -/
theorem q224_height10_r728 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 729 = 728) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 1457 + 1458*m := ⟨(n - 1457)/1458, by clear h below e; omega⟩
  have hB : 244 + 288*k = 5967892 + 5971968*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r728.close hp m below

/-! ### Class n = 1862 mod 3^7, n odd  (n = 4049 + 4374 m, B = 16584724 + 17915904 m, helper (2486 + 2^19 n)/3^5 = 8735986 + 9437184 m) -/
namespace r1862
theorem r1 : shortcutStep^[13] 16584724 = 163985 ∧ oddc 13 16584724 = 4 := by decide
theorem r2 : shortcutStep^[13] 149262515 = 4427587 ∧ oddc 13 149262515 = 5 := by decide
theorem r3 : shortcutStep^[20] 8735986 = 163985 ∧ oddc 20 8735986 = 9 := by decide
theorem r4 : shortcutStep^[20] 78623873 = 4427587 ∧ oddc 20 78623873 = 10 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (16584724 + 17915904*m)) :
    P (16584724 + 17915904*m) ↔ P (9*(16584724 + 17915904*m) - 1) := by
  have hB : Bottom (16584724 + 17915904*m) := Or.inl ((mod_fact 16584724 17915904 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (16584724 + 17915904*m) ↔ P (163985 + 177147*m) := form_run hp 16584724 13 4 163985 7 17915904 177147 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (149262515 + 161243136*m) ↔ P (4427587 + 4782969*m) := form_run hp 149262515 13 5 4427587 9 161243136 4782969 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (8735986 + 9437184*m) ↔ P (78623873 + 84934656*m) := by
    rw [← nine 8735986 9437184 78623873 84934656 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 8735986 9437184 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 8735986 9437184 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (8735986 + 9437184*m) ↔ P (163985 + 177147*m) := form_run hp 8735986 20 9 163985 2 9437184 177147 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (78623873 + 84934656*m) ↔ P (4427587 + 4782969*m) := form_run hp 78623873 20 10 4427587 4 84934656 4782969 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 16584724 17915904 149262515 161243136 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r1862

/-- Row 224, exact height 10, cofactor `n` odd with `n % 2187 = 1862`: the callback at the original wallet. -/
theorem q224_height10_r1862 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 2187 = 1862) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 4049 + 4374*m := ⟨(n - 4049)/4374, by clear h below e; omega⟩
  have hB : 244 + 288*k = 16584724 + 17915904*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r1862.close hp m below

/-! ### Class n = 2636 mod 3^8, n odd  (n = 9197 + 13122 m, B = 37670932 + 53747712 m, helper (9827 + 2^21 n)/3^6 = 26457499 + 37748736 m) -/
namespace r2636
theorem r1 : shortcutStep^[13] 37670932 = 372479 ∧ oddc 13 37670932 = 4 := by decide
theorem r2 : shortcutStep^[13] 339038387 = 10056925 ∧ oddc 13 339038387 = 5 := by decide
theorem r3 : shortcutStep^[22] 26457499 = 372479 ∧ oddc 22 26457499 = 10 := by decide
theorem r4 : shortcutStep^[22] 238117490 = 10056925 ∧ oddc 22 238117490 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (37670932 + 53747712*m)) :
    P (37670932 + 53747712*m) ↔ P (9*(37670932 + 53747712*m) - 1) := by
  have hB : Bottom (37670932 + 53747712*m) := Or.inl ((mod_fact 37670932 53747712 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (37670932 + 53747712*m) ↔ P (372479 + 531441*m) := form_run hp 37670932 13 4 372479 8 53747712 531441 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (339038387 + 483729408*m) ↔ P (10056925 + 14348907*m) := form_run hp 339038387 13 5 10056925 10 483729408 14348907 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (26457499 + 37748736*m) ↔ P (238117490 + 339738624*m) := by
    rw [← nine 26457499 37748736 238117490 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 26457499 37748736 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 26457499 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (26457499 + 37748736*m) ↔ P (372479 + 531441*m) := form_run hp 26457499 22 10 372479 2 37748736 531441 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (238117490 + 339738624*m) ↔ P (10056925 + 14348907*m) := form_run hp 238117490 22 11 10056925 4 339738624 14348907 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 37670932 53747712 339038387 483729408 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r2636

/-- Row 224, exact height 10, cofactor `n` odd with `n % 6561 = 2636`: the callback at the original wallet. -/
theorem q224_height10_r2636 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 6561 = 2636) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 9197 + 13122*m := ⟨(n - 9197)/13122, by clear h below e; omega⟩
  have hB : 244 + 288*k = 37670932 + 53747712*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r2636.close hp m below

/-! ### Class n = 5210 mod 3^8, n odd  (n = 11771 + 13122 m, B = 48214036 + 53747712 m, helper (9890 + 2^21 n)/3^6 = 33862258 + 37748736 m) -/
namespace r5210
theorem r1 : shortcutStep^[13] 48214036 = 476726 ∧ oddc 13 48214036 = 4 := by decide
theorem r2 : shortcutStep^[13] 433926323 = 12871594 ∧ oddc 13 433926323 = 5 := by decide
theorem r3 : shortcutStep^[22] 33862258 = 476726 ∧ oddc 22 33862258 = 10 := by decide
theorem r4 : shortcutStep^[22] 304760321 = 12871594 ∧ oddc 22 304760321 = 11 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (48214036 + 53747712*m)) :
    P (48214036 + 53747712*m) ↔ P (9*(48214036 + 53747712*m) - 1) := by
  have hB : Bottom (48214036 + 53747712*m) := Or.inl ((mod_fact 48214036 53747712 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (48214036 + 53747712*m) ↔ P (476726 + 531441*m) := form_run hp 48214036 13 4 476726 8 53747712 531441 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (433926323 + 483729408*m) ↔ P (12871594 + 14348907*m) := form_run hp 433926323 13 5 12871594 10 483729408 14348907 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (33862258 + 37748736*m) ↔ P (304760321 + 339738624*m) := by
    rw [← nine 33862258 37748736 304760321 339738624 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 33862258 37748736 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 33862258 37748736 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (33862258 + 37748736*m) ↔ P (476726 + 531441*m) := form_run hp 33862258 22 10 476726 2 37748736 531441 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (304760321 + 339738624*m) ↔ P (12871594 + 14348907*m) := form_run hp 304760321 22 11 12871594 4 339738624 14348907 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 48214036 53747712 433926323 483729408 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r5210

/-- Row 224, exact height 10, cofactor `n` odd with `n % 6561 = 5210`: the callback at the original wallet. -/
theorem q224_height10_r5210 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 6561 = 5210) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 11771 + 13122*m := ⟨(n - 11771)/13122, by clear h below e; omega⟩
  have hB : 244 + 288*k = 48214036 + 53747712*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r5210.close hp m below

/-! ### Class n = 1160 mod 3^9, n odd  (n = 20843 + 39366 m, B = 85372948 + 161243136 m, helper (39398 + 2^23 n)/3^7 = 79946866 + 150994944 m) -/
namespace r1160
theorem r1 : shortcutStep^[13] 85372948 = 844142 ∧ oddc 13 85372948 = 4 := by decide
theorem r2 : shortcutStep^[13] 768356531 = 22791826 ∧ oddc 13 768356531 = 5 := by decide
theorem r3 : shortcutStep^[24] 79946866 = 844142 ∧ oddc 24 79946866 = 11 := by decide
theorem r4 : shortcutStep^[24] 719521793 = 22791826 ∧ oddc 24 719521793 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (85372948 + 161243136*m)) :
    P (85372948 + 161243136*m) ↔ P (9*(85372948 + 161243136*m) - 1) := by
  have hB : Bottom (85372948 + 161243136*m) := Or.inl ((mod_fact 85372948 161243136 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (85372948 + 161243136*m) ↔ P (844142 + 1594323*m) := form_run hp 85372948 13 4 844142 9 161243136 1594323 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (768356531 + 1451188224*m) ↔ P (22791826 + 43046721*m) := form_run hp 768356531 13 5 22791826 11 1451188224 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (79946866 + 150994944*m) ↔ P (719521793 + 1358954496*m) := by
    rw [← nine 79946866 150994944 719521793 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 79946866 150994944 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 79946866 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (79946866 + 150994944*m) ↔ P (844142 + 1594323*m) := form_run hp 79946866 24 11 844142 2 150994944 1594323 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (719521793 + 1358954496*m) ↔ P (22791826 + 43046721*m) := form_run hp 719521793 24 12 22791826 4 1358954496 43046721 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 85372948 161243136 768356531 1451188224 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r1160

/-- Row 224, exact height 10, cofactor `n` odd with `n % 19683 = 1160`: the callback at the original wallet. -/
theorem q224_height10_r1160 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 19683 = 1160) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 20843 + 39366*m := ⟨(n - 20843)/39366, by clear h below e; omega⟩
  have hB : 244 + 288*k = 85372948 + 161243136*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r1160.close hp m below

/-! ### Class n = 3851 mod 3^9, n odd  (n = 3851 + 39366 m, B = 15773716 + 161243136 m, helper (39065 + 2^23 n)/3^7 = 14771179 + 150994944 m) -/
namespace r3851
theorem r1 : shortcutStep^[13] 15773716 = 155966 ∧ oddc 13 15773716 = 4 := by decide
theorem r2 : shortcutStep^[13] 141963443 = 4211074 ∧ oddc 13 141963443 = 5 := by decide
theorem r3 : shortcutStep^[24] 14771179 = 155966 ∧ oddc 24 14771179 = 11 := by decide
theorem r4 : shortcutStep^[24] 132940610 = 4211074 ∧ oddc 24 132940610 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (15773716 + 161243136*m)) :
    P (15773716 + 161243136*m) ↔ P (9*(15773716 + 161243136*m) - 1) := by
  have hB : Bottom (15773716 + 161243136*m) := Or.inl ((mod_fact 15773716 161243136 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (15773716 + 161243136*m) ↔ P (155966 + 1594323*m) := form_run hp 15773716 13 4 155966 9 161243136 1594323 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (141963443 + 1451188224*m) ↔ P (4211074 + 43046721*m) := form_run hp 141963443 13 5 4211074 11 1451188224 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (14771179 + 150994944*m) ↔ P (132940610 + 1358954496*m) := by
    rw [← nine 14771179 150994944 132940610 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 14771179 150994944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 14771179 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (14771179 + 150994944*m) ↔ P (155966 + 1594323*m) := form_run hp 14771179 24 11 155966 2 150994944 1594323 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (132940610 + 1358954496*m) ↔ P (4211074 + 43046721*m) := form_run hp 132940610 24 12 4211074 4 1358954496 43046721 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 15773716 161243136 141963443 1451188224 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r3851

/-- Row 224, exact height 10, cofactor `n` odd with `n % 19683 = 3851`: the callback at the original wallet. -/
theorem q224_height10_r3851 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 19683 = 3851) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 3851 + 39366*m := ⟨(n - 3851)/39366, by clear h below e; omega⟩
  have hB : 244 + 288*k = 15773716 + 161243136*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r3851.close hp m below

/-! ### Class n = 8252 mod 3^9, n odd  (n = 27935 + 39366 m, B = 114421780 + 161243136 m, helper (19465 + 2^22 n)/3^7 = 53574715 + 75497472 m) -/
namespace r8252
theorem r1 : shortcutStep^[13] 114421780 = 1131368 ∧ oddc 13 114421780 = 4 := by decide
theorem r2 : shortcutStep^[13] 1029796019 = 30546928 ∧ oddc 13 1029796019 = 5 := by decide
theorem r3 : shortcutStep^[23] 53574715 = 1131368 ∧ oddc 23 53574715 = 11 := by decide
theorem r4 : shortcutStep^[23] 482172434 = 30546928 ∧ oddc 23 482172434 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (114421780 + 161243136*m)) :
    P (114421780 + 161243136*m) ↔ P (9*(114421780 + 161243136*m) - 1) := by
  have hB : Bottom (114421780 + 161243136*m) := Or.inl ((mod_fact 114421780 161243136 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (114421780 + 161243136*m) ↔ P (1131368 + 1594323*m) := form_run hp 114421780 13 4 1131368 9 161243136 1594323 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (1029796019 + 1451188224*m) ↔ P (30546928 + 43046721*m) := form_run hp 1029796019 13 5 30546928 11 1451188224 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (53574715 + 75497472*m) ↔ P (482172434 + 679477248*m) := by
    rw [← nine 53574715 75497472 482172434 679477248 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 53574715 75497472 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 53574715 75497472 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (53574715 + 75497472*m) ↔ P (1131368 + 1594323*m) := form_run hp 53574715 23 11 1131368 2 75497472 1594323 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (482172434 + 679477248*m) ↔ P (30546928 + 43046721*m) := form_run hp 482172434 23 12 30546928 4 679477248 43046721 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 114421780 161243136 1029796019 1451188224 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r8252

/-- Row 224, exact height 10, cofactor `n` odd with `n % 19683 = 8252`: the callback at the original wallet. -/
theorem q224_height10_r8252 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 19683 = 8252) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 27935 + 39366*m := ⟨(n - 27935)/39366, by clear h below e; omega⟩
  have hB : 244 + 288*k = 114421780 + 161243136*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r8252.close hp m below

/-! ### Class n = 9071 mod 3^9, n odd  (n = 9071 + 39366 m, B = 37154836 + 161243136 m, helper (39209 + 2^23 n)/3^7 = 34793371 + 150994944 m) -/
namespace r9071
theorem r1 : shortcutStep^[13] 37154836 = 367376 ∧ oddc 13 37154836 = 4 := by decide
theorem r2 : shortcutStep^[13] 334393523 = 9919144 ∧ oddc 13 334393523 = 5 := by decide
theorem r3 : shortcutStep^[24] 34793371 = 367376 ∧ oddc 24 34793371 = 11 := by decide
theorem r4 : shortcutStep^[24] 313140338 = 9919144 ∧ oddc 24 313140338 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (37154836 + 161243136*m)) :
    P (37154836 + 161243136*m) ↔ P (9*(37154836 + 161243136*m) - 1) := by
  have hB : Bottom (37154836 + 161243136*m) := Or.inl ((mod_fact 37154836 161243136 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (37154836 + 161243136*m) ↔ P (367376 + 1594323*m) := form_run hp 37154836 13 4 367376 9 161243136 1594323 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (334393523 + 1451188224*m) ↔ P (9919144 + 43046721*m) := form_run hp 334393523 13 5 9919144 11 1451188224 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (34793371 + 150994944*m) ↔ P (313140338 + 1358954496*m) := by
    rw [← nine 34793371 150994944 313140338 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 34793371 150994944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 34793371 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (34793371 + 150994944*m) ↔ P (367376 + 1594323*m) := form_run hp 34793371 24 11 367376 2 150994944 1594323 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (313140338 + 1358954496*m) ↔ P (9919144 + 43046721*m) := form_run hp 313140338 24 12 9919144 4 1358954496 43046721 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 37154836 161243136 334393523 1451188224 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r9071

/-- Row 224, exact height 10, cofactor `n` odd with `n % 19683 = 9071`: the callback at the original wallet. -/
theorem q224_height10_r9071 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 19683 = 9071) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 9071 + 39366*m := ⟨(n - 9071)/39366, by clear h below e; omega⟩
  have hB : 244 + 288*k = 37154836 + 161243136*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r9071.close hp m below

/-! ### Class n = 19511 mod 3^9, n odd  (n = 19511 + 39366 m, B = 79917076 + 161243136 m, helper (39497 + 2^23 n)/3^7 = 74837755 + 150994944 m) -/
namespace r19511
theorem r1 : shortcutStep^[13] 79917076 = 790196 ∧ oddc 13 79917076 = 4 := by decide
theorem r2 : shortcutStep^[13] 719253683 = 21335284 ∧ oddc 13 719253683 = 5 := by decide
theorem r3 : shortcutStep^[24] 74837755 = 790196 ∧ oddc 24 74837755 = 11 := by decide
theorem r4 : shortcutStep^[24] 673539794 = 21335284 ∧ oddc 24 673539794 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (79917076 + 161243136*m)) :
    P (79917076 + 161243136*m) ↔ P (9*(79917076 + 161243136*m) - 1) := by
  have hB : Bottom (79917076 + 161243136*m) := Or.inl ((mod_fact 79917076 161243136 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (79917076 + 161243136*m) ↔ P (790196 + 1594323*m) := form_run hp 79917076 13 4 790196 9 161243136 1594323 m r1.1 r1.2 (by norm_num) (by norm_num)
  have s9 : P (719253683 + 1451188224*m) ↔ P (21335284 + 43046721*m) := form_run hp 719253683 13 5 21335284 11 1451188224 43046721 m r2.1 r2.2 (by norm_num) (by norm_num)
  have q1 : P (74837755 + 150994944*m) ↔ P (673539794 + 1358954496*m) := by
    rw [← nine 74837755 150994944 673539794 1358954496 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 74837755 150994944 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 74837755 150994944 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (74837755 + 150994944*m) ↔ P (790196 + 1594323*m) := form_run hp 74837755 24 11 790196 2 150994944 1594323 m r3.1 r3.2 (by norm_num) (by norm_num)
  have up1 : P (673539794 + 1358954496*m) ↔ P (21335284 + 43046721*m) := form_run hp 673539794 24 12 21335284 4 1358954496 43046721 m r4.1 r4.2 (by norm_num) (by norm_num)
  rw [nine 79917076 161243136 719253683 1451188224 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (lo1.symm.trans (q1.trans (up1.trans s9.symm)))
end r19511

/-- Row 224, exact height 10, cofactor `n` odd with `n % 19683 = 19511`: the callback at the original wallet. -/
theorem q224_height10_r19511 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) (hn : n % 2 = 1)
    (h3 : n % 19683 = 19511) (h : 56 + 72*k = 2^10*n) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have e : 244 + 288*k = 20 + 4*(56 + 72*k) := by ring
  obtain ⟨m, hm⟩ : ∃ m, n = 19511 + 39366*m := ⟨(n - 19511)/39366, by clear h below e; omega⟩
  have hB : 244 + 288*k = 79917076 + 161243136*m := by rw [e, h, hm]; ring
  rw [hB] at below ⊢
  exact r19511.close hp m below

end CollatzConjecture.ThreeRow224Height10Ternary
