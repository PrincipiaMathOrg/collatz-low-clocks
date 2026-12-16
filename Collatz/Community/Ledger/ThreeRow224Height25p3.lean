import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet, exact height 25: class theorems, part 3 of 6

Generated chain certificates consumed by `ThreeRow224Height25.q224_height25`; see that file. -/

namespace CollatzConjecture.ThreeRow224Height25p3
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

/-! ### Class n = 1387 mod 2304  (B = 186159988756 + 309237645312 m), 6 helpers -/
namespace c2304_1387
theorem r227 : shortcutStep^[35] 186159988756 = 699677372 ∧ oddc 35 186159988756 = 17 := by decide
theorem r228 : shortcutStep^[35] 1675439898803 = 699677369 ∧ oddc 35 1675439898803 = 15 := by decide
theorem r229 : shortcutStep^[28] 39268122868 = 77741936 ∧ oddc 28 39268122868 = 12 := by decide
theorem r230 : shortcutStep^[28] 353413105811 = 699677372 ∧ oddc 28 353413105811 = 12 := by decide
theorem r231 : shortcutStep^[34] 93079994635 = 77741936 ∧ oddc 34 93079994635 = 15 := by decide
theorem r232 : shortcutStep^[34] 837719951714 = 18891288980 ∧ oddc 34 837719951714 = 18 := by decide
theorem r233 : shortcutStep^[17] 125799879538 = 6297096329 ∧ oddc 17 125799879538 = 8 := by decide
theorem r234 : shortcutStep^[17] 1132198915841 = 18891288980 ∧ oddc 17 1132198915841 = 7 := by decide
theorem r235 : shortcutStep^[28] 39268122715 = 6297096323 ∧ oddc 28 39268122715 = 16 := by decide
theorem r236 : shortcutStep^[28] 353413104434 = 6297096329 ∧ oddc 28 353413104434 = 14 := by decide
theorem r237 : shortcutStep^[4] 3731612635 = 6297096323 ∧ oddc 4 3731612635 = 3 := by decide
theorem r238 : shortcutStep^[4] 33584513714 = 18891288965 ∧ oddc 4 33584513714 = 2 := by decide
theorem r239 : shortcutStep^[28] 39268122706 = 18891288965 ∧ oddc 28 39268122706 = 17 := by decide
theorem r240 : shortcutStep^[28] 353413104353 = 699677369 ∧ oddc 28 353413104353 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (186159988756 + 309237645312*m)) :
    P (186159988756 + 309237645312*m) ↔ P (9*(186159988756 + 309237645312*m) - 1) := by
  have hB : Bottom (186159988756 + 309237645312*m) := Or.inl ((mod_fact 186159988756 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (186159988756 + 309237645312*m) ↔ P (699677372 + 1162261467*m) := form_run hp 186159988756 35 17 699677372 2 309237645312 1162261467 m r227.1 r227.2 (by norm_num) (by norm_num)
  have s9 : P (1675439898803 + 2783138807808*m) ↔ P (699677369 + 1162261467*m) := form_run hp 1675439898803 35 15 699677369 4 2783138807808 1162261467 m r228.1 r228.2 (by norm_num) (by norm_num)
  have q1 : P (39268122868 + 65229815808*m) ↔ P (353413105811 + 587068342272*m) := by
    rw [← nine 39268122868 65229815808 353413105811 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 39268122868 65229815808 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 39268122868 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (39268122868 + 65229815808*m) ↔ P (77741936 + 129140163*m) := form_run hp 39268122868 28 12 77741936 5 65229815808 129140163 m r229.1 r229.2 (by norm_num) (by norm_num)
  have up1 : P (353413105811 + 587068342272*m) ↔ P (699677372 + 1162261467*m) := form_run hp 353413105811 28 12 699677372 7 587068342272 1162261467 m r230.1 r230.2 (by norm_num) (by norm_num)
  have t1 : P (699677372 + 1162261467*m) ↔ P (77741936 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (93079994635 + 154618822656*m) ↔ P (837719951714 + 1391569403904*m) := by
    rw [← nine 93079994635 154618822656 837719951714 1391569403904 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 93079994635 154618822656 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 93079994635 154618822656 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (93079994635 + 154618822656*m) ↔ P (77741936 + 129140163*m) := form_run hp 93079994635 34 15 77741936 2 154618822656 129140163 m r231.1 r231.2 (by norm_num) (by norm_num)
  have up2 : P (837719951714 + 1391569403904*m) ↔ P (18891288980 + 31381059609*m) := form_run hp 837719951714 34 18 18891288980 4 1391569403904 31381059609 m r232.1 r232.2 (by norm_num) (by norm_num)
  have t2 : P (77741936 + 129140163*m) ↔ P (18891288980 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (125799879538 + 208971104256*m) ↔ P (1132198915841 + 1880739938304*m) := by
    rw [← nine 125799879538 208971104256 1132198915841 1880739938304 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 125799879538 208971104256 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 125799879538 208971104256 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (125799879538 + 208971104256*m) ↔ P (6297096329 + 10460353203*m) := form_run hp 125799879538 17 8 6297096329 13 208971104256 10460353203 m r233.1 r233.2 (by norm_num) (by norm_num)
  have up3 : P (1132198915841 + 1880739938304*m) ↔ P (18891288980 + 31381059609*m) := form_run hp 1132198915841 17 7 18891288980 15 1880739938304 31381059609 m r234.1 r234.2 (by norm_num) (by norm_num)
  have t3 : P (18891288980 + 31381059609*m) ↔ P (6297096329 + 10460353203*m) := up3.symm.trans (q3.symm.trans lo3)
  have q4 : P (39268122715 + 65229815808*m) ↔ P (353413104434 + 587068342272*m) := by
    rw [← nine 39268122715 65229815808 353413104434 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 39268122715 65229815808 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 39268122715 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (39268122715 + 65229815808*m) ↔ P (6297096323 + 10460353203*m) := form_run hp 39268122715 28 16 6297096323 5 65229815808 10460353203 m r235.1 r235.2 (by norm_num) (by norm_num)
  have up4 : P (353413104434 + 587068342272*m) ↔ P (6297096329 + 10460353203*m) := form_run hp 353413104434 28 14 6297096329 7 587068342272 10460353203 m r236.1 r236.2 (by norm_num) (by norm_num)
  have t4 : P (6297096329 + 10460353203*m) ↔ P (6297096323 + 10460353203*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (3731612635 + 6198727824*m) ↔ P (33584513714 + 55788550416*m) := by
    rw [← nine 3731612635 6198727824 33584513714 55788550416 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 3731612635 6198727824 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 3731612635 6198727824 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (3731612635 + 6198727824*m) ↔ P (6297096323 + 10460353203*m) := form_run hp 3731612635 4 3 6297096323 18 6198727824 10460353203 m r237.1 r237.2 (by norm_num) (by norm_num)
  have up5 : P (33584513714 + 55788550416*m) ↔ P (18891288965 + 31381059609*m) := form_run hp 33584513714 4 2 18891288965 20 55788550416 31381059609 m r238.1 r238.2 (by norm_num) (by norm_num)
  have t5 : P (6297096323 + 10460353203*m) ↔ P (18891288965 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (39268122706 + 65229815808*m) ↔ P (353413104353 + 587068342272*m) := by
    rw [← nine 39268122706 65229815808 353413104353 587068342272 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 39268122706 65229815808 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 39268122706 65229815808 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (39268122706 + 65229815808*m) ↔ P (18891288965 + 31381059609*m) := form_run hp 39268122706 28 17 18891288965 5 65229815808 31381059609 m r239.1 r239.2 (by norm_num) (by norm_num)
  have up6 : P (353413104353 + 587068342272*m) ↔ P (699677369 + 1162261467*m) := form_run hp 353413104353 28 12 699677369 7 587068342272 1162261467 m r240.1 r240.2 (by norm_num) (by norm_num)
  have t6 : P (18891288965 + 31381059609*m) ↔ P (699677369 + 1162261467*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 186159988756 309237645312 1675439898803 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c2304_1387

/-! ### Class n = 1531 mod 2304  (B = 205487341588 + 309237645312 m), 2 helpers -/
namespace c2304_1531
theorem r241 : shortcutStep^[35] 205487341588 = 257439572 ∧ oddc 35 205487341588 = 16 := by decide
theorem r242 : shortcutStep^[35] 1849386074291 = 6950868389 ∧ oddc 35 1849386074291 = 17 := by decide
theorem r243 : shortcutStep^[21] 9143082964 = 257439572 ∧ oddc 21 9143082964 = 10 := by decide
theorem r244 : shortcutStep^[21] 82287746675 = 85813190 ∧ oddc 21 82287746675 = 7 := by decide
theorem r245 : shortcutStep^[35] 205487341579 = 85813190 ∧ oddc 35 205487341579 = 15 := by decide
theorem r246 : shortcutStep^[35] 1849386074210 = 6950868389 ∧ oddc 35 1849386074210 = 17 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (205487341588 + 309237645312*m)) :
    P (205487341588 + 309237645312*m) ↔ P (9*(205487341588 + 309237645312*m) - 1) := by
  have hB : Bottom (205487341588 + 309237645312*m) := Or.inl ((mod_fact 205487341588 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (205487341588 + 309237645312*m) ↔ P (257439572 + 387420489*m) := form_run hp 205487341588 35 16 257439572 2 309237645312 387420489 m r241.1 r241.2 (by norm_num) (by norm_num)
  have s9 : P (1849386074291 + 2783138807808*m) ↔ P (6950868389 + 10460353203*m) := form_run hp 1849386074291 35 17 6950868389 4 2783138807808 10460353203 m r242.1 r242.2 (by norm_num) (by norm_num)
  have q1 : P (9143082964 + 13759414272*m) ↔ P (82287746675 + 123834728448*m) := by
    rw [← nine 9143082964 13759414272 82287746675 123834728448 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 9143082964 13759414272 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 9143082964 13759414272 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (9143082964 + 13759414272*m) ↔ P (257439572 + 387420489*m) := form_run hp 9143082964 21 10 257439572 8 13759414272 387420489 m r243.1 r243.2 (by norm_num) (by norm_num)
  have up1 : P (82287746675 + 123834728448*m) ↔ P (85813190 + 129140163*m) := form_run hp 82287746675 21 7 85813190 10 123834728448 129140163 m r244.1 r244.2 (by norm_num) (by norm_num)
  have t1 : P (257439572 + 387420489*m) ↔ P (85813190 + 129140163*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (205487341579 + 309237645312*m) ↔ P (1849386074210 + 2783138807808*m) := by
    rw [← nine 205487341579 309237645312 1849386074210 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 205487341579 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 205487341579 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (205487341579 + 309237645312*m) ↔ P (85813190 + 129140163*m) := form_run hp 205487341579 35 15 85813190 2 309237645312 129140163 m r245.1 r245.2 (by norm_num) (by norm_num)
  have up2 : P (1849386074210 + 2783138807808*m) ↔ P (6950868389 + 10460353203*m) := form_run hp 1849386074210 35 17 6950868389 4 2783138807808 10460353203 m r246.1 r246.2 (by norm_num) (by norm_num)
  have t2 : P (85813190 + 129140163*m) ↔ P (6950868389 + 10460353203*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 205487341588 309237645312 1849386074291 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c2304_1531

/-! ### Class n = 1567 mod 2304  (B = 210319179796 + 309237645312 m), 3 helpers -/
namespace c2304_1567
theorem r247 : shortcutStep^[35] 210319179796 = 263493017 ∧ oddc 35 210319179796 = 16 := by decide
theorem r248 : shortcutStep^[35] 1892872618163 = 64028802644 ∧ oddc 35 1892872618163 = 19 := by decide
theorem r249 : shortcutStep^[27] 199638909172 = 263493017 ∧ oddc 27 199638909172 = 11 := by decide
theorem r250 : shortcutStep^[27] 1796750182547 = 21342934232 ∧ oddc 27 1796750182547 = 13 := by decide
theorem r251 : shortcutStep^[24] 74864590939 = 21342934232 ∧ oddc 24 74864590939 = 14 := by decide
theorem r252 : shortcutStep^[24] 673781318450 = 2371437137 ∧ oddc 24 673781318450 = 10 := by decide
theorem r253 : shortcutStep^[35] 210319179787 = 2371437137 ∧ oddc 35 210319179787 = 18 := by decide
theorem r254 : shortcutStep^[35] 1892872618082 = 64028802644 ∧ oddc 35 1892872618082 = 19 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (210319179796 + 309237645312*m)) :
    P (210319179796 + 309237645312*m) ↔ P (9*(210319179796 + 309237645312*m) - 1) := by
  have hB : Bottom (210319179796 + 309237645312*m) := Or.inl ((mod_fact 210319179796 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (210319179796 + 309237645312*m) ↔ P (263493017 + 387420489*m) := form_run hp 210319179796 35 16 263493017 2 309237645312 387420489 m r247.1 r247.2 (by norm_num) (by norm_num)
  have s9 : P (1892872618163 + 2783138807808*m) ↔ P (64028802644 + 94143178827*m) := form_run hp 1892872618163 35 19 64028802644 4 2783138807808 94143178827 m r248.1 r248.2 (by norm_num) (by norm_num)
  have q1 : P (199638909172 + 293534171136*m) ↔ P (1796750182547 + 2641807540224*m) := by
    rw [← nine 199638909172 293534171136 1796750182547 2641807540224 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 199638909172 293534171136 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 199638909172 293534171136 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (199638909172 + 293534171136*m) ↔ P (263493017 + 387420489*m) := form_run hp 199638909172 27 11 263493017 7 293534171136 387420489 m r249.1 r249.2 (by norm_num) (by norm_num)
  have up1 : P (1796750182547 + 2641807540224*m) ↔ P (21342934232 + 31381059609*m) := form_run hp 1796750182547 27 13 21342934232 9 2641807540224 31381059609 m r250.1 r250.2 (by norm_num) (by norm_num)
  have t1 : P (263493017 + 387420489*m) ↔ P (21342934232 + 31381059609*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (74864590939 + 110075314176*m) ↔ P (673781318450 + 990677827584*m) := by
    rw [← nine 74864590939 110075314176 673781318450 990677827584 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 74864590939 110075314176 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 74864590939 110075314176 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (74864590939 + 110075314176*m) ↔ P (21342934232 + 31381059609*m) := form_run hp 74864590939 24 14 21342934232 8 110075314176 31381059609 m r251.1 r251.2 (by norm_num) (by norm_num)
  have up2 : P (673781318450 + 990677827584*m) ↔ P (2371437137 + 3486784401*m) := form_run hp 673781318450 24 10 2371437137 10 990677827584 3486784401 m r252.1 r252.2 (by norm_num) (by norm_num)
  have t2 : P (21342934232 + 31381059609*m) ↔ P (2371437137 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (210319179787 + 309237645312*m) ↔ P (1892872618082 + 2783138807808*m) := by
    rw [← nine 210319179787 309237645312 1892872618082 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 210319179787 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 210319179787 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (210319179787 + 309237645312*m) ↔ P (2371437137 + 3486784401*m) := form_run hp 210319179787 35 18 2371437137 2 309237645312 3486784401 m r253.1 r253.2 (by norm_num) (by norm_num)
  have up3 : P (1892872618082 + 2783138807808*m) ↔ P (64028802644 + 94143178827*m) := form_run hp 1892872618082 35 19 64028802644 4 2783138807808 94143178827 m r254.1 r254.2 (by norm_num) (by norm_num)
  have t3 : P (2371437137 + 3486784401*m) ↔ P (64028802644 + 94143178827*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 210319179796 309237645312 1892872618163 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_1567

/-! ### Class n = 1657 mod 2304  (B = 222398775316 + 309237645312 m), 3 helpers -/
namespace c2304_1657
theorem r255 : shortcutStep^[35] 222398775316 = 2507639660 ∧ oddc 35 222398775316 = 18 := by decide
theorem r256 : shortcutStep^[35] 2001588977843 = 2507639651 ∧ oddc 35 2001588977843 = 16 := by decide
theorem r257 : shortcutStep^[33] 166799082043 = 278626634 ∧ oddc 33 166799082043 = 15 := by decide
theorem r258 : shortcutStep^[33] 1501191738386 = 2507639660 ∧ oddc 33 1501191738386 = 15 := by decide
theorem r259 : shortcutStep^[28] 140736725236 = 278626634 ∧ oddc 28 140736725236 = 12 := by decide
theorem r260 : shortcutStep^[28] 1266630527123 = 2507639654 ∧ oddc 28 1266630527123 = 12 := by decide
theorem r261 : shortcutStep^[35] 222398775307 = 2507639654 ∧ oddc 35 222398775307 = 18 := by decide
theorem r262 : shortcutStep^[35] 2001588977762 = 2507639651 ∧ oddc 35 2001588977762 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (222398775316 + 309237645312*m)) :
    P (222398775316 + 309237645312*m) ↔ P (9*(222398775316 + 309237645312*m) - 1) := by
  have hB : Bottom (222398775316 + 309237645312*m) := Or.inl ((mod_fact 222398775316 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (222398775316 + 309237645312*m) ↔ P (2507639660 + 3486784401*m) := form_run hp 222398775316 35 18 2507639660 2 309237645312 3486784401 m r255.1 r255.2 (by norm_num) (by norm_num)
  have s9 : P (2001588977843 + 2783138807808*m) ↔ P (2507639651 + 3486784401*m) := form_run hp 2001588977843 35 16 2507639651 4 2783138807808 3486784401 m r256.1 r256.2 (by norm_num) (by norm_num)
  have q1 : P (166799082043 + 231928233984*m) ↔ P (1501191738386 + 2087354105856*m) := by
    rw [← nine 166799082043 231928233984 1501191738386 2087354105856 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 166799082043 231928233984 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 166799082043 231928233984 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (166799082043 + 231928233984*m) ↔ P (278626634 + 387420489*m) := form_run hp 166799082043 33 15 278626634 3 231928233984 387420489 m r257.1 r257.2 (by norm_num) (by norm_num)
  have up1 : P (1501191738386 + 2087354105856*m) ↔ P (2507639660 + 3486784401*m) := form_run hp 1501191738386 33 15 2507639660 5 2087354105856 3486784401 m r258.1 r258.2 (by norm_num) (by norm_num)
  have t1 : P (2507639660 + 3486784401*m) ↔ P (278626634 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (140736725236 + 195689447424*m) ↔ P (1266630527123 + 1761205026816*m) := by
    rw [← nine 140736725236 195689447424 1266630527123 1761205026816 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 140736725236 195689447424 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 140736725236 195689447424 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (140736725236 + 195689447424*m) ↔ P (278626634 + 387420489*m) := form_run hp 140736725236 28 12 278626634 6 195689447424 387420489 m r259.1 r259.2 (by norm_num) (by norm_num)
  have up2 : P (1266630527123 + 1761205026816*m) ↔ P (2507639654 + 3486784401*m) := form_run hp 1266630527123 28 12 2507639654 8 1761205026816 3486784401 m r260.1 r260.2 (by norm_num) (by norm_num)
  have t2 : P (278626634 + 387420489*m) ↔ P (2507639654 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (222398775307 + 309237645312*m) ↔ P (2001588977762 + 2783138807808*m) := by
    rw [← nine 222398775307 309237645312 2001588977762 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 222398775307 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 222398775307 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (222398775307 + 309237645312*m) ↔ P (2507639654 + 3486784401*m) := form_run hp 222398775307 35 18 2507639654 2 309237645312 3486784401 m r261.1 r261.2 (by norm_num) (by norm_num)
  have up3 : P (2001588977762 + 2783138807808*m) ↔ P (2507639651 + 3486784401*m) := form_run hp 2001588977762 35 16 2507639651 4 2783138807808 3486784401 m r262.1 r262.2 (by norm_num) (by norm_num)
  have t3 : P (2507639654 + 3486784401*m) ↔ P (2507639651 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 222398775316 309237645312 2001588977843 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_1657

/-! ### Class n = 1801 mod 2304  (B = 241726128148 + 309237645312 m), 3 helpers -/
namespace c2304_1801
theorem r263 : shortcutStep^[35] 241726128148 = 908521228 ∧ oddc 35 241726128148 = 17 := by decide
theorem r264 : shortcutStep^[35] 2175535153331 = 2725563676 ∧ oddc 35 2175535153331 = 16 := by decide
theorem r265 : shortcutStep^[8] 319041748 = 11216312 ∧ oddc 8 319041748 = 2 := by decide
theorem r266 : shortcutStep^[8] 2871375731 = 908521228 ∧ oddc 8 2871375731 = 4 := by decide
theorem r267 : shortcutStep^[32] 90647298226 = 11216312 ∧ oddc 32 90647298226 = 12 := by decide
theorem r268 : shortcutStep^[32] 815825684033 = 2725563680 ∧ oddc 32 815825684033 = 15 := by decide
theorem r269 : shortcutStep^[35] 241726128139 = 2725563680 ∧ oddc 35 241726128139 = 18 := by decide
theorem r270 : shortcutStep^[35] 2175535153250 = 2725563676 ∧ oddc 35 2175535153250 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (241726128148 + 309237645312*m)) :
    P (241726128148 + 309237645312*m) ↔ P (9*(241726128148 + 309237645312*m) - 1) := by
  have hB : Bottom (241726128148 + 309237645312*m) := Or.inl ((mod_fact 241726128148 309237645312 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (241726128148 + 309237645312*m) ↔ P (908521228 + 1162261467*m) := form_run hp 241726128148 35 17 908521228 2 309237645312 1162261467 m r263.1 r263.2 (by norm_num) (by norm_num)
  have s9 : P (2175535153331 + 2783138807808*m) ↔ P (2725563676 + 3486784401*m) := form_run hp 2175535153331 35 16 2725563676 4 2783138807808 3486784401 m r264.1 r264.2 (by norm_num) (by norm_num)
  have q1 : P (319041748 + 408146688*m) ↔ P (2871375731 + 3673320192*m) := by
    rw [← nine 319041748 408146688 2871375731 3673320192 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 319041748 408146688 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 319041748 408146688 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (319041748 + 408146688*m) ↔ P (11216312 + 14348907*m) := form_run hp 319041748 8 2 11216312 13 408146688 14348907 m r265.1 r265.2 (by norm_num) (by norm_num)
  have up1 : P (2871375731 + 3673320192*m) ↔ P (908521228 + 1162261467*m) := form_run hp 2871375731 8 4 908521228 15 3673320192 1162261467 m r266.1 r266.2 (by norm_num) (by norm_num)
  have t1 : P (908521228 + 1162261467*m) ↔ P (11216312 + 14348907*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (90647298226 + 115964116992*m) ↔ P (815825684033 + 1043677052928*m) := by
    rw [← nine 90647298226 115964116992 815825684033 1043677052928 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 90647298226 115964116992 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 90647298226 115964116992 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (90647298226 + 115964116992*m) ↔ P (11216312 + 14348907*m) := form_run hp 90647298226 32 12 11216312 3 115964116992 14348907 m r267.1 r267.2 (by norm_num) (by norm_num)
  have up2 : P (815825684033 + 1043677052928*m) ↔ P (2725563680 + 3486784401*m) := form_run hp 815825684033 32 15 2725563680 5 1043677052928 3486784401 m r268.1 r268.2 (by norm_num) (by norm_num)
  have t2 : P (11216312 + 14348907*m) ↔ P (2725563680 + 3486784401*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (241726128139 + 309237645312*m) ↔ P (2175535153250 + 2783138807808*m) := by
    rw [← nine 241726128139 309237645312 2175535153250 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 241726128139 309237645312 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 241726128139 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (241726128139 + 309237645312*m) ↔ P (2725563680 + 3486784401*m) := form_run hp 241726128139 35 18 2725563680 2 309237645312 3486784401 m r269.1 r269.2 (by norm_num) (by norm_num)
  have up3 : P (2175535153250 + 2783138807808*m) ↔ P (2725563676 + 3486784401*m) := form_run hp 2175535153250 35 16 2725563676 4 2783138807808 3486784401 m r270.1 r270.2 (by norm_num) (by norm_num)
  have t3 : P (2725563680 + 3486784401*m) ↔ P (2725563676 + 3486784401*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 241726128148 309237645312 2175535153331 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c2304_1801

/-! ### Class n = 73 mod 4608  (B = 9797894164 + 618475290624 m), 5 helpers -/
namespace c4608_73
theorem r271 : shortcutStep^[36] 9797894164 = 18412564 ∧ oddc 36 9797894164 = 17 := by decide
theorem r272 : shortcutStep^[36] 88181047475 = 55237688 ∧ oddc 36 88181047475 = 16 := by decide
theorem r273 : shortcutStep^[9] 12931732 = 2045843 ∧ oddc 9 12931732 = 4 := by decide
theorem r274 : shortcutStep^[9] 116385587 = 18412564 ∧ oddc 9 116385587 = 4 := by decide
theorem r275 : shortcutStep^[31] 8266973428 = 2045843 ∧ oddc 31 8266973428 = 12 := by decide
theorem r276 : shortcutStep^[31] 74402760851 = 497139200 ∧ oddc 31 74402760851 = 15 := by decide
theorem r277 : shortcutStep^[23] 7847166187 = 497139200 ∧ oddc 23 7847166187 = 12 := by decide
theorem r278 : shortcutStep^[23] 70624495682 = 4474252775 ∧ oddc 23 70624495682 = 12 := by decide
theorem r279 : shortcutStep^[12] 931084660 = 6137521 ∧ oddc 12 931084660 = 3 := by decide
theorem r280 : shortcutStep^[12] 8379761939 = 4474252775 ∧ oddc 12 8379761939 = 7 := by decide
theorem r281 : shortcutStep^[36] 9797894155 = 6137521 ∧ oddc 36 9797894155 = 16 := by decide
theorem r282 : shortcutStep^[36] 88181047394 = 55237688 ∧ oddc 36 88181047394 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (9797894164 + 618475290624*m)) :
    P (9797894164 + 618475290624*m) ↔ P (9*(9797894164 + 618475290624*m) - 1) := by
  have hB : Bottom (9797894164 + 618475290624*m) := Or.inl ((mod_fact 9797894164 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (9797894164 + 618475290624*m) ↔ P (18412564 + 1162261467*m) := form_run hp 9797894164 36 17 18412564 2 618475290624 1162261467 m r271.1 r271.2 (by norm_num) (by norm_num)
  have s9 : P (88181047475 + 5566277615616*m) ↔ P (55237688 + 3486784401*m) := form_run hp 88181047475 36 16 55237688 4 5566277615616 3486784401 m r272.1 r272.2 (by norm_num) (by norm_num)
  have q1 : P (12931732 + 816293376*m) ↔ P (116385587 + 7346640384*m) := by
    rw [← nine 12931732 816293376 116385587 7346640384 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 12931732 816293376 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 12931732 816293376 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (12931732 + 816293376*m) ↔ P (2045843 + 129140163*m) := form_run hp 12931732 9 4 2045843 13 816293376 129140163 m r273.1 r273.2 (by norm_num) (by norm_num)
  have up1 : P (116385587 + 7346640384*m) ↔ P (18412564 + 1162261467*m) := form_run hp 116385587 9 4 18412564 15 7346640384 1162261467 m r274.1 r274.2 (by norm_num) (by norm_num)
  have t1 : P (18412564 + 1162261467*m) ↔ P (2045843 + 129140163*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (8266973428 + 521838526464*m) ↔ P (74402760851 + 4696546738176*m) := by
    rw [← nine 8266973428 521838526464 74402760851 4696546738176 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 8266973428 521838526464 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 8266973428 521838526464 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (8266973428 + 521838526464*m) ↔ P (2045843 + 129140163*m) := form_run hp 8266973428 31 12 2045843 5 521838526464 129140163 m r275.1 r275.2 (by norm_num) (by norm_num)
  have up2 : P (74402760851 + 4696546738176*m) ↔ P (497139200 + 31381059609*m) := form_run hp 74402760851 31 15 497139200 7 4696546738176 31381059609 m r276.1 r276.2 (by norm_num) (by norm_num)
  have t2 : P (2045843 + 129140163*m) ↔ P (497139200 + 31381059609*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (7847166187 + 495338913792*m) ↔ P (70624495682 + 4458050224128*m) := by
    rw [← nine 7847166187 495338913792 70624495682 4458050224128 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 7847166187 495338913792 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 7847166187 495338913792 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (7847166187 + 495338913792*m) ↔ P (497139200 + 31381059609*m) := form_run hp 7847166187 23 12 497139200 10 495338913792 31381059609 m r277.1 r277.2 (by norm_num) (by norm_num)
  have up3 : P (70624495682 + 4458050224128*m) ↔ P (4474252775 + 282429536481*m) := form_run hp 70624495682 23 12 4474252775 12 4458050224128 282429536481 m r278.1 r278.2 (by norm_num) (by norm_num)
  have t3 : P (497139200 + 31381059609*m) ↔ P (4474252775 + 282429536481*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (931084660 + 58773123072*m) ↔ P (8379761939 + 528958107648*m) := by
    rw [← nine 931084660 58773123072 8379761939 528958107648 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 931084660 58773123072 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 931084660 58773123072 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (931084660 + 58773123072*m) ↔ P (6137521 + 387420489*m) := form_run hp 931084660 12 3 6137521 15 58773123072 387420489 m r279.1 r279.2 (by norm_num) (by norm_num)
  have up4 : P (8379761939 + 528958107648*m) ↔ P (4474252775 + 282429536481*m) := form_run hp 8379761939 12 7 4474252775 17 528958107648 282429536481 m r280.1 r280.2 (by norm_num) (by norm_num)
  have t4 : P (4474252775 + 282429536481*m) ↔ P (6137521 + 387420489*m) := up4.symm.trans (q4.symm.trans lo4)
  have q5 : P (9797894155 + 618475290624*m) ↔ P (88181047394 + 5566277615616*m) := by
    rw [← nine 9797894155 618475290624 88181047394 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 9797894155 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 9797894155 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (9797894155 + 618475290624*m) ↔ P (6137521 + 387420489*m) := form_run hp 9797894155 36 16 6137521 2 618475290624 387420489 m r281.1 r281.2 (by norm_num) (by norm_num)
  have up5 : P (88181047394 + 5566277615616*m) ↔ P (55237688 + 3486784401*m) := form_run hp 88181047394 36 16 55237688 4 5566277615616 3486784401 m r282.1 r282.2 (by norm_num) (by norm_num)
  have t5 : P (6137521 + 387420489*m) ↔ P (55237688 + 3486784401*m) := lo5.symm.trans (q5.trans up5)
  rw [nine 9797894164 618475290624 88181047475 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (s9.symm))))))
end c4608_73

/-! ### Class n = 235 mod 4608  (B = 31541166100 + 618475290624 m), 2 helpers -/
namespace c4608_235
theorem r283 : shortcutStep^[36] 31541166100 = 19757773 ∧ oddc 36 31541166100 = 16 := by decide
theorem r284 : shortcutStep^[36] 283870494899 = 59273318 ∧ oddc 36 283870494899 = 15 := by decide
theorem r285 : shortcutStep^[32] 1971322939 = 19757774 ∧ oddc 32 1971322939 = 16 := by decide
theorem r286 : shortcutStep^[32] 17741906450 = 19757773 ∧ oddc 32 17741906450 = 14 := by decide
theorem r287 : shortcutStep^[32] 17741906164 = 19757774 ∧ oddc 32 17741906164 = 14 := by decide
theorem r288 : shortcutStep^[32] 159677155475 = 59273318 ∧ oddc 32 159677155475 = 13 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (31541166100 + 618475290624*m)) :
    P (31541166100 + 618475290624*m) ↔ P (9*(31541166100 + 618475290624*m) - 1) := by
  have hB : Bottom (31541166100 + 618475290624*m) := Or.inl ((mod_fact 31541166100 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (31541166100 + 618475290624*m) ↔ P (19757773 + 387420489*m) := form_run hp 31541166100 36 16 19757773 2 618475290624 387420489 m r283.1 r283.2 (by norm_num) (by norm_num)
  have s9 : P (283870494899 + 5566277615616*m) ↔ P (59273318 + 1162261467*m) := form_run hp 283870494899 36 15 59273318 4 5566277615616 1162261467 m r284.1 r284.2 (by norm_num) (by norm_num)
  have q1 : P (1971322939 + 38654705664*m) ↔ P (17741906450 + 347892350976*m) := by
    rw [← nine 1971322939 38654705664 17741906450 347892350976 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 1971322939 38654705664 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 1971322939 38654705664 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (1971322939 + 38654705664*m) ↔ P (19757774 + 387420489*m) := form_run hp 1971322939 32 16 19757774 2 38654705664 387420489 m r285.1 r285.2 (by norm_num) (by norm_num)
  have up1 : P (17741906450 + 347892350976*m) ↔ P (19757773 + 387420489*m) := form_run hp 17741906450 32 14 19757773 4 347892350976 387420489 m r286.1 r286.2 (by norm_num) (by norm_num)
  have t1 : P (19757773 + 387420489*m) ↔ P (19757774 + 387420489*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (17741906164 + 347892350976*m) ↔ P (159677155475 + 3131031158784*m) := by
    rw [← nine 17741906164 347892350976 159677155475 3131031158784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 17741906164 347892350976 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 17741906164 347892350976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (17741906164 + 347892350976*m) ↔ P (19757774 + 387420489*m) := form_run hp 17741906164 32 14 19757774 4 347892350976 387420489 m r287.1 r287.2 (by norm_num) (by norm_num)
  have up2 : P (159677155475 + 3131031158784*m) ↔ P (59273318 + 1162261467*m) := form_run hp 159677155475 32 13 59273318 6 3131031158784 1162261467 m r288.1 r288.2 (by norm_num) (by norm_num)
  have t2 : P (19757774 + 387420489*m) ↔ P (59273318 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 31541166100 618475290624 283870494899 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c4608_235

/-! ### Class n = 1135 mod 4608  (B = 152337121300 + 618475290624 m), 2 helpers -/
namespace c4608_1135
theorem r289 : shortcutStep^[36] 152337121300 = 286277512 ∧ oddc 36 152337121300 = 17 := by decide
theorem r290 : shortcutStep^[36] 1371034091699 = 23188478309 ∧ oddc 36 1371034091699 = 19 := by decide
theorem r291 : shortcutStep^[34] 114252841099 = 23188478330 ∧ oddc 34 114252841099 = 20 := by decide
theorem r292 : shortcutStep^[34] 1028275569890 = 286277512 ∧ oddc 34 1028275569890 = 14 := by decide
theorem r293 : shortcutStep^[36] 152337121291 = 23188478330 ∧ oddc 36 152337121291 = 21 := by decide
theorem r294 : shortcutStep^[36] 1371034091618 = 23188478309 ∧ oddc 36 1371034091618 = 19 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (152337121300 + 618475290624*m)) :
    P (152337121300 + 618475290624*m) ↔ P (9*(152337121300 + 618475290624*m) - 1) := by
  have hB : Bottom (152337121300 + 618475290624*m) := Or.inl ((mod_fact 152337121300 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (152337121300 + 618475290624*m) ↔ P (286277512 + 1162261467*m) := form_run hp 152337121300 36 17 286277512 2 618475290624 1162261467 m r289.1 r289.2 (by norm_num) (by norm_num)
  have s9 : P (1371034091699 + 5566277615616*m) ↔ P (23188478309 + 94143178827*m) := form_run hp 1371034091699 36 19 23188478309 4 5566277615616 94143178827 m r290.1 r290.2 (by norm_num) (by norm_num)
  have q1 : P (114252841099 + 463856467968*m) ↔ P (1028275569890 + 4174708211712*m) := by
    rw [← nine 114252841099 463856467968 1028275569890 4174708211712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 114252841099 463856467968 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 114252841099 463856467968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (114252841099 + 463856467968*m) ↔ P (23188478330 + 94143178827*m) := form_run hp 114252841099 34 20 23188478330 3 463856467968 94143178827 m r291.1 r291.2 (by norm_num) (by norm_num)
  have up1 : P (1028275569890 + 4174708211712*m) ↔ P (286277512 + 1162261467*m) := form_run hp 1028275569890 34 14 286277512 5 4174708211712 1162261467 m r292.1 r292.2 (by norm_num) (by norm_num)
  have t1 : P (286277512 + 1162261467*m) ↔ P (23188478330 + 94143178827*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (152337121291 + 618475290624*m) ↔ P (1371034091618 + 5566277615616*m) := by
    rw [← nine 152337121291 618475290624 1371034091618 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 152337121291 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 152337121291 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (152337121291 + 618475290624*m) ↔ P (23188478330 + 94143178827*m) := form_run hp 152337121291 36 21 23188478330 2 618475290624 94143178827 m r293.1 r293.2 (by norm_num) (by norm_num)
  have up2 : P (1371034091618 + 5566277615616*m) ↔ P (23188478309 + 94143178827*m) := form_run hp 1371034091618 36 19 23188478309 4 5566277615616 94143178827 m r294.1 r294.2 (by norm_num) (by norm_num)
  have t2 : P (23188478330 + 94143178827*m) ↔ P (23188478309 + 94143178827*m) := lo2.symm.trans (q2.trans up2)
  rw [nine 152337121300 618475290624 1371034091699 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c4608_1135

/-! ### Class n = 1423 mod 4608  (B = 190991826964 + 618475290624 m), 3 helpers -/
namespace c4608_1423
theorem r295 : shortcutStep^[36] 190991826964 = 1076756561 ∧ oddc 36 190991826964 = 18 := by decide
theorem r296 : shortcutStep^[36] 1718926442675 = 1076756555 ∧ oddc 36 1718926442675 = 16 := by decide
theorem r297 : shortcutStep^[35] 95495913586 = 1076756561 ∧ oddc 35 95495913586 = 18 := by decide
theorem r298 : shortcutStep^[35] 859463222273 = 4431097 ∧ oddc 35 859463222273 = 11 := by decide
theorem r299 : shortcutStep^[16] 10755421012 = 4431097 ∧ oddc 16 10755421012 = 3 := by decide
theorem r300 : shortcutStep^[16] 96798789107 = 358918850 ∧ oddc 16 96798789107 = 5 := by decide
theorem r301 : shortcutStep^[26] 5035917268 = 1076756555 ∧ oddc 26 5035917268 = 15 := by decide
theorem r302 : shortcutStep^[26] 45323255411 = 358918850 ∧ oddc 26 45323255411 = 12 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (190991826964 + 618475290624*m)) :
    P (190991826964 + 618475290624*m) ↔ P (9*(190991826964 + 618475290624*m) - 1) := by
  have hB : Bottom (190991826964 + 618475290624*m) := Or.inl ((mod_fact 190991826964 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (190991826964 + 618475290624*m) ↔ P (1076756561 + 3486784401*m) := form_run hp 190991826964 36 18 1076756561 2 618475290624 3486784401 m r295.1 r295.2 (by norm_num) (by norm_num)
  have s9 : P (1718926442675 + 5566277615616*m) ↔ P (1076756555 + 3486784401*m) := form_run hp 1718926442675 36 16 1076756555 4 5566277615616 3486784401 m r296.1 r296.2 (by norm_num) (by norm_num)
  have q1 : P (95495913586 + 309237645312*m) ↔ P (859463222273 + 2783138807808*m) := by
    rw [← nine 95495913586 309237645312 859463222273 2783138807808 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 95495913586 309237645312 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 95495913586 309237645312 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (95495913586 + 309237645312*m) ↔ P (1076756561 + 3486784401*m) := form_run hp 95495913586 35 18 1076756561 2 309237645312 3486784401 m r297.1 r297.2 (by norm_num) (by norm_num)
  have up1 : P (859463222273 + 2783138807808*m) ↔ P (4431097 + 14348907*m) := form_run hp 859463222273 35 11 4431097 4 2783138807808 14348907 m r298.1 r298.2 (by norm_num) (by norm_num)
  have t1 : P (1076756561 + 3486784401*m) ↔ P (4431097 + 14348907*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (10755421012 + 34828517376*m) ↔ P (96798789107 + 313456656384*m) := by
    rw [← nine 10755421012 34828517376 96798789107 313456656384 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 10755421012 34828517376 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 10755421012 34828517376 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (10755421012 + 34828517376*m) ↔ P (4431097 + 14348907*m) := form_run hp 10755421012 16 3 4431097 12 34828517376 14348907 m r299.1 r299.2 (by norm_num) (by norm_num)
  have up2 : P (96798789107 + 313456656384*m) ↔ P (358918850 + 1162261467*m) := form_run hp 96798789107 16 5 358918850 14 313456656384 1162261467 m r300.1 r300.2 (by norm_num) (by norm_num)
  have t2 : P (4431097 + 14348907*m) ↔ P (358918850 + 1162261467*m) := lo2.symm.trans (q2.trans up2)
  have q3 : P (5035917268 + 16307453952*m) ↔ P (45323255411 + 146767085568*m) := by
    rw [← nine 5035917268 16307453952 45323255411 146767085568 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 5035917268 16307453952 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 5035917268 16307453952 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (5035917268 + 16307453952*m) ↔ P (1076756555 + 3486784401*m) := form_run hp 5035917268 26 15 1076756555 5 16307453952 3486784401 m r301.1 r301.2 (by norm_num) (by norm_num)
  have up3 : P (45323255411 + 146767085568*m) ↔ P (358918850 + 1162261467*m) := form_run hp 45323255411 26 12 358918850 7 146767085568 1162261467 m r302.1 r302.2 (by norm_num) (by norm_num)
  have t3 : P (358918850 + 1162261467*m) ↔ P (1076756555 + 3486784401*m) := up3.symm.trans (q3.symm.trans lo3)
  rw [nine 190991826964 618475290624 1718926442675 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c4608_1423

/-! ### Class n = 1711 mod 4608  (B = 229646532628 + 618475290624 m), 6 helpers -/
namespace c4608_1711
theorem r303 : shortcutStep^[36] 229646532628 = 431560196 ∧ oddc 36 229646532628 = 17 := by decide
theorem r304 : shortcutStep^[36] 2066818793651 = 1294680580 ∧ oddc 36 2066818793651 = 16 := by decide
theorem r305 : shortcutStep^[10] 606197035 = 431560196 ∧ oddc 10 606197035 = 6 := by decide
theorem r306 : shortcutStep^[10] 5455773314 = 143853398 ∧ oddc 10 5455773314 = 3 := by decide
theorem r307 : shortcutStep^[32] 129176174836 = 15983711 ∧ oddc 32 129176174836 = 12 := by decide
theorem r308 : shortcutStep^[32] 1162585573523 = 143853398 ∧ oddc 32 1162585573523 = 12 := by decide
theorem r309 : shortcutStep^[34] 172234899604 = 15983711 ∧ oddc 34 172234899604 = 13 := by decide
theorem r310 : shortcutStep^[34] 1550114096435 = 3884041742 ∧ oddc 34 1550114096435 = 16 := by decide
theorem r311 : shortcutStep^[5] 41429778580 = 3884041742 ∧ oddc 5 41429778580 = 1 := by decide
theorem r312 : shortcutStep^[5] 372868007219 = 314607381092 ∧ oddc 5 372868007219 = 3 := by decide
theorem r313 : shortcutStep^[19] 103457627227 = 314607381092 ∧ oddc 19 103457627227 = 13 := by decide
theorem r314 : shortcutStep^[19] 931118645042 = 11652125228 ∧ oddc 19 931118645042 = 8 := by decide
theorem r315 : shortcutStep^[36] 229646532619 = 11652125228 ∧ oddc 36 229646532619 = 20 := by decide
theorem r316 : shortcutStep^[36] 2066818793570 = 1294680580 ∧ oddc 36 2066818793570 = 16 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (229646532628 + 618475290624*m)) :
    P (229646532628 + 618475290624*m) ↔ P (9*(229646532628 + 618475290624*m) - 1) := by
  have hB : Bottom (229646532628 + 618475290624*m) := Or.inl ((mod_fact 229646532628 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (229646532628 + 618475290624*m) ↔ P (431560196 + 1162261467*m) := form_run hp 229646532628 36 17 431560196 2 618475290624 1162261467 m r303.1 r303.2 (by norm_num) (by norm_num)
  have s9 : P (2066818793651 + 5566277615616*m) ↔ P (1294680580 + 3486784401*m) := form_run hp 2066818793651 36 16 1294680580 4 5566277615616 3486784401 m r304.1 r304.2 (by norm_num) (by norm_num)
  have q1 : P (606197035 + 1632586752*m) ↔ P (5455773314 + 14693280768*m) := by
    rw [← nine 606197035 1632586752 5455773314 14693280768 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 606197035 1632586752 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 606197035 1632586752 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (606197035 + 1632586752*m) ↔ P (431560196 + 1162261467*m) := form_run hp 606197035 10 6 431560196 13 1632586752 1162261467 m r305.1 r305.2 (by norm_num) (by norm_num)
  have up1 : P (5455773314 + 14693280768*m) ↔ P (143853398 + 387420489*m) := form_run hp 5455773314 10 3 143853398 15 14693280768 387420489 m r306.1 r306.2 (by norm_num) (by norm_num)
  have t1 : P (431560196 + 1162261467*m) ↔ P (143853398 + 387420489*m) := lo1.symm.trans (q1.trans up1)
  have q2 : P (129176174836 + 347892350976*m) ↔ P (1162585573523 + 3131031158784*m) := by
    rw [← nine 129176174836 347892350976 1162585573523 3131031158784 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 129176174836 347892350976 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 129176174836 347892350976 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (129176174836 + 347892350976*m) ↔ P (15983711 + 43046721*m) := form_run hp 129176174836 32 12 15983711 4 347892350976 43046721 m r307.1 r307.2 (by norm_num) (by norm_num)
  have up2 : P (1162585573523 + 3131031158784*m) ↔ P (143853398 + 387420489*m) := form_run hp 1162585573523 32 12 143853398 6 3131031158784 387420489 m r308.1 r308.2 (by norm_num) (by norm_num)
  have t2 : P (143853398 + 387420489*m) ↔ P (15983711 + 43046721*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (172234899604 + 463856467968*m) ↔ P (1550114096435 + 4174708211712*m) := by
    rw [← nine 172234899604 463856467968 1550114096435 4174708211712 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 172234899604 463856467968 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 172234899604 463856467968 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (172234899604 + 463856467968*m) ↔ P (15983711 + 43046721*m) := form_run hp 172234899604 34 13 15983711 3 463856467968 43046721 m r309.1 r309.2 (by norm_num) (by norm_num)
  have up3 : P (1550114096435 + 4174708211712*m) ↔ P (3884041742 + 10460353203*m) := form_run hp 1550114096435 34 16 3884041742 5 4174708211712 10460353203 m r310.1 r310.2 (by norm_num) (by norm_num)
  have t3 : P (15983711 + 43046721*m) ↔ P (3884041742 + 10460353203*m) := lo3.symm.trans (q3.trans up3)
  have q4 : P (41429778580 + 111577100832*m) ↔ P (372868007219 + 1004193907488*m) := by
    rw [← nine 41429778580 111577100832 372868007219 1004193907488 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 41429778580 111577100832 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 41429778580 111577100832 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo4 : P (41429778580 + 111577100832*m) ↔ P (3884041742 + 10460353203*m) := form_run hp 41429778580 5 1 3884041742 20 111577100832 10460353203 m r311.1 r311.2 (by norm_num) (by norm_num)
  have up4 : P (372868007219 + 1004193907488*m) ↔ P (314607381092 + 847288609443*m) := form_run hp 372868007219 5 3 314607381092 22 1004193907488 847288609443 m r312.1 r312.2 (by norm_num) (by norm_num)
  have t4 : P (3884041742 + 10460353203*m) ↔ P (314607381092 + 847288609443*m) := lo4.symm.trans (q4.trans up4)
  have q5 : P (103457627227 + 278628139008*m) ↔ P (931118645042 + 2507653251072*m) := by
    rw [← nine 103457627227 278628139008 931118645042 2507653251072 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 103457627227 278628139008 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 103457627227 278628139008 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo5 : P (103457627227 + 278628139008*m) ↔ P (314607381092 + 847288609443*m) := form_run hp 103457627227 19 13 314607381092 12 278628139008 847288609443 m r313.1 r313.2 (by norm_num) (by norm_num)
  have up5 : P (931118645042 + 2507653251072*m) ↔ P (11652125228 + 31381059609*m) := form_run hp 931118645042 19 8 11652125228 14 2507653251072 31381059609 m r314.1 r314.2 (by norm_num) (by norm_num)
  have t5 : P (314607381092 + 847288609443*m) ↔ P (11652125228 + 31381059609*m) := lo5.symm.trans (q5.trans up5)
  have q6 : P (229646532619 + 618475290624*m) ↔ P (2066818793570 + 5566277615616*m) := by
    rw [← nine 229646532619 618475290624 2066818793570 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 229646532619 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 229646532619 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo6 : P (229646532619 + 618475290624*m) ↔ P (11652125228 + 31381059609*m) := form_run hp 229646532619 36 20 11652125228 2 618475290624 31381059609 m r315.1 r315.2 (by norm_num) (by norm_num)
  have up6 : P (2066818793570 + 5566277615616*m) ↔ P (1294680580 + 3486784401*m) := form_run hp 2066818793570 36 16 1294680580 4 5566277615616 3486784401 m r316.1 r316.2 (by norm_num) (by norm_num)
  have t6 : P (11652125228 + 31381059609*m) ↔ P (1294680580 + 3486784401*m) := lo6.symm.trans (q6.trans up6)
  rw [nine 229646532628 618475290624 2066818793651 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans (t6.trans (s9.symm)))))))
end c4608_1711

/-! ### Class n = 2377 mod 4608  (B = 319035539476 + 618475290624 m), 3 helpers -/
namespace c4608_2377
theorem r317 : shortcutStep^[36] 319035539476 = 1798629893 ∧ oddc 36 319035539476 = 18 := by decide
theorem r318 : shortcutStep^[36] 2871319855283 = 599543296 ∧ oddc 36 2871319855283 = 15 := by decide
theorem r319 : shortcutStep^[27] 50472419419 = 48563007050 ∧ oddc 27 50472419419 = 17 := by decide
theorem r320 : shortcutStep^[27] 454251774770 = 1798629893 ∧ oddc 27 454251774770 = 12 := by decide
theorem r321 : shortcutStep^[29] 201889677682 = 599543297 ∧ oddc 29 201889677682 = 13 := by decide
theorem r322 : shortcutStep^[29] 1817007099137 = 48563007050 ∧ oddc 29 1817007099137 = 15 := by decide
theorem r323 : shortcutStep^[36] 319035539467 = 599543297 ∧ oddc 36 319035539467 = 17 := by decide
theorem r324 : shortcutStep^[36] 2871319855202 = 599543296 ∧ oddc 36 2871319855202 = 15 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (319035539476 + 618475290624*m)) :
    P (319035539476 + 618475290624*m) ↔ P (9*(319035539476 + 618475290624*m) - 1) := by
  have hB : Bottom (319035539476 + 618475290624*m) := Or.inl ((mod_fact 319035539476 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (319035539476 + 618475290624*m) ↔ P (1798629893 + 3486784401*m) := form_run hp 319035539476 36 18 1798629893 2 618475290624 3486784401 m r317.1 r317.2 (by norm_num) (by norm_num)
  have s9 : P (2871319855283 + 5566277615616*m) ↔ P (599543296 + 1162261467*m) := form_run hp 2871319855283 36 15 599543296 4 5566277615616 1162261467 m r318.1 r318.2 (by norm_num) (by norm_num)
  have q1 : P (50472419419 + 97844723712*m) ↔ P (454251774770 + 880602513408*m) := by
    rw [← nine 50472419419 97844723712 454251774770 880602513408 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 50472419419 97844723712 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 50472419419 97844723712 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (50472419419 + 97844723712*m) ↔ P (48563007050 + 94143178827*m) := form_run hp 50472419419 27 17 48563007050 6 97844723712 94143178827 m r319.1 r319.2 (by norm_num) (by norm_num)
  have up1 : P (454251774770 + 880602513408*m) ↔ P (1798629893 + 3486784401*m) := form_run hp 454251774770 27 12 1798629893 8 880602513408 3486784401 m r320.1 r320.2 (by norm_num) (by norm_num)
  have t1 : P (1798629893 + 3486784401*m) ↔ P (48563007050 + 94143178827*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (201889677682 + 391378894848*m) ↔ P (1817007099137 + 3522410053632*m) := by
    rw [← nine 201889677682 391378894848 1817007099137 3522410053632 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 201889677682 391378894848 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 201889677682 391378894848 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (201889677682 + 391378894848*m) ↔ P (599543297 + 1162261467*m) := form_run hp 201889677682 29 13 599543297 6 391378894848 1162261467 m r321.1 r321.2 (by norm_num) (by norm_num)
  have up2 : P (1817007099137 + 3522410053632*m) ↔ P (48563007050 + 94143178827*m) := form_run hp 1817007099137 29 15 48563007050 8 3522410053632 94143178827 m r322.1 r322.2 (by norm_num) (by norm_num)
  have t2 : P (48563007050 + 94143178827*m) ↔ P (599543297 + 1162261467*m) := up2.symm.trans (q2.symm.trans lo2)
  have q3 : P (319035539467 + 618475290624*m) ↔ P (2871319855202 + 5566277615616*m) := by
    rw [← nine 319035539467 618475290624 2871319855202 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inl ((mod_fact 319035539467 618475290624 m 144 (by norm_num)).trans (by norm_num))))
      ((mod_fact 319035539467 618475290624 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo3 : P (319035539467 + 618475290624*m) ↔ P (599543297 + 1162261467*m) := form_run hp 319035539467 36 17 599543297 2 618475290624 1162261467 m r323.1 r323.2 (by norm_num) (by norm_num)
  have up3 : P (2871319855202 + 5566277615616*m) ↔ P (599543296 + 1162261467*m) := form_run hp 2871319855202 36 15 599543296 4 5566277615616 1162261467 m r324.1 r324.2 (by norm_num) (by norm_num)
  have t3 : P (599543297 + 1162261467*m) ↔ P (599543296 + 1162261467*m) := lo3.symm.trans (q3.trans up3)
  rw [nine 319035539476 618475290624 2871319855283 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (t3.trans (s9.symm))))
end c4608_2377

/-! ### Class n = 2539 mod 4608  (B = 340778811412 + 618475290624 m), 2 helpers -/
namespace c4608_2539
theorem r325 : shortcutStep^[36] 340778811412 = 640404053 ∧ oddc 36 340778811412 = 17 := by decide
theorem r326 : shortcutStep^[36] 3067009302707 = 213468017 ∧ oddc 36 3067009302707 = 14 := by decide
theorem r327 : shortcutStep^[33] 42597351316 = 1921212152 ∧ oddc 33 42597351316 = 18 := by decide
theorem r328 : shortcutStep^[33] 383376161843 = 640404053 ∧ oddc 33 383376161843 = 15 := by decide
theorem r329 : shortcutStep^[9] 4047986098 = 213468017 ∧ oddc 9 4047986098 = 3 := by decide
theorem r330 : shortcutStep^[9] 36431874881 = 1921212152 ∧ oddc 9 36431874881 = 3 := by decide
theorem close {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ)
    (below : TriplingAgreementBelowWith rank P (340778811412 + 618475290624*m)) :
    P (340778811412 + 618475290624*m) ↔ P (9*(340778811412 + 618475290624*m) - 1) := by
  have hB : Bottom (340778811412 + 618475290624*m) := Or.inl ((mod_fact 340778811412 618475290624 m 288 (by norm_num)).trans (by norm_num))
  have s0 : P (340778811412 + 618475290624*m) ↔ P (640404053 + 1162261467*m) := form_run hp 340778811412 36 17 640404053 2 618475290624 1162261467 m r325.1 r325.2 (by norm_num) (by norm_num)
  have s9 : P (3067009302707 + 5566277615616*m) ↔ P (213468017 + 387420489*m) := form_run hp 3067009302707 36 14 213468017 4 5566277615616 387420489 m r326.1 r326.2 (by norm_num) (by norm_num)
  have q1 : P (42597351316 + 77309411328*m) ↔ P (383376161843 + 695784701952*m) := by
    rw [← nine 42597351316 77309411328 383376161843 695784701952 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inl ((mod_fact 42597351316 77309411328 m 288 (by norm_num)).trans (by norm_num)))
      ((mod_fact 42597351316 77309411328 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo1 : P (42597351316 + 77309411328*m) ↔ P (1921212152 + 3486784401*m) := form_run hp 42597351316 33 18 1921212152 2 77309411328 3486784401 m r327.1 r327.2 (by norm_num) (by norm_num)
  have up1 : P (383376161843 + 695784701952*m) ↔ P (640404053 + 1162261467*m) := form_run hp 383376161843 33 15 640404053 4 695784701952 1162261467 m r328.1 r328.2 (by norm_num) (by norm_num)
  have t1 : P (640404053 + 1162261467*m) ↔ P (1921212152 + 3486784401*m) := up1.symm.trans (q1.symm.trans lo1)
  have q2 : P (4047986098 + 7346640384*m) ↔ P (36431874881 + 66119763456*m) := by
    rw [← nine 4047986098 7346640384 36431874881 66119763456 m (by norm_num) (by norm_num) (by norm_num)]
    exact buy _ _ hB (Or.inr (Or.inr ((mod_fact 4047986098 7346640384 m 288 (by norm_num)).trans (by norm_num))))
      ((mod_fact 4047986098 7346640384 m 9 (by norm_num)).trans (by norm_num))
      (Nat.add_lt_add_of_lt_of_le (by norm_num) (Nat.mul_le_mul_right m (by norm_num))) below
  have lo2 : P (4047986098 + 7346640384*m) ↔ P (213468017 + 387420489*m) := form_run hp 4047986098 9 3 213468017 15 7346640384 387420489 m r329.1 r329.2 (by norm_num) (by norm_num)
  have up2 : P (36431874881 + 66119763456*m) ↔ P (1921212152 + 3486784401*m) := form_run hp 36431874881 9 3 1921212152 17 66119763456 3486784401 m r330.1 r330.2 (by norm_num) (by norm_num)
  have t2 : P (1921212152 + 3486784401*m) ↔ P (213468017 + 387420489*m) := up2.symm.trans (q2.symm.trans lo2)
  rw [nine 340778811412 618475290624 3067009302707 5566277615616 m (by norm_num) (by norm_num) (by norm_num)]
  exact s0.trans (t1.trans (t2.trans (s9.symm)))
end c4608_2539

end CollatzConjecture.ThreeRow224Height25p3
