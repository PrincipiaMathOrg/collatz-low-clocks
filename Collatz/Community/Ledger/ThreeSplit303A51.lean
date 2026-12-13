import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 51, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `51` as
`X_50(n) ↔ X_52(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 2 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^51 r`
(or `9c ≤ 1 + 2^55 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_51_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A51
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `19` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[35] 169075682574427 = 1389765141639650 ∧ oddc 35 169075682574427 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[26] 19499511680338067 = 463255047213014 ∧ oddc 26 19499511680338067 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[18] 2056589122535659 = 463255047213014 ∧ oddc 18 2056589122535659 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[18] 18509302102820930 = 4169295424917121 ∧ oddc 18 18509302102820930 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[34] 760840571584594 = 4169295424917121 ∧ oddc 34 760840571584594 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[34] 6847565144261345 = 4169295424917107 ∧ oddc 34 6847565144261345 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[26] 2166612408926443 = 4169295424917107 ∧ oddc 26 2166612408926443 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[26] 19499511680337986 = 37523658824253881 ∧ oddc 26 19499511680337986 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[31] 855945643032667 = 37523658824253881 ∧ oddc 31 855945643032667 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[31] 7703510787294002 = 1906399371247 ∧ oddc 31 7703510787294002 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[2] 7625597484988 = 1906399371247 ∧ oddc 2 7625597484988 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[35] 1521681143169842 = 211822152361 ∧ oddc 35 1521681143169842 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[30] 427972821516523 = 463255047213223 ∧ oddc 30 427972821516523 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[30] 3851755393648706 = 1389765141639650 ∧ oddc 30 3851755393648706 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[37] 676302730297723 = 1906399371248 ∧ oddc 37 676302730297723 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[37] 6086724572679506 = 463255047213223 ∧ oddc 37 6086724572679506 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[2] 847288609444 = 211822152361 ∧ oddc 2 847288609444 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[2] 2541865828330 = 1906399371248 ∧ oddc 2 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[26] 2166612408926452 = 1906399371248 ∧ oddc 26 2166612408926452 = 10 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E m` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms: one `affine_run` each, no parity assumption on the class variable `m` -/

/-- `k` forced steps on `c + 2^k 3^E m` reach `T^k(c) + 3^(E+o) m`. -/
theorem arm {c k o v E D m : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*m) ↔ P (v + 3^D*m) := by
  have h1 : c + 2^k*3^E*m = c + 2^k*(3^E*m) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*m) = 3^(E+o)*m by ring, hD]

/-- The same for the upper arm `9b - 1` of `b = c + 2^k 3^E m`. -/
theorem up {c u k o v E D m : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*m) - 1) ↔ P (v + 3^D*m) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*m) = 2^k*3^(E+2)*m by ring,
    arm hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-! ## Labels, as orbit values (no parity assumption) -/

/-- Even grade: `X_(2g)(n) ↔ P(1 + 3^g n)`, which is `T^(2g)` of the label. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- Odd grade: `X_(2g+1)(n) ↔ P(2 + 3^(g+1) n)`, which is `T^(2g+1)` of the label. -/
theorem lab_odd (g n : ℕ) : P (1 + 2^(2*g+1)*n) ↔ P (2 + 3^(g+1)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  exact t1.symm.trans t2

/-! ## Buying one parent on the class -/

/-- A bottom parent `1 mod 9`, below the source at this height on the whole class: the callback
`below` pays for it. The price splits into the constant term `hQ` and the slope `hR`. -/
theorem buyC {i m c S E Q R : ℕ} (hsrc : 272 + 432*i = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 3*c ≤ Q) (hR : 3*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  have h1 : 3*(2^S*3^E*m) ≤ R*m := by
    calc 3*(2^S*3^E*m) = (3*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-! ## The classes -/

/-- The class `n = 1 mod 4` of height 51: 3 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^51*(1 + 4*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^50*(1 + 4*m)) ↔ P (1 + 2^52*(1 + 4*m)) := by
  have hsrc : 272 + 432*i = 2^51*1 + 2^53*m := by rw [h]; ring
  have q1 : P (169075682574427 + 2^35*3^9*m) ↔ P (9*(169075682574427 + 2^35*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 169075682574427 35 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (169075682574427 + 2^35*3^9*m) ↔ P (1389765141639650 + 3^33*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(169075682574427 + 2^35*3^9*m) - 1) ↔ P (211822152361 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (427972821516523 + 2^30*3^13*m) ↔ P (9*(427972821516523 + 2^30*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 427972821516523 30 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (427972821516523 + 2^30*3^13*m) ↔ P (463255047213223 + 3^32*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(427972821516523 + 2^30*3^13*m) - 1) ↔ P (1389765141639650 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (676302730297723 + 2^37*3^9*m) ↔ P (9*(676302730297723 + 2^37*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 676302730297723 37 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (676302730297723 + 2^37*3^9*m) ↔ P (1906399371248 + 3^27*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(676302730297723 + 2^37*3^9*m) - 1) ↔ P (463255047213223 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have L10 := lab_even hp 25 (1 + 4*m)
  rw [show 2*25 = 50 by norm_num] at L10
  have L1 : P (1 + 2^50*(1 + 4*m)) ↔ P (211822152361 + 3^25*m) := by
    rw [L10, show 1 + 3^25*(1 + 4*m) = 847288609444 + 2^2*3^25*m by ring]
    exact arm hp d7.1 d7.2 (by norm_num)
  have L20 := lab_even hp 26 (1 + 4*m)
  rw [show 2*26 = 52 by norm_num] at L20
  have L2 : P (1 + 2^52*(1 + 4*m)) ↔ P (1906399371248 + 3^27*m) := by
    rw [L20, show 1 + 3^26*(1 + 4*m) = 2541865828330 + 2^2*3^26*m by ring]
    exact arm hp d8.1 d8.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 3 mod 4` of height 51: 5 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^51*(3 + 4*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^50*(3 + 4*m)) ↔ P (1 + 2^52*(3 + 4*m)) := by
  have hsrc : 272 + 432*i = 2^51*3 + 2^53*m := by rw [h]; ring
  have q1 : P (2166612408926452 + 2^26*3^16*m) ↔ P (9*(2166612408926452 + 2^26*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2166612408926452 26 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (2166612408926452 + 2^26*3^16*m) ↔ P (1906399371248 + 3^26*m) := arm hp d9.1 d9.2 (by norm_num)
  have up1 : P (9*(2166612408926452 + 2^26*3^16*m) - 1) ↔ P (463255047213014 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q2 : P (2056589122535659 + 2^18*3^21*m) ↔ P (9*(2056589122535659 + 2^18*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2056589122535659 18 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (2056589122535659 + 2^18*3^21*m) ↔ P (463255047213014 + 3^31*m) := arm hp d11.1 d11.2 (by norm_num)
  have up2 : P (9*(2056589122535659 + 2^18*3^21*m) - 1) ↔ P (4169295424917121 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q3 : P (760840571584594 + 2^34*3^10*m) ↔ P (9*(760840571584594 + 2^34*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 760840571584594 34 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (760840571584594 + 2^34*3^10*m) ↔ P (4169295424917121 + 3^33*m) := arm hp d13.1 d13.2 (by norm_num)
  have up3 : P (9*(760840571584594 + 2^34*3^10*m) - 1) ↔ P (4169295424917107 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q4 : P (2166612408926443 + 2^26*3^16*m) ↔ P (9*(2166612408926443 + 2^26*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2166612408926443 26 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (2166612408926443 + 2^26*3^16*m) ↔ P (4169295424917107 + 3^33*m) := arm hp d15.1 d15.2 (by norm_num)
  have up4 : P (9*(2166612408926443 + 2^26*3^16*m) - 1) ↔ P (37523658824253881 + 3^35*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q5 : P (855945643032667 + 2^31*3^12*m) ↔ P (9*(855945643032667 + 2^31*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 855945643032667 31 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (855945643032667 + 2^31*3^12*m) ↔ P (37523658824253881 + 3^35*m) := arm hp d17.1 d17.2 (by norm_num)
  have up5 : P (9*(855945643032667 + 2^31*3^12*m) - 1) ↔ P (1906399371247 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have L10 := lab_even hp 25 (3 + 4*m)
  rw [show 2*25 = 50 by norm_num] at L10
  have L1 : P (1 + 2^50*(3 + 4*m)) ↔ P (1906399371248 + 3^26*m) := by
    rw [L10, show 1 + 3^25*(3 + 4*m) = 2541865828330 + 2^2*3^25*m by ring]
    exact arm hp d8.1 d8.2 (by norm_num)
  have L20 := lab_even hp 26 (3 + 4*m)
  rw [show 2*26 = 52 by norm_num] at L20
  have L2 : P (1 + 2^52*(3 + 4*m)) ↔ P (1906399371247 + 3^26*m) := by
    rw [L20, show 1 + 3^26*(3 + 4*m) = 7625597484988 + 2^2*3^26*m by ring]
    exact arm hp d19.1 d19.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 51, every physical cofactor.** -/
theorem q303_a51 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^51*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 51 n (by norm_num) h, show 51-1 = 50 by norm_num,
    show 51+1 = 52 by norm_num]
  rcases (show n % 4 = 1 ∨ n % 4 = 3 by clear h below hp; omega) with hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls2 hp i m h below

end CollatzConjecture.ThreeSplit303A51
