import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 49, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `49` as
`X_48(n) ↔ X_50(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 3 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^49 r`
(or `9c ≤ 1 + 2^53 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_49_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A49
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `30` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[35] 169075682574427 = 1389765141639650 ∧ oddc 35 169075682574427 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[2] 2541865828330 = 1906399371248 ∧ oddc 2 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[44] 178120883699803 = 77209174535534 ∧ oddc 44 178120883699803 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[44] 1603087953298226 = 105911076181 ∧ oddc 44 1603087953298226 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[28] 160489808068690 = 694882570819817 ∧ oddc 28 160489808068690 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[28] 1444408272618209 = 77209174535534 ∧ oddc 28 1444408272618209 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[47] 158329674399826 = 694882570819825 ∧ oddc 47 158329674399826 = 31 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[47] 1424967069598433 = 694882570819817 ∧ oddc 47 1424967069598433 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[36] 169075682574427 = 694882570819825 ∧ oddc 36 169075682574427 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[36] 1521681143169842 = 317733228542 ∧ oddc 36 1521681143169842 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[3] 282429536482 = 105911076181 ∧ oddc 3 282429536482 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[35] 1521681143169842 = 211822152361 ∧ oddc 35 1521681143169842 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[3] 847288609444 = 317733228542 ∧ oddc 3 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[42] 667953313874011 = 386045872677521 ∧ oddc 42 667953313874011 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[42] 6011579824866098 = 1588666142708 ∧ oddc 42 6011579824866098 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[26] 601836780257362 = 1158137618032568 ∧ oddc 26 601836780257362 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[26] 5416531022316257 = 386045872677521 ∧ oddc 26 5416531022316257 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[45] 593736278999122 = 3474412854097715 ∧ oddc 45 593736278999122 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[45] 5343626510992097 = 1158137618032568 ∧ oddc 45 5343626510992097 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[34] 634033809653851 = 3474412854097715 ∧ oddc 34 634033809653851 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[34] 5706304286884658 = 529555380902 ∧ oddc 34 5706304286884658 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[3] 1412147682406 = 1588666142708 ∧ oddc 3 1412147682406 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[30] 427972821516523 = 463255047213223 ∧ oddc 30 427972821516523 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[3] 4236443047216 = 529555380902 ∧ oddc 3 4236443047216 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[30] 3851755393648706 = 1389765141639650 ∧ oddc 30 3851755393648706 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[38] 150289495621714 = 463255047213230 ∧ oddc 38 150289495621714 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[38] 1352605460595425 = 463255047213223 ∧ oddc 38 1352605460595425 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[27] 160489808068699 = 463255047213230 ∧ oddc 27 160489808068699 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[27] 1444408272618290 = 1906399371248 ∧ oddc 27 1444408272618290 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[2] 847288609444 = 211822152361 ∧ oddc 2 847288609444 = 0 := by decide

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

/-- The class `n = 3 mod 4` of height 49: 4 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^49*(3 + 4*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^48*(3 + 4*m)) ↔ P (1 + 2^50*(3 + 4*m)) := by
  have hsrc : 272 + 432*i = 2^49*3 + 2^51*m := by rw [h]; ring
  have q1 : P (169075682574427 + 2^35*3^8*m) ↔ P (9*(169075682574427 + 2^35*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 169075682574427 35 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (169075682574427 + 2^35*3^8*m) ↔ P (1389765141639650 + 3^32*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(169075682574427 + 2^35*3^8*m) - 1) ↔ P (211822152361 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (427972821516523 + 2^30*3^12*m) ↔ P (9*(427972821516523 + 2^30*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 427972821516523 30 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (427972821516523 + 2^30*3^12*m) ↔ P (463255047213223 + 3^31*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(427972821516523 + 2^30*3^12*m) - 1) ↔ P (1389765141639650 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (150289495621714 + 2^38*3^6*m) ↔ P (9*(150289495621714 + 2^38*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 150289495621714 38 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (150289495621714 + 2^38*3^6*m) ↔ P (463255047213230 + 3^31*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(150289495621714 + 2^38*3^6*m) - 1) ↔ P (463255047213223 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (160489808068699 + 2^27*3^13*m) ↔ P (9*(160489808068699 + 2^27*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 160489808068699 27 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (160489808068699 + 2^27*3^13*m) ↔ P (463255047213230 + 3^31*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(160489808068699 + 2^27*3^13*m) - 1) ↔ P (1906399371248 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have L10 := lab_even hp 24 (3 + 4*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(3 + 4*m)) ↔ P (211822152361 + 3^24*m) := by
    rw [L10, show 1 + 3^24*(3 + 4*m) = 847288609444 + 2^2*3^24*m by ring]
    exact arm hp d9.1 d9.2 (by norm_num)
  have L20 := lab_even hp 25 (3 + 4*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(3 + 4*m)) ↔ P (1906399371248 + 3^26*m) := by
    rw [L20, show 1 + 3^25*(3 + 4*m) = 2541865828330 + 2^2*3^25*m by ring]
    exact arm hp d10.1 d10.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 1 mod 8` of height 49: 4 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^49*(1 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^48*(1 + 8*m)) ↔ P (1 + 2^50*(1 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^49*1 + 2^52*m := by rw [h]; ring
  have q1 : P (178120883699803 + 2^44*3^4*m) ↔ P (9*(178120883699803 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 178120883699803 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (178120883699803 + 2^44*3^4*m) ↔ P (77209174535534 + 3^31*m) := arm hp d11.1 d11.2 (by norm_num)
  have up1 : P (9*(178120883699803 + 2^44*3^4*m) - 1) ↔ P (105911076181 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q2 : P (160489808068690 + 2^28*3^14*m) ↔ P (9*(160489808068690 + 2^28*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 160489808068690 28 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (160489808068690 + 2^28*3^14*m) ↔ P (694882570819817 + 3^33*m) := arm hp d13.1 d13.2 (by norm_num)
  have up2 : P (9*(160489808068690 + 2^28*3^14*m) - 1) ↔ P (77209174535534 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q3 : P (158329674399826 + 2^47*3^2*m) ↔ P (9*(158329674399826 + 2^47*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 158329674399826 47 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (158329674399826 + 2^47*3^2*m) ↔ P (694882570819825 + 3^33*m) := arm hp d15.1 d15.2 (by norm_num)
  have up3 : P (9*(158329674399826 + 2^47*3^2*m) - 1) ↔ P (694882570819817 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q4 : P (169075682574427 + 2^36*3^9*m) ↔ P (9*(169075682574427 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 169075682574427 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (169075682574427 + 2^36*3^9*m) ↔ P (694882570819825 + 3^33*m) := arm hp d17.1 d17.2 (by norm_num)
  have up4 : P (9*(169075682574427 + 2^36*3^9*m) - 1) ↔ P (317733228542 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have L10 := lab_even hp 24 (1 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(1 + 8*m)) ↔ P (105911076181 + 3^25*m) := by
    rw [L10, show 1 + 3^24*(1 + 8*m) = 282429536482 + 2^3*3^24*m by ring]
    exact arm hp d19.1 d19.2 (by norm_num)
  have L20 := lab_even hp 25 (1 + 8*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(1 + 8*m)) ↔ P (317733228542 + 3^26*m) := by
    rw [L20, show 1 + 3^25*(1 + 8*m) = 847288609444 + 2^3*3^25*m by ring]
    exact arm hp d20.1 d20.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 5 mod 8` of height 49: 4 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^49*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^48*(5 + 8*m)) ↔ P (1 + 2^50*(5 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^49*5 + 2^52*m := by rw [h]; ring
  have q1 : P (667953313874011 + 2^42*3^5*m) ↔ P (9*(667953313874011 + 2^42*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 667953313874011 42 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (667953313874011 + 2^42*3^5*m) ↔ P (386045872677521 + 3^31*m) := arm hp d21.1 d21.2 (by norm_num)
  have up1 : P (9*(667953313874011 + 2^42*3^5*m) - 1) ↔ P (1588666142708 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q2 : P (601836780257362 + 2^26*3^15*m) ↔ P (9*(601836780257362 + 2^26*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 601836780257362 26 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (601836780257362 + 2^26*3^15*m) ↔ P (1158137618032568 + 3^32*m) := arm hp d23.1 d23.2 (by norm_num)
  have up2 : P (9*(601836780257362 + 2^26*3^15*m) - 1) ↔ P (386045872677521 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have q3 : P (593736278999122 + 2^45*3^3*m) ↔ P (9*(593736278999122 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 593736278999122 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (593736278999122 + 2^45*3^3*m) ↔ P (3474412854097715 + 3^33*m) := arm hp d25.1 d25.2 (by norm_num)
  have up3 : P (9*(593736278999122 + 2^45*3^3*m) - 1) ↔ P (1158137618032568 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q4 : P (634033809653851 + 2^34*3^10*m) ↔ P (9*(634033809653851 + 2^34*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 634033809653851 34 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (634033809653851 + 2^34*3^10*m) ↔ P (3474412854097715 + 3^33*m) := arm hp d27.1 d27.2 (by norm_num)
  have up4 : P (9*(634033809653851 + 2^34*3^10*m) - 1) ↔ P (529555380902 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have L10 := lab_even hp 24 (5 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(5 + 8*m)) ↔ P (1588666142708 + 3^26*m) := by
    rw [L10, show 1 + 3^24*(5 + 8*m) = 1412147682406 + 2^3*3^24*m by ring]
    exact arm hp d29.1 d29.2 (by norm_num)
  have L20 := lab_even hp 25 (5 + 8*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(5 + 8*m)) ↔ P (529555380902 + 3^25*m) := by
    rw [L20, show 1 + 3^25*(5 + 8*m) = 4236443047216 + 2^3*3^25*m by ring]
    exact arm hp d30.1 d30.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 49, every physical cofactor.** -/
theorem q303_a49 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^49*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 49 n (by norm_num) h, show 49-1 = 48 by norm_num,
    show 49+1 = 50 by norm_num]
  rcases (show n % 4 = 3 ∨ n % 8 = 1 ∨ n % 8 = 5 by clear h below hp; omega) with hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls3 hp i m h below

end CollatzConjecture.ThreeSplit303A49
