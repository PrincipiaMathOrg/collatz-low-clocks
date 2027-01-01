import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 44, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `44` as
`X_44(n) ↔ X_48(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 7 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^44 r`
(or `9c ≤ 1 + 2^48 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_314_44_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A44
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `75` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[31] 15850845241723 = 35303692061 ∧ oddc 31 15850845241723 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[24] 270826551116594 = 2859599056880 ∧ oddc 24 270826551116594 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[29] 35664401793115 = 694882570821263 ∧ oddc 29 35664401793115 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[29] 320979616138034 = 2859599056880 ∧ oddc 29 320979616138034 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[24] 90275517038827 = 77209174535699 ∧ oddc 24 90275517038827 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[24] 812479653349442 = 694882570821263 ∧ oddc 24 812479653349442 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[32] 31701690482770 = 694882570821353 ∧ oddc 32 31701690482770 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[32] 285315214344929 = 77209174535699 ∧ oddc 32 285315214344929 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[21] 33853318889563 = 694882570821353 ∧ oddc 21 33853318889563 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[21] 304679870006066 = 317733228542 ∧ oddc 21 304679870006066 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[3] 94143178828 = 35303692061 ∧ oddc 3 94143178828 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[31] 142657607175506 = 8578797170816 ∧ oddc 31 142657607175506 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[3] 847288609444 = 317733228542 ∧ oddc 3 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[37] 1082331756811 = 27458427158 ∧ oddc 37 1082331756811 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[37] 9740985811298 = 1016978782 ∧ oddc 37 9740985811298 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[25] 21403533268 = 247125844421 ∧ oddc 25 21403533268 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[25] 192631799411 = 1016978782 ∧ oddc 25 192631799411 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[3] 219667417264 = 27458427158 ∧ oddc 3 219667417264 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[3] 1977006755368 = 247125844421 ∧ oddc 3 1977006755368 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[45] 19791209300059 = 12868195755977 ∧ oddc 45 19791209300059 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[45] 178120883700530 = 5883948677 ∧ oddc 45 178120883700530 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[29] 17832200896594 = 38604587267935 ∧ oddc 29 17832200896594 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[35] 28179280429723 = 8578797170816 ∧ oddc 35 28179280429723 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[29] 160489808069345 = 12868195755977 ∧ oddc 29 160489808069345 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[18] 19042491875419 = 38604587267935 ∧ oddc 18 19042491875419 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[18] 171382426878770 = 476599842814 ∧ oddc 18 171382426878770 = 6 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[7] 6778308875572 = 476599842814 ∧ oddc 7 6778308875572 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[7] 61004779880147 = 115813761803720 ∧ oddc 7 61004779880147 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[26] 20061226008658 = 115813761803741 ∧ oddc 26 20061226008658 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[26] 180551034077921 = 115813761803720 ∧ oddc 26 180551034077921 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[45] 19791209300050 = 38604587267918 ∧ oddc 45 19791209300050 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[45] 178120883700449 = 115813761803741 ∧ oddc 45 178120883700449 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[34] 21134460321883 = 38604587267918 ∧ oddc 34 21134460321883 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[35] 253613523867506 = 11767897354 ∧ oddc 35 253613523867506 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[34] 190210142896946 = 158866614272 ∧ oddc 34 190210142896946 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[4] 31381059610 = 5883948677 ∧ oddc 4 31381059610 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[4] 282429536482 = 158866614272 ∧ oddc 4 282429536482 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[33] 95105071448731 = 12868195756007 ∧ oddc 33 95105071448731 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[33] 855945643038578 = 158866614272 ∧ oddc 33 855945643038578 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[30] 35664401793268 = 5883948677 ∧ oddc 30 35664401793268 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[30] 320979616139411 = 12868195756007 ∧ oddc 30 320979616139411 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[35] 4696546736395 = 5883948677 ∧ oddc 35 4696546736395 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[35] 42268920627554 = 17651846024 ∧ oddc 35 42268920627554 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[26] 82556485588 = 476599842812 ∧ oddc 26 82556485588 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[35] 84537841287412 = 11767897354 ∧ oddc 35 84537841287412 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[26] 743008370291 = 17651846024 ∧ oddc 26 743008370291 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[4] 2541865828330 = 476599842812 ∧ oddc 4 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[41] 144723218006107 = 167286544827011 ∧ oddc 41 144723218006107 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[41] 1302508962054962 = 229473998392 ∧ oddc 41 1302508962054962 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[36] 366330645577963 = 167286544827014 ∧ oddc 36 366330645577963 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[36] 3296975810201666 = 167286544827011 ∧ oddc 36 3296975810201666 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[14] 139248221838427 = 167286544827014 ∧ oddc 14 139248221838427 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[14] 1253233996545842 = 6195797956556 ∧ oddc 14 1253233996545842 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[4] 407953774918 = 229473998392 ∧ oddc 4 407953774918 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[4] 3671583974254 = 6195797956556 ∧ oddc 4 3671583974254 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[35] 760840571586707 = 77209174535726 ∧ oddc 35 760840571586707 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[45] 148434069751147 = 397166535683 ∧ oddc 45 148434069751147 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[45] 1335906627760322 = 1634430188 ∧ oddc 45 1335906627760322 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[38] 3478923508267 = 397166535677 ∧ oddc 38 3478923508267 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[38] 31310311574402 = 1634430188 ∧ oddc 38 31310311574402 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[5] 156905298046 = 397166535683 ∧ oddc 5 156905298046 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[5] 1412147682406 = 397166535677 ∧ oddc 5 1412147682406 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[42] 233783659855963 = 135116055437168 ∧ oddc 42 233783659855963 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[42] 2104052938703666 = 556033149949 ∧ oddc 42 2104052938703666 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[37] 591764889010411 = 45038685145723 ∧ oddc 37 591764889010411 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d69 : shortcutStep^[37] 5325884001093698 = 135116055437168 ∧ oddc 37 5325884001093698 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[35] 28179280429138 = 694882570821596 ∧ oddc 35 28179280429138 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d70 : shortcutStep^[26] 210642873090130 = 45038685145723 ∧ oddc 26 210642873090130 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d71 : shortcutStep^[26] 1895785857811169 = 405348166311500 ∧ oddc 26 1895785857811169 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d72 : shortcutStep^[23] 236973232226395 = 405348166311500 ∧ oddc 23 236973232226395 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d73 : shortcutStep^[23] 2132759090037554 = 5004298349525 ∧ oddc 23 2132759090037554 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d74 : shortcutStep^[5] 659002251790 = 556033149949 ∧ oddc 5 659002251790 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d75 : shortcutStep^[5] 5931020266102 = 5004298349525 ∧ oddc 5 5931020266102 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[35] 253613523862241 = 77209174535726 ∧ oddc 35 253613523862241 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[24] 30091839012955 = 694882570821596 ∧ oddc 24 30091839012955 = 18 := by decide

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
theorem buyC {k m c S E Q R : ℕ} (hsrc : 736 + 2592*k = Q + R*m)
    (hbot : Bottom (c + 2^S*3^E*m)) (h9 : (c + 2^S*3^E*m) % 9 = 1) (hc0 : 0 < c)
    (hQ : 9*c ≤ 1 + Q) (hR : 9*(2^S*3^E) ≤ R)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (82 + 288*k) (Or.inr (Or.inr (by omega)))]
  have h1 : 9*(2^S*3^E*m) ≤ R*m := by
    calc 9*(2^S*3^E*m) = (9*(2^S*3^E))*m := by ring
      _ ≤ R*m := Nat.mul_le_mul_right m hR
  obtain ⟨X, hX⟩ : ∃ X, 2^S*3^E*m = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, R*m = Z := ⟨_, rfl⟩
  rw [hX] at h1 ⊢
  rw [hZ] at h1 hsrc
  omega

/-! ## The classes -/

/-- The class `n = 3 mod 8` of height 44: 9 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^44*(3 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(3 + 8*m)) ↔ P (1 + 2^48*(3 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^48*3 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (15850845241723 + 2^31*3^9*m) ↔ P (9*(15850845241723 + 2^31*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 15850845241723 31 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (15850845241723 + 2^31*3^9*m) ↔ P (35303692061 + 3^23*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(15850845241723 + 2^31*3^9*m) - 1) ↔ P (8578797170816 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (28179280429723 + 2^35*3^7*m) ↔ P (9*(28179280429723 + 2^35*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 28179280429723 35 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (28179280429723 + 2^35*3^7*m) ↔ P (8578797170816 + 3^28*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(28179280429723 + 2^35*3^7*m) - 1) ↔ P (11767897354 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (84537841287412 + 2^35*3^8*m) ↔ P (9*(84537841287412 + 2^35*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 84537841287412 35 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (84537841287412 + 2^35*3^8*m) ↔ P (11767897354 + 3^22*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(84537841287412 + 2^35*3^8*m) - 1) ↔ P (77209174535726 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (28179280429138 + 2^35*3^7*m) ↔ P (9*(28179280429138 + 2^35*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 28179280429138 35 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (28179280429138 + 2^35*3^7*m) ↔ P (694882570821596 + 3^32*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(28179280429138 + 2^35*3^7*m) - 1) ↔ P (77209174535726 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (30091839012955 + 2^24*3^14*m) ↔ P (9*(30091839012955 + 2^24*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 30091839012955 24 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (30091839012955 + 2^24*3^14*m) ↔ P (694882570821596 + 3^32*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(30091839012955 + 2^24*3^14*m) - 1) ↔ P (2859599056880 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q6 : P (35664401793115 + 2^29*3^11*m) ↔ P (9*(35664401793115 + 2^29*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 35664401793115 29 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (35664401793115 + 2^29*3^11*m) ↔ P (694882570821263 + 3^32*m) := arm hp d11.1 d11.2 (by norm_num)
  have up6 : P (9*(35664401793115 + 2^29*3^11*m) - 1) ↔ P (2859599056880 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q7 : P (90275517038827 + 2^24*3^15*m) ↔ P (9*(90275517038827 + 2^24*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 90275517038827 24 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (90275517038827 + 2^24*3^15*m) ↔ P (77209174535699 + 3^30*m) := arm hp d13.1 d13.2 (by norm_num)
  have up7 : P (9*(90275517038827 + 2^24*3^15*m) - 1) ↔ P (694882570821263 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q8 : P (31701690482770 + 2^32*3^9*m) ↔ P (9*(31701690482770 + 2^32*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31701690482770 32 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (31701690482770 + 2^32*3^9*m) ↔ P (694882570821353 + 3^32*m) := arm hp d15.1 d15.2 (by norm_num)
  have up8 : P (9*(31701690482770 + 2^32*3^9*m) - 1) ↔ P (77209174535699 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q9 : P (33853318889563 + 2^21*3^16*m) ↔ P (9*(33853318889563 + 2^21*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33853318889563 21 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (33853318889563 + 2^21*3^16*m) ↔ P (694882570821353 + 3^32*m) := arm hp d17.1 d17.2 (by norm_num)
  have up9 : P (9*(33853318889563 + 2^21*3^16*m) - 1) ↔ P (317733228542 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have L10 := lab_even hp 22 (3 + 8*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(3 + 8*m)) ↔ P (35303692061 + 3^23*m) := by
    rw [L10, show 1 + 3^22*(3 + 8*m) = 94143178828 + 2^3*3^22*m by ring]
    exact arm hp d19.1 d19.2 (by norm_num)
  have L20 := lab_even hp 24 (3 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(3 + 8*m)) ↔ P (317733228542 + 3^25*m) := by
    rw [L20, show 1 + 3^24*(3 + 8*m) = 847288609444 + 2^3*3^24*m by ring]
    exact arm hp d20.1 d20.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((up7.symm.trans (q7.symm.trans lo7)).trans
    ((up8.symm.trans (q8.symm.trans lo8)).trans
    ((lo9.symm.trans (q9.trans up9))))))))))).trans L2.symm)

/-- The class `n = 7 mod 8` of height 44: 2 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^44*(7 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(7 + 8*m)) ↔ P (1 + 2^48*(7 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^48*7 + 2^51*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (1082331756811 + 2^37*3^2*m) ↔ P (9*(1082331756811 + 2^37*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1082331756811 37 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1082331756811 + 2^37*3^2*m) ↔ P (27458427158 + 3^22*m) := arm hp d21.1 d21.2 (by norm_num)
  have up1 : P (9*(1082331756811 + 2^37*3^2*m) - 1) ↔ P (1016978782 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q2 : P (21403533268 + 2^25*3^6*m) ↔ P (9*(21403533268 + 2^25*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 21403533268 25 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (21403533268 + 2^25*3^6*m) ↔ P (247125844421 + 3^24*m) := arm hp d23.1 d23.2 (by norm_num)
  have up2 : P (9*(21403533268 + 2^25*3^6*m) - 1) ↔ P (1016978782 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have L10 := lab_even hp 22 (7 + 8*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(7 + 8*m)) ↔ P (27458427158 + 3^22*m) := by
    rw [L10, show 1 + 3^22*(7 + 8*m) = 219667417264 + 2^3*3^22*m by ring]
    exact arm hp d25.1 d25.2 (by norm_num)
  have L20 := lab_even hp 24 (7 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(7 + 8*m)) ↔ P (247125844421 + 3^24*m) := by
    rw [L20, show 1 + 3^24*(7 + 8*m) = 1977006755368 + 2^3*3^24*m by ring]
    exact arm hp d26.1 d26.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 1 mod 16` of height 44: 7 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^44*(1 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(1 + 16*m)) ↔ P (1 + 2^48*(1 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^48*1 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (19791209300059 + 2^45*3^2*m) ↔ P (9*(19791209300059 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19791209300059 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (19791209300059 + 2^45*3^2*m) ↔ P (12868195755977 + 3^30*m) := arm hp d27.1 d27.2 (by norm_num)
  have up1 : P (9*(19791209300059 + 2^45*3^2*m) - 1) ↔ P (5883948677 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q2 : P (17832200896594 + 2^29*3^12*m) ↔ P (9*(17832200896594 + 2^29*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 17832200896594 29 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (17832200896594 + 2^29*3^12*m) ↔ P (38604587267935 + 3^31*m) := arm hp d29.1 d29.2 (by norm_num)
  have up2 : P (9*(17832200896594 + 2^29*3^12*m) - 1) ↔ P (12868195755977 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q3 : P (19042491875419 + 2^18*3^19*m) ↔ P (9*(19042491875419 + 2^18*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19042491875419 18 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (19042491875419 + 2^18*3^19*m) ↔ P (38604587267935 + 3^31*m) := arm hp d31.1 d31.2 (by norm_num)
  have up3 : P (9*(19042491875419 + 2^18*3^19*m) - 1) ↔ P (476599842814 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q4 : P (6778308875572 + 2^7*3^25*m) ↔ P (9*(6778308875572 + 2^7*3^25*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 6778308875572 7 25 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (6778308875572 + 2^7*3^25*m) ↔ P (476599842814 + 3^27*m) := arm hp d33.1 d33.2 (by norm_num)
  have up4 : P (9*(6778308875572 + 2^7*3^25*m) - 1) ↔ P (115813761803720 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q5 : P (20061226008658 + 2^26*3^14*m) ↔ P (9*(20061226008658 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 20061226008658 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (20061226008658 + 2^26*3^14*m) ↔ P (115813761803741 + 3^32*m) := arm hp d35.1 d35.2 (by norm_num)
  have up5 : P (9*(20061226008658 + 2^26*3^14*m) - 1) ↔ P (115813761803720 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have q6 : P (19791209300050 + 2^45*3^2*m) ↔ P (9*(19791209300050 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 19791209300050 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (19791209300050 + 2^45*3^2*m) ↔ P (38604587267918 + 3^31*m) := arm hp d37.1 d37.2 (by norm_num)
  have up6 : P (9*(19791209300050 + 2^45*3^2*m) - 1) ↔ P (115813761803741 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d38.1 d38.2 (by norm_num)
  have q7 : P (21134460321883 + 2^34*3^9*m) ↔ P (9*(21134460321883 + 2^34*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 21134460321883 34 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (21134460321883 + 2^34*3^9*m) ↔ P (38604587267918 + 3^31*m) := arm hp d39.1 d39.2 (by norm_num)
  have up7 : P (9*(21134460321883 + 2^34*3^9*m) - 1) ↔ P (158866614272 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have L10 := lab_even hp 22 (1 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(1 + 16*m)) ↔ P (5883948677 + 3^23*m) := by
    rw [L10, show 1 + 3^22*(1 + 16*m) = 31381059610 + 2^4*3^22*m by ring]
    exact arm hp d41.1 d41.2 (by norm_num)
  have L20 := lab_even hp 24 (1 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(1 + 16*m)) ↔ P (158866614272 + 3^26*m) := by
    rw [L20, show 1 + 3^24*(1 + 16*m) = 282429536482 + 2^4*3^24*m by ring]
    exact arm hp d42.1 d42.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((lo7.symm.trans (q7.trans up7))))))))).trans L2.symm)

/-- The class `n = 9 mod 16` of height 44: 4 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^44*(9 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(9 + 16*m)) ↔ P (1 + 2^48*(9 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^48*9 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (95105071448731 + 2^33*3^9*m) ↔ P (9*(95105071448731 + 2^33*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 95105071448731 33 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (95105071448731 + 2^33*3^9*m) ↔ P (12868195756007 + 3^28*m) := arm hp d43.1 d43.2 (by norm_num)
  have up1 : P (9*(95105071448731 + 2^33*3^9*m) - 1) ↔ P (158866614272 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have q2 : P (35664401793268 + 2^30*3^10*m) ↔ P (9*(35664401793268 + 2^30*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 35664401793268 30 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (35664401793268 + 2^30*3^10*m) ↔ P (5883948677 + 3^21*m) := arm hp d45.1 d45.2 (by norm_num)
  have up2 : P (9*(35664401793268 + 2^30*3^10*m) - 1) ↔ P (12868195756007 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q3 : P (4696546736395 + 2^35*3^5*m) ↔ P (9*(4696546736395 + 2^35*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4696546736395 35 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (4696546736395 + 2^35*3^5*m) ↔ P (5883948677 + 3^21*m) := arm hp d47.1 d47.2 (by norm_num)
  have up3 : P (9*(4696546736395 + 2^35*3^5*m) - 1) ↔ P (17651846024 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q4 : P (82556485588 + 2^26*3^7*m) ↔ P (9*(82556485588 + 2^26*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 82556485588 26 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (82556485588 + 2^26*3^7*m) ↔ P (476599842812 + 3^25*m) := arm hp d49.1 d49.2 (by norm_num)
  have up4 : P (9*(82556485588 + 2^26*3^7*m) - 1) ↔ P (17651846024 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have L10 := lab_even hp 22 (9 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(9 + 16*m)) ↔ P (158866614272 + 3^24*m) := by
    rw [L10, show 1 + 3^22*(9 + 16*m) = 282429536482 + 2^4*3^22*m by ring]
    exact arm hp d42.1 d42.2 (by norm_num)
  have L20 := lab_even hp 24 (9 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(9 + 16*m)) ↔ P (476599842812 + 3^25*m) := by
    rw [L20, show 1 + 3^24*(9 + 16*m) = 2541865828330 + 2^4*3^24*m by ring]
    exact arm hp d51.1 d51.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)))))).trans L2.symm)

/-- The class `n = 13 mod 16` of height 44: 3 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^44*(13 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(13 + 16*m)) ↔ P (1 + 2^48*(13 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^48*13 + 2^52*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (144723218006107 + 2^41*3^4*m) ↔ P (9*(144723218006107 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 144723218006107 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (144723218006107 + 2^41*3^4*m) ↔ P (167286544827011 + 3^30*m) := arm hp d52.1 d52.2 (by norm_num)
  have up1 : P (9*(144723218006107 + 2^41*3^4*m) - 1) ↔ P (229473998392 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d53.1 d53.2 (by norm_num)
  have q2 : P (366330645577963 + 2^36*3^8*m) ↔ P (9*(366330645577963 + 2^36*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 366330645577963 36 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (366330645577963 + 2^36*3^8*m) ↔ P (167286544827014 + 3^30*m) := arm hp d54.1 d54.2 (by norm_num)
  have up2 : P (9*(366330645577963 + 2^36*3^8*m) - 1) ↔ P (167286544827011 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d55.1 d55.2 (by norm_num)
  have q3 : P (139248221838427 + 2^14*3^21*m) ↔ P (9*(139248221838427 + 2^14*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 139248221838427 14 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (139248221838427 + 2^14*3^21*m) ↔ P (167286544827014 + 3^30*m) := arm hp d56.1 d56.2 (by norm_num)
  have up3 : P (9*(139248221838427 + 2^14*3^21*m) - 1) ↔ P (6195797956556 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d57.1 d57.2 (by norm_num)
  have L10 := lab_even hp 22 (13 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(13 + 16*m)) ↔ P (229473998392 + 3^24*m) := by
    rw [L10, show 1 + 3^22*(13 + 16*m) = 407953774918 + 2^4*3^22*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  have L20 := lab_even hp 24 (13 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(13 + 16*m)) ↔ P (6195797956556 + 3^27*m) := by
    rw [L20, show 1 + 3^24*(13 + 16*m) = 3671583974254 + 2^4*3^24*m by ring]
    exact arm hp d59.1 d59.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 5 mod 32` of height 44: 2 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^44*(5 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(5 + 32*m)) ↔ P (1 + 2^48*(5 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^48*5 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (148434069751147 + 2^45*3^3*m) ↔ P (9*(148434069751147 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 148434069751147 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (148434069751147 + 2^45*3^3*m) ↔ P (397166535683 + 3^26*m) := arm hp d60.1 d60.2 (by norm_num)
  have up1 : P (9*(148434069751147 + 2^45*3^3*m) - 1) ↔ P (1634430188 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d61.1 d61.2 (by norm_num)
  have q2 : P (3478923508267 + 2^38*3^4*m) ↔ P (9*(3478923508267 + 2^38*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3478923508267 38 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (3478923508267 + 2^38*3^4*m) ↔ P (397166535677 + 3^26*m) := arm hp d62.1 d62.2 (by norm_num)
  have up2 : P (9*(3478923508267 + 2^38*3^4*m) - 1) ↔ P (1634430188 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d63.1 d63.2 (by norm_num)
  have L10 := lab_even hp 22 (5 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(5 + 32*m)) ↔ P (397166535683 + 3^26*m) := by
    rw [L10, show 1 + 3^22*(5 + 32*m) = 156905298046 + 2^5*3^22*m by ring]
    exact arm hp d64.1 d64.2 (by norm_num)
  have L20 := lab_even hp 24 (5 + 32*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(5 + 32*m)) ↔ P (397166535677 + 3^26*m) := by
    rw [L20, show 1 + 3^24*(5 + 32*m) = 1412147682406 + 2^5*3^24*m by ring]
    exact arm hp d65.1 d65.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 21 mod 32` of height 44: 4 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^44*(21 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^44*(21 + 32*m)) ↔ P (1 + 2^48*(21 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^48*21 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (233783659855963 + 2^42*3^4*m) ↔ P (9*(233783659855963 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 233783659855963 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (233783659855963 + 2^42*3^4*m) ↔ P (135116055437168 + 3^30*m) := arm hp d66.1 d66.2 (by norm_num)
  have up1 : P (9*(233783659855963 + 2^42*3^4*m) - 1) ↔ P (556033149949 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d67.1 d67.2 (by norm_num)
  have q2 : P (591764889010411 + 2^37*3^8*m) ↔ P (9*(591764889010411 + 2^37*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 591764889010411 37 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (591764889010411 + 2^37*3^8*m) ↔ P (45038685145723 + 3^29*m) := arm hp d68.1 d68.2 (by norm_num)
  have up2 : P (9*(591764889010411 + 2^37*3^8*m) - 1) ↔ P (135116055437168 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d69.1 d69.2 (by norm_num)
  have q3 : P (210642873090130 + 2^26*3^14*m) ↔ P (9*(210642873090130 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 210642873090130 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (210642873090130 + 2^26*3^14*m) ↔ P (45038685145723 + 3^29*m) := arm hp d70.1 d70.2 (by norm_num)
  have up3 : P (9*(210642873090130 + 2^26*3^14*m) - 1) ↔ P (405348166311500 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d71.1 d71.2 (by norm_num)
  have q4 : P (236973232226395 + 2^23*3^16*m) ↔ P (9*(236973232226395 + 2^23*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 236973232226395 23 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (236973232226395 + 2^23*3^16*m) ↔ P (405348166311500 + 3^31*m) := arm hp d72.1 d72.2 (by norm_num)
  have up4 : P (9*(236973232226395 + 2^23*3^16*m) - 1) ↔ P (5004298349525 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d73.1 d73.2 (by norm_num)
  have L10 := lab_even hp 22 (21 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(21 + 32*m)) ↔ P (556033149949 + 3^25*m) := by
    rw [L10, show 1 + 3^22*(21 + 32*m) = 659002251790 + 2^5*3^22*m by ring]
    exact arm hp d74.1 d74.2 (by norm_num)
  have L20 := lab_even hp 24 (21 + 32*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(21 + 32*m)) ↔ P (5004298349525 + 3^27*m) := by
    rw [L20, show 1 + 3^24*(21 + 32*m) = 5931020266102 + 2^5*3^24*m by ring]
    exact arm hp d75.1 d75.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 44, every physical cofactor.** -/
theorem q314_a44 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^44*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 44 n h]
  rcases (show n % 8 = 3 ∨ n % 8 = 7 ∨ n % 16 = 1 ∨ n % 16 = 9 ∨ n % 16 = 13 ∨ n % 32 = 5 ∨ n % 32 = 21 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls4 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls5 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls6 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 21 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls7 hp k m h below

end CollatzConjecture.ThreeSplit314A44
