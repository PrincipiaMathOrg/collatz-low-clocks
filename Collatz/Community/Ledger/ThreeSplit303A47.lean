import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 47, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `47` as
`X_46(n) ↔ X_48(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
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
below the source on its whole class: the price splits into the constant term `3c ≤ 2^47 r`
(or `9c ≤ 1 + 2^51 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_47_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A47
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `58` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[42] 133590662775163 = 105911076181 ∧ oddc 42 133590662775163 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[3] 847288609444 = 317733228542 ∧ oddc 3 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[42] 311711546474587 = 180154740582872 ∧ oddc 42 311711546474587 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[42] 2805403918271282 = 741377533265 ∧ oddc 42 2805403918271282 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[26] 280857164120146 = 540464221748621 ∧ oddc 26 280857164120146 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[26] 2527714477081313 = 180154740582872 ∧ oddc 26 2527714477081313 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[45] 277076930199634 = 1621392665245874 ∧ oddc 45 277076930199634 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[45] 2493692371796705 = 540464221748621 ∧ oddc 45 2493692371796705 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[34] 295882444505179 = 1621392665245874 ∧ oddc 34 295882444505179 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[34] 2662942000546610 = 247125844421 ∧ oddc 34 2662942000546610 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[3] 659002251790 = 741377533265 ∧ oddc 3 659002251790 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[42] 1202315964976466 = 77209174535716 ∧ oddc 42 1202315964976466 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[3] 1977006755368 = 247125844421 ∧ oddc 3 1977006755368 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[40] 16698832846939 = 347441285411669 ∧ oddc 40 16698832846939 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[40] 150289495622450 = 52955538092 ∧ oddc 40 150289495622450 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[35] 42268920643819 = 115813761803909 ∧ oddc 35 42268920643819 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[35] 380420285794370 = 347441285411669 ∧ oddc 35 380420285794370 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[43] 14843406975058 = 1042323856235311 ∧ oddc 43 14843406975058 = 31 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[43] 133590662775521 = 115813761803909 ∧ oddc 43 133590662775521 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[32] 15850845241435 = 1042323856235311 ∧ oddc 32 15850845241435 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[32] 142657607172914 = 158866614272 ∧ oddc 32 142657607172914 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[4] 94143178828 = 52955538092 ∧ oddc 4 94143178828 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[15] 128536820158834 = 8578797170636 ∧ oddc 15 128536820158834 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[4] 282429536482 = 158866614272 ∧ oddc 4 282429536482 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[42] 200385994162708 = 5883948677 ∧ oddc 42 200385994162708 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[42] 1803473947464371 = 158866614271 ∧ oddc 42 1803473947464371 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[35] 4696546736395 = 5883948677 ∧ oddc 35 4696546736395 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[35] 42268920627554 = 17651846024 ∧ oddc 35 42268920627554 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[26] 82556485588 = 476599842812 ∧ oddc 26 82556485588 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[26] 743008370291 = 17651846024 ∧ oddc 26 743008370291 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[4] 847288609444 = 158866614271 ∧ oddc 4 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[4] 2541865828330 = 476599842812 ∧ oddc 4 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[43] 578892872024443 = 76491332797 ∧ oddc 43 578892872024443 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[15] 1156831381429505 = 77209174535716 ∧ oddc 15 1156831381429505 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[43] 5210035848219986 = 167286544827014 ∧ oddc 43 5210035848219986 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[14] 139248221838427 = 167286544827014 ∧ oddc 14 139248221838427 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[14] 1253233996545842 = 6195797956556 ∧ oddc 14 1253233996545842 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[4] 1223861324752 = 76491332797 ∧ oddc 4 1223861324752 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[4] 3671583974254 = 6195797956556 ∧ oddc 4 3671583974254 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[36] 7827577895179 = 132388845227 ∧ oddc 36 7827577895179 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[36] 70448201056610 = 44129615066 ∧ oddc 36 70448201056610 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[33] 978447236914 = 397166535677 ∧ oddc 33 978447236914 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[33] 8806025132225 = 44129615066 ∧ oddc 33 8806025132225 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[5] 470715894136 = 132388845227 ∧ oddc 5 470715894136 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[23] 135413275558258 = 8578797170636 ∧ oddc 23 135413275558258 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[5] 1412147682406 = 397166535677 ∧ oddc 5 1412147682406 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[44] 935134639423867 = 185344383316 ∧ oddc 44 935134639423867 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[44] 8416211754814802 = 45038685145723 ∧ oddc 44 8416211754814802 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[26] 210642873090130 = 45038685145723 ∧ oddc 26 210642873090130 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[26] 1895785857811169 = 405348166311500 ∧ oddc 26 1895785857811169 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[23] 236973232226395 = 405348166311500 ∧ oddc 23 236973232226395 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[23] 2132759090037554 = 5004298349525 ∧ oddc 23 2132759090037554 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[5] 1977006755368 = 185344383316 ∧ oddc 5 1977006755368 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[5] 5931020266102 = 5004298349525 ∧ oddc 5 5931020266102 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[23] 1218719480024321 = 694882570821353 ∧ oddc 23 1218719480024321 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[21] 33853318889563 = 694882570821353 ∧ oddc 21 33853318889563 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[21] 304679870006066 = 317733228542 ∧ oddc 21 304679870006066 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[3] 282429536482 = 105911076181 ∧ oddc 3 282429536482 = 1 := by decide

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

/-- The class `n = 3 mod 8` of height 47: 4 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^47*(3 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(3 + 8*m)) ↔ P (1 + 2^48*(3 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^47*3 + 2^50*m := by rw [h]; ring
  have q1 : P (133590662775163 + 2^42*3^4*m) ↔ P (9*(133590662775163 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 133590662775163 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (133590662775163 + 2^42*3^4*m) ↔ P (105911076181 + 3^24*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(133590662775163 + 2^42*3^4*m) - 1) ↔ P (77209174535716 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (128536820158834 + 2^15*3^21*m) ↔ P (9*(128536820158834 + 2^15*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 128536820158834 15 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (128536820158834 + 2^15*3^21*m) ↔ P (8578797170636 + 3^28*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(128536820158834 + 2^15*3^21*m) - 1) ↔ P (77209174535716 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (135413275558258 + 2^23*3^16*m) ↔ P (9*(135413275558258 + 2^23*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 135413275558258 23 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (135413275558258 + 2^23*3^16*m) ↔ P (8578797170636 + 3^28*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(135413275558258 + 2^23*3^16*m) - 1) ↔ P (694882570821353 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (33853318889563 + 2^21*3^16*m) ↔ P (9*(33853318889563 + 2^21*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33853318889563 21 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (33853318889563 + 2^21*3^16*m) ↔ P (694882570821353 + 3^32*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(33853318889563 + 2^21*3^16*m) - 1) ↔ P (317733228542 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have L10 := lab_even hp 23 (3 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(3 + 8*m)) ↔ P (105911076181 + 3^24*m) := by
    rw [L10, show 1 + 3^23*(3 + 8*m) = 282429536482 + 2^3*3^23*m by ring]
    exact arm hp d9.1 d9.2 (by norm_num)
  have L20 := lab_even hp 24 (3 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(3 + 8*m)) ↔ P (317733228542 + 3^25*m) := by
    rw [L20, show 1 + 3^24*(3 + 8*m) = 847288609444 + 2^3*3^24*m by ring]
    exact arm hp d10.1 d10.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 7 mod 8` of height 47: 4 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^47*(7 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(7 + 8*m)) ↔ P (1 + 2^48*(7 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^47*7 + 2^50*m := by rw [h]; ring
  have q1 : P (311711546474587 + 2^42*3^4*m) ↔ P (9*(311711546474587 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 311711546474587 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (311711546474587 + 2^42*3^4*m) ↔ P (180154740582872 + 3^30*m) := arm hp d11.1 d11.2 (by norm_num)
  have up1 : P (9*(311711546474587 + 2^42*3^4*m) - 1) ↔ P (741377533265 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q2 : P (280857164120146 + 2^26*3^14*m) ↔ P (9*(280857164120146 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 280857164120146 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (280857164120146 + 2^26*3^14*m) ↔ P (540464221748621 + 3^31*m) := arm hp d13.1 d13.2 (by norm_num)
  have up2 : P (9*(280857164120146 + 2^26*3^14*m) - 1) ↔ P (180154740582872 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have q3 : P (277076930199634 + 2^45*3^2*m) ↔ P (9*(277076930199634 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 277076930199634 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (277076930199634 + 2^45*3^2*m) ↔ P (1621392665245874 + 3^32*m) := arm hp d15.1 d15.2 (by norm_num)
  have up3 : P (9*(277076930199634 + 2^45*3^2*m) - 1) ↔ P (540464221748621 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q4 : P (295882444505179 + 2^34*3^9*m) ↔ P (9*(295882444505179 + 2^34*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 295882444505179 34 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (295882444505179 + 2^34*3^9*m) ↔ P (1621392665245874 + 3^32*m) := arm hp d17.1 d17.2 (by norm_num)
  have up4 : P (9*(295882444505179 + 2^34*3^9*m) - 1) ↔ P (247125844421 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have L10 := lab_even hp 23 (7 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(7 + 8*m)) ↔ P (741377533265 + 3^25*m) := by
    rw [L10, show 1 + 3^23*(7 + 8*m) = 659002251790 + 2^3*3^23*m by ring]
    exact arm hp d19.1 d19.2 (by norm_num)
  have L20 := lab_even hp 24 (7 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(7 + 8*m)) ↔ P (247125844421 + 3^24*m) := by
    rw [L20, show 1 + 3^24*(7 + 8*m) = 1977006755368 + 2^3*3^24*m by ring]
    exact arm hp d20.1 d20.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 1 mod 16` of height 47: 4 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^47*(1 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(1 + 16*m)) ↔ P (1 + 2^48*(1 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^47*1 + 2^51*m := by rw [h]; ring
  have q1 : P (16698832846939 + 2^40*3^5*m) ↔ P (9*(16698832846939 + 2^40*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 16698832846939 40 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (16698832846939 + 2^40*3^5*m) ↔ P (347441285411669 + 3^33*m) := arm hp d21.1 d21.2 (by norm_num)
  have up1 : P (9*(16698832846939 + 2^40*3^5*m) - 1) ↔ P (52955538092 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q2 : P (42268920643819 + 2^35*3^9*m) ↔ P (9*(42268920643819 + 2^35*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 42268920643819 35 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (42268920643819 + 2^35*3^9*m) ↔ P (115813761803909 + 3^32*m) := arm hp d23.1 d23.2 (by norm_num)
  have up2 : P (9*(42268920643819 + 2^35*3^9*m) - 1) ↔ P (347441285411669 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have q3 : P (14843406975058 + 2^43*3^3*m) ↔ P (9*(14843406975058 + 2^43*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 14843406975058 43 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (14843406975058 + 2^43*3^3*m) ↔ P (1042323856235311 + 3^34*m) := arm hp d25.1 d25.2 (by norm_num)
  have up3 : P (9*(14843406975058 + 2^43*3^3*m) - 1) ↔ P (115813761803909 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q4 : P (15850845241435 + 2^32*3^10*m) ↔ P (9*(15850845241435 + 2^32*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 15850845241435 32 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (15850845241435 + 2^32*3^10*m) ↔ P (1042323856235311 + 3^34*m) := arm hp d27.1 d27.2 (by norm_num)
  have up4 : P (9*(15850845241435 + 2^32*3^10*m) - 1) ↔ P (158866614272 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have L10 := lab_even hp 23 (1 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(1 + 16*m)) ↔ P (52955538092 + 3^25*m) := by
    rw [L10, show 1 + 3^23*(1 + 16*m) = 94143178828 + 2^4*3^23*m by ring]
    exact arm hp d29.1 d29.2 (by norm_num)
  have L20 := lab_even hp 24 (1 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(1 + 16*m)) ↔ P (158866614272 + 3^26*m) := by
    rw [L20, show 1 + 3^24*(1 + 16*m) = 282429536482 + 2^4*3^24*m by ring]
    exact arm hp d30.1 d30.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 9 mod 16` of height 47: 3 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^47*(9 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(9 + 16*m)) ↔ P (1 + 2^48*(9 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^47*9 + 2^51*m := by rw [h]; ring
  have q1 : P (200385994162708 + 2^42*3^4*m) ↔ P (9*(200385994162708 + 2^42*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 200385994162708 42 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (200385994162708 + 2^42*3^4*m) ↔ P (5883948677 + 3^21*m) := arm hp d31.1 d31.2 (by norm_num)
  have up1 : P (9*(200385994162708 + 2^42*3^4*m) - 1) ↔ P (158866614271 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q2 : P (4696546736395 + 2^35*3^5*m) ↔ P (9*(4696546736395 + 2^35*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 4696546736395 35 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (4696546736395 + 2^35*3^5*m) ↔ P (5883948677 + 3^21*m) := arm hp d33.1 d33.2 (by norm_num)
  have up2 : P (9*(4696546736395 + 2^35*3^5*m) - 1) ↔ P (17651846024 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q3 : P (82556485588 + 2^26*3^7*m) ↔ P (9*(82556485588 + 2^26*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 82556485588 26 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (82556485588 + 2^26*3^7*m) ↔ P (476599842812 + 3^25*m) := arm hp d35.1 d35.2 (by norm_num)
  have up3 : P (9*(82556485588 + 2^26*3^7*m) - 1) ↔ P (17651846024 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have L10 := lab_even hp 23 (9 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(9 + 16*m)) ↔ P (158866614271 + 3^24*m) := by
    rw [L10, show 1 + 3^23*(9 + 16*m) = 847288609444 + 2^4*3^23*m by ring]
    exact arm hp d37.1 d37.2 (by norm_num)
  have L20 := lab_even hp 24 (9 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(9 + 16*m)) ↔ P (476599842812 + 3^25*m) := by
    rw [L20, show 1 + 3^24*(9 + 16*m) = 2541865828330 + 2^4*3^24*m by ring]
    exact arm hp d38.1 d38.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 13 mod 16` of height 47: 2 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^47*(13 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(13 + 16*m)) ↔ P (1 + 2^48*(13 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^47*13 + 2^51*m := by rw [h]; ring
  have q1 : P (578892872024443 + 2^43*3^4*m) ↔ P (9*(578892872024443 + 2^43*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 578892872024443 43 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (578892872024443 + 2^43*3^4*m) ↔ P (76491332797 + 3^23*m) := arm hp d39.1 d39.2 (by norm_num)
  have up1 : P (9*(578892872024443 + 2^43*3^4*m) - 1) ↔ P (167286544827014 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q2 : P (139248221838427 + 2^14*3^21*m) ↔ P (9*(139248221838427 + 2^14*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 139248221838427 14 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (139248221838427 + 2^14*3^21*m) ↔ P (167286544827014 + 3^30*m) := arm hp d41.1 d41.2 (by norm_num)
  have up2 : P (9*(139248221838427 + 2^14*3^21*m) - 1) ↔ P (6195797956556 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have L10 := lab_even hp 23 (13 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(13 + 16*m)) ↔ P (76491332797 + 3^23*m) := by
    rw [L10, show 1 + 3^23*(13 + 16*m) = 1223861324752 + 2^4*3^23*m by ring]
    exact arm hp d43.1 d43.2 (by norm_num)
  have L20 := lab_even hp 24 (13 + 16*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(13 + 16*m)) ↔ P (6195797956556 + 3^27*m) := by
    rw [L20, show 1 + 3^24*(13 + 16*m) = 3671583974254 + 2^4*3^24*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)))).trans L2.symm)

/-- The class `n = 5 mod 32` of height 47: 2 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^47*(5 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(5 + 32*m)) ↔ P (1 + 2^48*(5 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^47*5 + 2^52*m := by rw [h]; ring
  have q1 : P (7827577895179 + 2^36*3^6*m) ↔ P (9*(7827577895179 + 2^36*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7827577895179 36 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7827577895179 + 2^36*3^6*m) ↔ P (132388845227 + 3^25*m) := arm hp d45.1 d45.2 (by norm_num)
  have up1 : P (9*(7827577895179 + 2^36*3^6*m) - 1) ↔ P (44129615066 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q2 : P (978447236914 + 2^33*3^6*m) ↔ P (9*(978447236914 + 2^33*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 978447236914 33 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (978447236914 + 2^33*3^6*m) ↔ P (397166535677 + 3^26*m) := arm hp d47.1 d47.2 (by norm_num)
  have up2 : P (9*(978447236914 + 2^33*3^6*m) - 1) ↔ P (44129615066 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have L10 := lab_even hp 23 (5 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(5 + 32*m)) ↔ P (132388845227 + 3^25*m) := by
    rw [L10, show 1 + 3^23*(5 + 32*m) = 470715894136 + 2^5*3^23*m by ring]
    exact arm hp d49.1 d49.2 (by norm_num)
  have L20 := lab_even hp 24 (5 + 32*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(5 + 32*m)) ↔ P (397166535677 + 3^26*m) := by
    rw [L20, show 1 + 3^24*(5 + 32*m) = 1412147682406 + 2^5*3^24*m by ring]
    exact arm hp d50.1 d50.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 21 mod 32` of height 47: 3 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^47*(21 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^46*(21 + 32*m)) ↔ P (1 + 2^48*(21 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^47*21 + 2^52*m := by rw [h]; ring
  have q1 : P (935134639423867 + 2^44*3^4*m) ↔ P (9*(935134639423867 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 935134639423867 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (935134639423867 + 2^44*3^4*m) ↔ P (185344383316 + 3^24*m) := arm hp d51.1 d51.2 (by norm_num)
  have up1 : P (9*(935134639423867 + 2^44*3^4*m) - 1) ↔ P (45038685145723 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q2 : P (210642873090130 + 2^26*3^14*m) ↔ P (9*(210642873090130 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 210642873090130 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (210642873090130 + 2^26*3^14*m) ↔ P (45038685145723 + 3^29*m) := arm hp d53.1 d53.2 (by norm_num)
  have up2 : P (9*(210642873090130 + 2^26*3^14*m) - 1) ↔ P (405348166311500 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have q3 : P (236973232226395 + 2^23*3^16*m) ↔ P (9*(236973232226395 + 2^23*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 236973232226395 23 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (236973232226395 + 2^23*3^16*m) ↔ P (405348166311500 + 3^31*m) := arm hp d55.1 d55.2 (by norm_num)
  have up3 : P (9*(236973232226395 + 2^23*3^16*m) - 1) ↔ P (5004298349525 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d56.1 d56.2 (by norm_num)
  have L10 := lab_even hp 23 (21 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(21 + 32*m)) ↔ P (185344383316 + 3^24*m) := by
    rw [L10, show 1 + 3^23*(21 + 32*m) = 1977006755368 + 2^5*3^23*m by ring]
    exact arm hp d57.1 d57.2 (by norm_num)
  have L20 := lab_even hp 24 (21 + 32*m)
  rw [show 2*24 = 48 by norm_num] at L20
  have L2 : P (1 + 2^48*(21 + 32*m)) ↔ P (5004298349525 + 3^27*m) := by
    rw [L20, show 1 + 3^24*(21 + 32*m) = 5931020266102 + 2^5*3^24*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 47, every physical cofactor.** -/
theorem q303_a47 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^47*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 47 n (by norm_num) h, show 47-1 = 46 by norm_num,
    show 47+1 = 48 by norm_num]
  rcases (show n % 8 = 3 ∨ n % 8 = 7 ∨ n % 16 = 1 ∨ n % 16 = 9 ∨ n % 16 = 13 ∨ n % 32 = 5 ∨ n % 32 = 21 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 9 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls4 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls5 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls6 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 21 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls7 hp i m h below

end CollatzConjecture.ThreeSplit303A47
