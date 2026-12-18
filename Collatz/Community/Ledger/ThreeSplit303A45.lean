import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 45, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `45` as
`X_44(n) ↔ X_46(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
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
below the source on its whole class: the price splits into the constant term `3c ≤ 2^45 r`
(or `9c ≤ 1 + 2^49 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_45_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A45
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `76` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[38] 8349416423803 = 11767897354 ∧ oddc 38 8349416423803 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[32] 31701690483425 = 8578797170816 ∧ oddc 32 31701690483425 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[21] 3761479876699 = 77209174537406 ∧ oddc 21 3761479876699 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[21] 33853318890290 = 35303692061 ∧ oddc 21 33853318890290 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[3] 31381059610 = 11767897354 ∧ oddc 3 31381059610 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[3] 94143178828 = 35303692061 ∧ oddc 3 94143178828 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[38] 41747082117499 = 176518460303 ∧ oddc 38 41747082117499 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[38] 375723739057490 = 14297995284482 ∧ oddc 38 375723739057490 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[39] 27831388078324 = 726413417 ∧ oddc 39 27831388078324 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[39] 250482492704915 = 14297995284482 ∧ oddc 39 250482492704915 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[23] 928760461867 = 726413417 ∧ oddc 23 928760461867 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[38] 75144747814226 = 8578797171005 ∧ oddc 38 75144747814226 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[23] 8358844156802 = 19613162225 ∧ oddc 23 8358844156802 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[26] 30576476107 = 58839486767 ∧ oddc 26 30576476107 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[26] 275188284962 = 19613162225 ∧ oddc 26 275188284962 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[3] 156905298046 = 176518460303 ∧ oddc 3 156905298046 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[3] 470715894136 = 58839486767 ∧ oddc 3 470715894136 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[28] 26748301345291 = 4289398585393 ∧ oddc 28 26748301345291 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[28] 240734712107618 = 52955538092 ∧ oddc 28 240734712107618 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[41] 33397665694363 = 4289398585393 ∧ oddc 41 33397665694363 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[41] 300578991249266 = 52955538095 ∧ oddc 41 300578991249266 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[33] 31701690482932 = 52955538095 ∧ oddc 33 31701690482932 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[31] 5283615080683 = 8578797171005 ∧ oddc 31 5283615080683 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[33] 285315214346387 = 38604587268055 ∧ oddc 33 285315214346387 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[33] 10567230160978 = 115813761804197 ∧ oddc 33 10567230160978 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[33] 95105071448801 = 38604587268055 ∧ oddc 33 95105071448801 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[22] 11284439629915 = 115813761804197 ∧ oddc 22 11284439629915 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[22] 101559956669234 = 158866614272 ∧ oddc 22 101559956669234 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[4] 94143178828 = 52955538092 ∧ oddc 4 94143178828 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[4] 282429536482 = 158866614272 ∧ oddc 4 282429536482 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[42] 81638738362900 = 2397164276 ∧ oddc 42 81638738362900 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[42] 734748645266099 = 64723435444 ∧ oddc 42 734748645266099 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[35] 1913407928587 = 2397164276 ∧ oddc 35 1913407928587 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[31] 47552535726146 = 8578797170995 ∧ oddc 31 47552535726146 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[35] 17220671357282 = 7191492821 ∧ oddc 35 17220671357282 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[26] 33634123732 = 194170306331 ∧ oddc 26 33634123732 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[26] 302707113587 = 7191492821 ∧ oddc 26 302707113587 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[4] 345191655700 = 64723435444 ∧ oddc 4 345191655700 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[4] 1035574967098 = 194170306331 ∧ oddc 4 1035574967098 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[38] 1082331756811 = 13729213579 ∧ oddc 38 1082331756811 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[38] 9740985811298 = 508489391 ∧ oddc 38 9740985811298 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[26] 577895397931 = 169496464 ∧ oddc 26 577895397931 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[26] 5201058581378 = 508489391 ∧ oddc 26 5201058581378 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[38] 9740985827572 = 169496464 ∧ oddc 38 9740985827572 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[36] 2087354105947 = 8578797170995 ∧ oddc 36 2087354105947 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[38] 87668872448147 = 370688766641 ∧ oddc 38 87668872448147 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[36] 21917218112020 = 13729213583 ∧ oddc 36 21917218112020 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[36] 197254963008179 = 370688766641 ∧ oddc 36 197254963008179 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[44] 69269232550132 = 13729213583 ∧ oddc 44 69269232550132 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[44] 623423092951187 = 30025790097248 ∧ oddc 44 623423092951187 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[14] 24993270586459 = 30025790097248 ∧ oddc 14 24993270586459 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[14] 224939435278130 = 1112066299898 ∧ oddc 14 224939435278130 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[4] 219667417264 = 13729213579 ∧ oddc 4 219667417264 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[4] 659002251790 = 1112066299898 ∧ oddc 4 659002251790 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[36] 7827577895179 = 132388845227 ∧ oddc 36 7827577895179 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[36] 18786186953522 = 3922632452 ∧ oddc 36 18786186953522 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[36] 70448201056610 = 44129615066 ∧ oddc 36 70448201056610 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[33] 978447236914 = 397166535677 ∧ oddc 33 978447236914 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[33] 8806025132225 = 44129615066 ∧ oddc 33 8806025132225 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[5] 470715894136 = 132388845227 ∧ oddc 5 470715894136 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[5] 1412147682406 = 397166535677 ∧ oddc 5 1412147682406 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[38] 7189775251723 = 91201204489 ∧ oddc 38 7189775251723 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[38] 64707977265506 = 10133467163 ∧ oddc 38 64707977265506 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[29] 3412334737963 = 10133467166 ∧ oddc 29 3412334737963 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[29] 30711012641666 = 10133467163 ∧ oddc 29 30711012641666 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d69 : shortcutStep^[45] 306763744149748 = 10133467166 ∧ oddc 45 306763744149748 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[32] 10567230161140 = 3922632452 ∧ oddc 32 10567230161140 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d70 : shortcutStep^[45] 2760873697347731 = 22161892690762 ∧ oddc 45 2760873697347731 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d71 : shortcutStep^[26] 103649667711058 = 22161892690762 ∧ oddc 26 103649667711058 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d72 : shortcutStep^[26] 932847009399521 = 199457034216851 ∧ oddc 26 932847009399521 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d73 : shortcutStep^[23] 116605876174939 = 199457034216851 ∧ oddc 23 116605876174939 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d74 : shortcutStep^[23] 1049452885574450 = 2462432521196 ∧ oddc 23 1049452885574450 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d75 : shortcutStep^[5] 972812847880 = 91201204489 ∧ oddc 5 972812847880 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d76 : shortcutStep^[5] 2918438543638 = 2462432521196 ∧ oddc 5 2918438543638 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[32] 95105071450259 = 8578797170816 ∧ oddc 32 95105071450259 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[32] 3522410053714 = 77209174537406 ∧ oddc 32 3522410053714 = 23 := by decide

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

/-- The class `n = 1 mod 8` of height 45: 6 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^45*(1 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(1 + 8*m)) ↔ P (1 + 2^46*(1 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^45*1 + 2^48*m := by rw [h]; ring
  have q1 : P (8349416423803 + 2^38*3^5*m) ↔ P (9*(8349416423803 + 2^38*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 8349416423803 38 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (8349416423803 + 2^38*3^5*m) ↔ P (11767897354 + 3^23*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(8349416423803 + 2^38*3^5*m) - 1) ↔ P (8578797171005 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (5283615080683 + 2^31*3^9*m) ↔ P (9*(5283615080683 + 2^31*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 5283615080683 31 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (5283615080683 + 2^31*3^9*m) ↔ P (8578797171005 + 3^29*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(5283615080683 + 2^31*3^9*m) - 1) ↔ P (8578797170995 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (2087354105947 + 2^36*3^5*m) ↔ P (9*(2087354105947 + 2^36*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2087354105947 36 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (2087354105947 + 2^36*3^5*m) ↔ P (8578797170995 + 3^29*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(2087354105947 + 2^36*3^5*m) - 1) ↔ P (3922632452 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (10567230161140 + 2^32*3^9*m) ↔ P (9*(10567230161140 + 2^32*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10567230161140 32 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (10567230161140 + 2^32*3^9*m) ↔ P (3922632452 + 3^22*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(10567230161140 + 2^32*3^9*m) - 1) ↔ P (8578797170816 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (3522410053714 + 2^32*3^8*m) ↔ P (9*(3522410053714 + 2^32*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3522410053714 32 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (3522410053714 + 2^32*3^8*m) ↔ P (77209174537406 + 3^31*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(3522410053714 + 2^32*3^8*m) - 1) ↔ P (8578797170816 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q6 : P (3761479876699 + 2^21*3^15*m) ↔ P (9*(3761479876699 + 2^21*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3761479876699 21 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (3761479876699 + 2^21*3^15*m) ↔ P (77209174537406 + 3^31*m) := arm hp d11.1 d11.2 (by norm_num)
  have up6 : P (9*(3761479876699 + 2^21*3^15*m) - 1) ↔ P (35303692061 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have L10 := lab_even hp 22 (1 + 8*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(1 + 8*m)) ↔ P (11767897354 + 3^23*m) := by
    rw [L10, show 1 + 3^22*(1 + 8*m) = 31381059610 + 2^3*3^22*m by ring]
    exact arm hp d13.1 d13.2 (by norm_num)
  have L20 := lab_even hp 23 (1 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(1 + 8*m)) ↔ P (35303692061 + 3^24*m) := by
    rw [L20, show 1 + 3^23*(1 + 8*m) = 94143178828 + 2^3*3^23*m by ring]
    exact arm hp d14.1 d14.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5)).trans
    ((lo6.symm.trans (q6.trans up6)))))))).trans L2.symm)

/-- The class `n = 5 mod 8` of height 45: 4 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^45*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(5 + 8*m)) ↔ P (1 + 2^46*(5 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^45*5 + 2^48*m := by rw [h]; ring
  have q1 : P (41747082117499 + 2^38*3^5*m) ↔ P (9*(41747082117499 + 2^38*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 41747082117499 38 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (41747082117499 + 2^38*3^5*m) ↔ P (176518460303 + 3^24*m) := arm hp d15.1 d15.2 (by norm_num)
  have up1 : P (9*(41747082117499 + 2^38*3^5*m) - 1) ↔ P (14297995284482 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q2 : P (27831388078324 + 2^39*3^4*m) ↔ P (9*(27831388078324 + 2^39*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 27831388078324 39 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (27831388078324 + 2^39*3^4*m) ↔ P (726413417 + 3^19*m) := arm hp d17.1 d17.2 (by norm_num)
  have up2 : P (9*(27831388078324 + 2^39*3^4*m) - 1) ↔ P (14297995284482 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q3 : P (928760461867 + 2^23*3^11*m) ↔ P (9*(928760461867 + 2^23*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 928760461867 23 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (928760461867 + 2^23*3^11*m) ↔ P (726413417 + 3^19*m) := arm hp d19.1 d19.2 (by norm_num)
  have up3 : P (9*(928760461867 + 2^23*3^11*m) - 1) ↔ P (19613162225 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q4 : P (30576476107 + 2^26*3^6*m) ↔ P (9*(30576476107 + 2^26*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 30576476107 26 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (30576476107 + 2^26*3^6*m) ↔ P (58839486767 + 3^23*m) := arm hp d21.1 d21.2 (by norm_num)
  have up4 : P (9*(30576476107 + 2^26*3^6*m) - 1) ↔ P (19613162225 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have L10 := lab_even hp 22 (5 + 8*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(5 + 8*m)) ↔ P (176518460303 + 3^24*m) := by
    rw [L10, show 1 + 3^22*(5 + 8*m) = 156905298046 + 2^3*3^22*m by ring]
    exact arm hp d23.1 d23.2 (by norm_num)
  have L20 := lab_even hp 23 (5 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(5 + 8*m)) ↔ P (58839486767 + 3^23*m) := by
    rw [L20, show 1 + 3^23*(5 + 8*m) = 470715894136 + 2^3*3^23*m by ring]
    exact arm hp d24.1 d24.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)))))).trans L2.symm)

/-- The class `n = 3 mod 16` of height 45: 5 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^45*(3 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(3 + 16*m)) ↔ P (1 + 2^46*(3 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^45*3 + 2^49*m := by rw [h]; ring
  have q1 : P (26748301345291 + 2^28*3^12*m) ↔ P (9*(26748301345291 + 2^28*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 26748301345291 28 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (26748301345291 + 2^28*3^12*m) ↔ P (4289398585393 + 3^28*m) := arm hp d25.1 d25.2 (by norm_num)
  have up1 : P (9*(26748301345291 + 2^28*3^12*m) - 1) ↔ P (52955538092 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q2 : P (33397665694363 + 2^41*3^4*m) ↔ P (9*(33397665694363 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33397665694363 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (33397665694363 + 2^41*3^4*m) ↔ P (4289398585393 + 3^28*m) := arm hp d27.1 d27.2 (by norm_num)
  have up2 : P (9*(33397665694363 + 2^41*3^4*m) - 1) ↔ P (52955538095 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q3 : P (31701690482932 + 2^33*3^9*m) ↔ P (9*(31701690482932 + 2^33*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31701690482932 33 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (31701690482932 + 2^33*3^9*m) ↔ P (52955538095 + 3^24*m) := arm hp d29.1 d29.2 (by norm_num)
  have up3 : P (9*(31701690482932 + 2^33*3^9*m) - 1) ↔ P (38604587268055 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q4 : P (10567230160978 + 2^33*3^8*m) ↔ P (9*(10567230160978 + 2^33*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10567230160978 33 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (10567230160978 + 2^33*3^8*m) ↔ P (115813761804197 + 3^31*m) := arm hp d31.1 d31.2 (by norm_num)
  have up4 : P (9*(10567230160978 + 2^33*3^8*m) - 1) ↔ P (38604587268055 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q5 : P (11284439629915 + 2^22*3^15*m) ↔ P (9*(11284439629915 + 2^22*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 11284439629915 22 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (11284439629915 + 2^22*3^15*m) ↔ P (115813761804197 + 3^31*m) := arm hp d33.1 d33.2 (by norm_num)
  have up5 : P (9*(11284439629915 + 2^22*3^15*m) - 1) ↔ P (158866614272 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have L10 := lab_even hp 22 (3 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(3 + 16*m)) ↔ P (52955538092 + 3^24*m) := by
    rw [L10, show 1 + 3^22*(3 + 16*m) = 94143178828 + 2^4*3^22*m by ring]
    exact arm hp d35.1 d35.2 (by norm_num)
  have L20 := lab_even hp 23 (3 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(3 + 16*m)) ↔ P (158866614272 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(3 + 16*m) = 282429536482 + 2^4*3^23*m by ring]
    exact arm hp d36.1 d36.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The class `n = 11 mod 16` of height 45: 3 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^45*(11 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(11 + 16*m)) ↔ P (1 + 2^46*(11 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^45*11 + 2^49*m := by rw [h]; ring
  have q1 : P (81638738362900 + 2^42*3^3*m) ↔ P (9*(81638738362900 + 2^42*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 81638738362900 42 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (81638738362900 + 2^42*3^3*m) ↔ P (2397164276 + 3^20*m) := arm hp d37.1 d37.2 (by norm_num)
  have up1 : P (9*(81638738362900 + 2^42*3^3*m) - 1) ↔ P (64723435444 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d38.1 d38.2 (by norm_num)
  have q2 : P (1913407928587 + 2^35*3^4*m) ↔ P (9*(1913407928587 + 2^35*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1913407928587 35 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1913407928587 + 2^35*3^4*m) ↔ P (2397164276 + 3^20*m) := arm hp d39.1 d39.2 (by norm_num)
  have up2 : P (9*(1913407928587 + 2^35*3^4*m) - 1) ↔ P (7191492821 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q3 : P (33634123732 + 2^26*3^6*m) ↔ P (9*(33634123732 + 2^26*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33634123732 26 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (33634123732 + 2^26*3^6*m) ↔ P (194170306331 + 3^24*m) := arm hp d41.1 d41.2 (by norm_num)
  have up3 : P (9*(33634123732 + 2^26*3^6*m) - 1) ↔ P (7191492821 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have L10 := lab_even hp 22 (11 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(11 + 16*m)) ↔ P (64723435444 + 3^23*m) := by
    rw [L10, show 1 + 3^22*(11 + 16*m) = 345191655700 + 2^4*3^22*m by ring]
    exact arm hp d43.1 d43.2 (by norm_num)
  have L20 := lab_even hp 23 (11 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(11 + 16*m)) ↔ P (194170306331 + 3^24*m) := by
    rw [L20, show 1 + 3^23*(11 + 16*m) = 1035574967098 + 2^4*3^23*m by ring]
    exact arm hp d44.1 d44.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 7 mod 16` of height 45: 6 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^45*(7 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(7 + 16*m)) ↔ P (1 + 2^46*(7 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^45*7 + 2^49*m := by rw [h]; ring
  have q1 : P (1082331756811 + 2^38*3^2*m) ↔ P (9*(1082331756811 + 2^38*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1082331756811 38 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1082331756811 + 2^38*3^2*m) ↔ P (13729213579 + 3^22*m) := arm hp d45.1 d45.2 (by norm_num)
  have up1 : P (9*(1082331756811 + 2^38*3^2*m) - 1) ↔ P (508489391 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q2 : P (577895397931 + 2^26*3^9*m) ↔ P (9*(577895397931 + 2^26*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 577895397931 26 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (577895397931 + 2^26*3^9*m) ↔ P (169496464 + 3^18*m) := arm hp d47.1 d47.2 (by norm_num)
  have up2 : P (9*(577895397931 + 2^26*3^9*m) - 1) ↔ P (508489391 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q3 : P (9740985827572 + 2^38*3^4*m) ↔ P (9*(9740985827572 + 2^38*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 9740985827572 38 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (9740985827572 + 2^38*3^4*m) ↔ P (169496464 + 3^18*m) := arm hp d49.1 d49.2 (by norm_num)
  have up3 : P (9*(9740985827572 + 2^38*3^4*m) - 1) ↔ P (370688766641 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q4 : P (21917218112020 + 2^36*3^6*m) ↔ P (9*(21917218112020 + 2^36*3^6*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 21917218112020 36 6 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (21917218112020 + 2^36*3^6*m) ↔ P (13729213583 + 3^22*m) := arm hp d51.1 d51.2 (by norm_num)
  have up4 : P (9*(21917218112020 + 2^36*3^6*m) - 1) ↔ P (370688766641 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q5 : P (69269232550132 + 2^44*3^2*m) ↔ P (9*(69269232550132 + 2^44*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 69269232550132 44 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (69269232550132 + 2^44*3^2*m) ↔ P (13729213583 + 3^22*m) := arm hp d53.1 d53.2 (by norm_num)
  have up5 : P (9*(69269232550132 + 2^44*3^2*m) - 1) ↔ P (30025790097248 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have q6 : P (24993270586459 + 2^14*3^20*m) ↔ P (9*(24993270586459 + 2^14*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 24993270586459 14 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (24993270586459 + 2^14*3^20*m) ↔ P (30025790097248 + 3^29*m) := arm hp d55.1 d55.2 (by norm_num)
  have up6 : P (9*(24993270586459 + 2^14*3^20*m) - 1) ↔ P (1112066299898 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d56.1 d56.2 (by norm_num)
  have L10 := lab_even hp 22 (7 + 16*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(7 + 16*m)) ↔ P (13729213579 + 3^22*m) := by
    rw [L10, show 1 + 3^22*(7 + 16*m) = 219667417264 + 2^4*3^22*m by ring]
    exact arm hp d57.1 d57.2 (by norm_num)
  have L20 := lab_even hp 23 (7 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(7 + 16*m)) ↔ P (1112066299898 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(7 + 16*m) = 659002251790 + 2^4*3^23*m by ring]
    exact arm hp d58.1 d58.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((lo6.symm.trans (q6.trans up6)))))))).trans L2.symm)

/-- The class `n = 15 mod 32` of height 45: 2 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^45*(15 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(15 + 32*m)) ↔ P (1 + 2^46*(15 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^45*15 + 2^50*m := by rw [h]; ring
  have q1 : P (7827577895179 + 2^36*3^5*m) ↔ P (9*(7827577895179 + 2^36*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7827577895179 36 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7827577895179 + 2^36*3^5*m) ↔ P (132388845227 + 3^24*m) := arm hp d59.1 d59.2 (by norm_num)
  have up1 : P (9*(7827577895179 + 2^36*3^5*m) - 1) ↔ P (44129615066 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d60.1 d60.2 (by norm_num)
  have q2 : P (978447236914 + 2^33*3^5*m) ↔ P (9*(978447236914 + 2^33*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 978447236914 33 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (978447236914 + 2^33*3^5*m) ↔ P (397166535677 + 3^25*m) := arm hp d61.1 d61.2 (by norm_num)
  have up2 : P (9*(978447236914 + 2^33*3^5*m) - 1) ↔ P (44129615066 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d62.1 d62.2 (by norm_num)
  have L10 := lab_even hp 22 (15 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(15 + 32*m)) ↔ P (132388845227 + 3^24*m) := by
    rw [L10, show 1 + 3^22*(15 + 32*m) = 470715894136 + 2^5*3^22*m by ring]
    exact arm hp d63.1 d63.2 (by norm_num)
  have L20 := lab_even hp 23 (15 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(15 + 32*m)) ↔ P (397166535677 + 3^25*m) := by
    rw [L20, show 1 + 3^23*(15 + 32*m) = 1412147682406 + 2^5*3^23*m by ring]
    exact arm hp d64.1 d64.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 31 mod 32` of height 45: 5 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^45*(31 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^44*(31 + 32*m)) ↔ P (1 + 2^46*(31 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^45*31 + 2^50*m := by rw [h]; ring
  have q1 : P (7189775251723 + 2^38*3^3*m) ↔ P (9*(7189775251723 + 2^38*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7189775251723 38 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7189775251723 + 2^38*3^3*m) ↔ P (91201204489 + 3^23*m) := arm hp d65.1 d65.2 (by norm_num)
  have up1 : P (9*(7189775251723 + 2^38*3^3*m) - 1) ↔ P (10133467163 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d66.1 d66.2 (by norm_num)
  have q2 : P (3412334737963 + 2^29*3^8*m) ↔ P (9*(3412334737963 + 2^29*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 3412334737963 29 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (3412334737963 + 2^29*3^8*m) ↔ P (10133467166 + 3^21*m) := arm hp d67.1 d67.2 (by norm_num)
  have up2 : P (9*(3412334737963 + 2^29*3^8*m) - 1) ↔ P (10133467163 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d68.1 d68.2 (by norm_num)
  have q3 : P (306763744149748 + 2^45*3^2*m) ↔ P (9*(306763744149748 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 306763744149748 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (306763744149748 + 2^45*3^2*m) ↔ P (10133467166 + 3^21*m) := arm hp d69.1 d69.2 (by norm_num)
  have up3 : P (9*(306763744149748 + 2^45*3^2*m) - 1) ↔ P (22161892690762 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d70.1 d70.2 (by norm_num)
  have q4 : P (103649667711058 + 2^26*3^13*m) ↔ P (9*(103649667711058 + 2^26*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 103649667711058 26 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (103649667711058 + 2^26*3^13*m) ↔ P (22161892690762 + 3^28*m) := arm hp d71.1 d71.2 (by norm_num)
  have up4 : P (9*(103649667711058 + 2^26*3^13*m) - 1) ↔ P (199457034216851 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d72.1 d72.2 (by norm_num)
  have q5 : P (116605876174939 + 2^23*3^15*m) ↔ P (9*(116605876174939 + 2^23*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 116605876174939 23 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (116605876174939 + 2^23*3^15*m) ↔ P (199457034216851 + 3^30*m) := arm hp d73.1 d73.2 (by norm_num)
  have up5 : P (9*(116605876174939 + 2^23*3^15*m) - 1) ↔ P (2462432521196 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d74.1 d74.2 (by norm_num)
  have L10 := lab_even hp 22 (31 + 32*m)
  rw [show 2*22 = 44 by norm_num] at L10
  have L1 : P (1 + 2^44*(31 + 32*m)) ↔ P (91201204489 + 3^23*m) := by
    rw [L10, show 1 + 3^22*(31 + 32*m) = 972812847880 + 2^5*3^22*m by ring]
    exact arm hp d75.1 d75.2 (by norm_num)
  have L20 := lab_even hp 23 (31 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L20
  have L2 : P (1 + 2^46*(31 + 32*m)) ↔ P (2462432521196 + 3^26*m) := by
    rw [L20, show 1 + 3^23*(31 + 32*m) = 2918438543638 + 2^5*3^23*m by ring]
    exact arm hp d76.1 d76.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 45, every physical cofactor.** -/
theorem q303_a45 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^45*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 45 n (by norm_num) h, show 45-1 = 44 by norm_num,
    show 45+1 = 46 by norm_num]
  rcases (show n % 8 = 1 ∨ n % 8 = 5 ∨ n % 16 = 3 ∨ n % 16 = 11 ∨ n % 16 = 7 ∨ n % 32 = 15 ∨ n % 32 = 31 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls4 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls5 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls6 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 31 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls7 hp i m h below

end CollatzConjecture.ThreeSplit303A45
