import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 48, by a cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `48` as
`X_47(n) ↔ X_49(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
cofactor `n` exists at this height (computed, exhausted: wmid, note n-63f5822c4a), so the odd
cofactors are SPLIT into the 5 dyadic classes `n = r mod 2^t` below, which partition them.
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label
orbit `t` steps late: writing `n = r + 2^t m`, a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps r) + 2^(mu+t) 3^eps m` and `affine_run` (`arm`, `up`) sends its two arms to
`w + 3^D m`; the labels normalise the same way (`lab_even`, `lab_odd`, then `arm`), which is why
the `decide` runs here are on centres of size about `2^G r`. Two parents compose when their
normal forms agree, so each class is one `Iff.trans` composition, and the class variable `m`
needs no parity: `arm` is pure `affine_run`.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into the constant term `3c ≤ 2^48 r`
(or `9c ≤ 1 + 2^52 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_303_48_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A48
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `68` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[20] 33853318889563 = 463255047214235 ∧ oddc 20 33853318889563 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[18] 2056589122537538 = 463255047213439 ∧ oddc 18 2056589122537538 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[45] 237494511599851 = 463255047213439 ∧ oddc 45 237494511599851 = 29 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[45] 2137450604398658 = 5719198113746 ∧ oddc 45 2137450604398658 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[2] 847288609445 = 635466457084 ∧ oddc 2 847288609445 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[2] 2541865828331 = 5719198113746 ∧ oddc 2 2541865828331 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[41] 66795331387924 = 3922632452 ∧ oddc 41 66795331387924 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[41] 601157982491315 = 317733228544 ∧ oddc 41 601157982491315 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[46] 79164837200116 = 3922632452 ∧ oddc 46 79164837200116 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[46] 712483534801043 = 77209174535744 ∧ oddc 46 712483534801043 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[27] 26748301344850 = 77209174535744 ∧ oddc 27 26748301344850 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[20] 304679870006066 = 635466457084 ∧ oddc 20 304679870006066 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[27] 240734712103649 = 2859599056879 ∧ oddc 27 240734712103649 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[46] 79164837200107 = 694882570821596 ∧ oddc 46 79164837200107 = 31 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[46] 712483534800962 = 2859599056879 ∧ oddc 46 712483534800962 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[24] 30091839012955 = 694882570821596 ∧ oddc 24 30091839012955 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[24] 270826551116594 = 2859599056880 ∧ oddc 24 270826551116594 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[29] 35664401793115 = 694882570821263 ∧ oddc 29 35664401793115 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[29] 320979616138034 = 2859599056880 ∧ oddc 29 320979616138034 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[24] 90275517038827 = 77209174535699 ∧ oddc 24 90275517038827 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[24] 812479653349442 = 694882570821263 ∧ oddc 24 812479653349442 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[32] 31701690482770 = 694882570821353 ∧ oddc 32 31701690482770 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[31] 31701690482770 = 463255047214235 ∧ oddc 31 31701690482770 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[32] 285315214344929 = 77209174535699 ∧ oddc 32 285315214344929 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[21] 33853318889563 = 694882570821353 ∧ oddc 21 33853318889563 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[21] 304679870006066 = 317733228542 ∧ oddc 21 304679870006066 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[3] 282429536483 = 317733228544 ∧ oddc 3 282429536483 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[3] 847288609445 = 317733228542 ∧ oddc 3 847288609445 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[25] 451377585193204 = 2382999214063 ∧ oddc 25 451377585193204 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[25] 4062398266738835 = 64340978779613 ∧ oddc 25 4062398266738835 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[44] 445302209249515 = 579068809016519 ∧ oddc 44 445302209249515 = 28 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[44] 4007719883245634 = 64340978779613 ∧ oddc 44 4007719883245634 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[22] 169266594447451 = 579068809016519 ∧ oddc 22 169266594447451 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[31] 285315214344929 = 51472783023799 ∧ oddc 31 285315214344929 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[22] 1523399350027058 = 2382999214060 ∧ oddc 22 1523399350027058 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[4] 1412147682407 = 2382999214063 ∧ oddc 4 1412147682407 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[4] 4236443047217 = 2382999214060 ∧ oddc 4 4236443047217 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[43] 868339308036628 = 38245666400 ∧ oddc 43 868339308036628 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[43] 7815053772329651 = 9293696934835 ∧ oddc 43 7815053772329651 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[45] 385928581350763 = 114736999196 ∧ oddc 45 385928581350763 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[45] 3473357232156866 = 38245666400 ∧ oddc 45 3473357232156866 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[37] 1098991936733428 = 114736999196 ∧ oddc 37 1098991936733428 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[37] 9890927430600851 = 250929817240412 ∧ oddc 37 9890927430600851 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[18] 371328591568978 = 250929817240412 ∧ oddc 18 371328591568978 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[34] 253613523862171 = 51472783023799 ∧ oddc 34 253613523862171 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[18] 3341957324120801 = 250929817240409 ∧ oddc 18 3341957324120801 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[18] 1113985774706932 = 27881090804492 ∧ oddc 18 1113985774706932 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[18] 10025871972362387 = 250929817240409 ∧ oddc 18 10025871972362387 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[5] 3671583974255 = 9293696934835 ∧ oddc 5 3671583974255 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[5] 11014751922761 = 27881090804492 ∧ oddc 5 11014751922761 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[23] 327248749264987 = 1679299546147460 ∧ oddc 23 327248749264987 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[23] 2945238743384882 = 62196279486947 ∧ oddc 23 2945238743384882 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[26] 290887777124434 = 559766515382495 ∧ oddc 26 290887777124434 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[26] 2617989994119905 = 1679299546147460 ∧ oddc 26 2617989994119905 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[44] 1291376406823291 = 85317255812 ∧ oddc 44 1291376406823291 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[34] 2282521714759538 = 211822152362 ∧ oddc 34 2282521714759538 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[44] 11622387661409618 = 559766515382495 ∧ oddc 44 11622387661409618 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[29] 2327102216995060 = 85317255812 ∧ oddc 29 2327102216995060 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[29] 20943919952955539 = 62196279486932 ∧ oddc 29 20943919952955539 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[8] 196570957390795 = 62196279486932 ∧ oddc 8 196570957390795 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[8] 1769138616517154 = 186588838460794 ∧ oddc 8 1769138616517154 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[18] 2485045189730548 = 20732093162311 ∧ oddc 18 2485045189730548 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[18] 22365406707574931 = 186588838460794 ∧ oddc 18 22365406707574931 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[5] 8190456557951 = 62196279486947 ∧ oddc 5 8190456557951 = 5 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[5] 24571369673849 = 20732093162311 ∧ oddc 5 24571369673849 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[26] 240734712103156 = 211822152362 ∧ oddc 26 240734712103156 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[26] 2166612408928403 = 51472783023716 ∧ oddc 26 2166612408928403 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[18] 228509902504171 = 51472783023716 ∧ oddc 18 228509902504171 = 10 := by decide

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

/-- The class `n = 3 mod 4` of height 48: 6 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^48*(3 + 4*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^47*(3 + 4*m)) ↔ P (1 + 2^49*(3 + 4*m)) := by
  have hsrc : 272 + 432*i = 2^48*3 + 2^50*m := by rw [h]; ring
  have q1 : P (33853318889563 + 2^20*3^16*m) ↔ P (9*(33853318889563 + 2^20*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33853318889563 20 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (33853318889563 + 2^20*3^16*m) ↔ P (463255047214235 + 3^31*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(33853318889563 + 2^20*3^16*m) - 1) ↔ P (635466457084 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (31701690482770 + 2^31*3^9*m) ↔ P (9*(31701690482770 + 2^31*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31701690482770 31 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (31701690482770 + 2^31*3^9*m) ↔ P (463255047214235 + 3^31*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(31701690482770 + 2^31*3^9*m) - 1) ↔ P (51472783023799 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (253613523862171 + 2^34*3^9*m) ↔ P (9*(253613523862171 + 2^34*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 253613523862171 34 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (253613523862171 + 2^34*3^9*m) ↔ P (51472783023799 + 3^29*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(253613523862171 + 2^34*3^9*m) - 1) ↔ P (211822152362 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (240734712103156 + 2^26*3^14*m) ↔ P (9*(240734712103156 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 240734712103156 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (240734712103156 + 2^26*3^14*m) ↔ P (211822152362 + 3^24*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(240734712103156 + 2^26*3^14*m) - 1) ↔ P (51472783023716 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (228509902504171 + 2^18*3^19*m) ↔ P (9*(228509902504171 + 2^18*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 228509902504171 18 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (228509902504171 + 2^18*3^19*m) ↔ P (51472783023716 + 3^29*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(228509902504171 + 2^18*3^19*m) - 1) ↔ P (463255047213439 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q6 : P (237494511599851 + 2^45*3^2*m) ↔ P (9*(237494511599851 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 237494511599851 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (237494511599851 + 2^45*3^2*m) ↔ P (463255047213439 + 3^31*m) := arm hp d11.1 d11.2 (by norm_num)
  have up6 : P (9*(237494511599851 + 2^45*3^2*m) - 1) ↔ P (5719198113746 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have L10 := lab_odd hp 23 (3 + 4*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(3 + 4*m)) ↔ P (635466457084 + 3^25*m) := by
    rw [L10, show 2 + 3^24*(3 + 4*m) = 847288609445 + 2^2*3^24*m by ring]
    exact arm hp d13.1 d13.2 (by norm_num)
  have L20 := lab_odd hp 24 (3 + 4*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(3 + 4*m)) ↔ P (5719198113746 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(3 + 4*m) = 2541865828331 + 2^2*3^25*m by ring]
    exact arm hp d14.1 d14.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((lo6.symm.trans (q6.trans up6)))))))).trans L2.symm)

/-- The class `n = 1 mod 8` of height 48: 9 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^48*(1 + 8*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^47*(1 + 8*m)) ↔ P (1 + 2^49*(1 + 8*m)) := by
  have hsrc : 272 + 432*i = 2^48*1 + 2^51*m := by rw [h]; ring
  have q1 : P (66795331387924 + 2^41*3^5*m) ↔ P (9*(66795331387924 + 2^41*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 66795331387924 41 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (66795331387924 + 2^41*3^5*m) ↔ P (3922632452 + 3^22*m) := arm hp d15.1 d15.2 (by norm_num)
  have up1 : P (9*(66795331387924 + 2^41*3^5*m) - 1) ↔ P (317733228544 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q2 : P (79164837200116 + 2^46*3^2*m) ↔ P (9*(79164837200116 + 2^46*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 79164837200116 46 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (79164837200116 + 2^46*3^2*m) ↔ P (3922632452 + 3^22*m) := arm hp d17.1 d17.2 (by norm_num)
  have up2 : P (9*(79164837200116 + 2^46*3^2*m) - 1) ↔ P (77209174535744 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q3 : P (26748301344850 + 2^27*3^13*m) ↔ P (9*(26748301344850 + 2^27*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 26748301344850 27 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (26748301344850 + 2^27*3^13*m) ↔ P (77209174535744 + 3^31*m) := arm hp d19.1 d19.2 (by norm_num)
  have up3 : P (9*(26748301344850 + 2^27*3^13*m) - 1) ↔ P (2859599056879 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q4 : P (79164837200107 + 2^46*3^2*m) ↔ P (9*(79164837200107 + 2^46*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 79164837200107 46 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (79164837200107 + 2^46*3^2*m) ↔ P (694882570821596 + 3^33*m) := arm hp d21.1 d21.2 (by norm_num)
  have up4 : P (9*(79164837200107 + 2^46*3^2*m) - 1) ↔ P (2859599056879 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q5 : P (30091839012955 + 2^24*3^15*m) ↔ P (9*(30091839012955 + 2^24*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 30091839012955 24 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (30091839012955 + 2^24*3^15*m) ↔ P (694882570821596 + 3^33*m) := arm hp d23.1 d23.2 (by norm_num)
  have up5 : P (9*(30091839012955 + 2^24*3^15*m) - 1) ↔ P (2859599056880 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have q6 : P (35664401793115 + 2^29*3^12*m) ↔ P (9*(35664401793115 + 2^29*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 35664401793115 29 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (35664401793115 + 2^29*3^12*m) ↔ P (694882570821263 + 3^33*m) := arm hp d25.1 d25.2 (by norm_num)
  have up6 : P (9*(35664401793115 + 2^29*3^12*m) - 1) ↔ P (2859599056880 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q7 : P (90275517038827 + 2^24*3^16*m) ↔ P (9*(90275517038827 + 2^24*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 90275517038827 24 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo7 : P (90275517038827 + 2^24*3^16*m) ↔ P (77209174535699 + 3^31*m) := arm hp d27.1 d27.2 (by norm_num)
  have up7 : P (9*(90275517038827 + 2^24*3^16*m) - 1) ↔ P (694882570821263 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q8 : P (31701690482770 + 2^32*3^10*m) ↔ P (9*(31701690482770 + 2^32*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31701690482770 32 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo8 : P (31701690482770 + 2^32*3^10*m) ↔ P (694882570821353 + 3^33*m) := arm hp d29.1 d29.2 (by norm_num)
  have up8 : P (9*(31701690482770 + 2^32*3^10*m) - 1) ↔ P (77209174535699 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q9 : P (33853318889563 + 2^21*3^17*m) ↔ P (9*(33853318889563 + 2^21*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33853318889563 21 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo9 : P (33853318889563 + 2^21*3^17*m) ↔ P (694882570821353 + 3^33*m) := arm hp d31.1 d31.2 (by norm_num)
  have up9 : P (9*(33853318889563 + 2^21*3^17*m) - 1) ↔ P (317733228542 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have L10 := lab_odd hp 23 (1 + 8*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(1 + 8*m)) ↔ P (317733228544 + 3^26*m) := by
    rw [L10, show 2 + 3^24*(1 + 8*m) = 282429536483 + 2^3*3^24*m by ring]
    exact arm hp d33.1 d33.2 (by norm_num)
  have L20 := lab_odd hp 24 (1 + 8*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(1 + 8*m)) ↔ P (317733228542 + 3^26*m) := by
    rw [L20, show 2 + 3^25*(1 + 8*m) = 847288609445 + 2^3*3^25*m by ring]
    exact arm hp d34.1 d34.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)).trans
    ((up7.symm.trans (q7.symm.trans lo7)).trans
    ((up8.symm.trans (q8.symm.trans lo8)).trans
    ((lo9.symm.trans (q9.trans up9))))))))))).trans L2.symm)

/-- The class `n = 5 mod 16` of height 48: 3 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^48*(5 + 16*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^47*(5 + 16*m)) ↔ P (1 + 2^49*(5 + 16*m)) := by
  have hsrc : 272 + 432*i = 2^48*5 + 2^52*m := by rw [h]; ring
  have q1 : P (451377585193204 + 2^25*3^16*m) ↔ P (9*(451377585193204 + 2^25*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 451377585193204 25 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (451377585193204 + 2^25*3^16*m) ↔ P (2382999214063 + 3^27*m) := arm hp d35.1 d35.2 (by norm_num)
  have up1 : P (9*(451377585193204 + 2^25*3^16*m) - 1) ↔ P (64340978779613 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have q2 : P (445302209249515 + 2^44*3^4*m) ↔ P (9*(445302209249515 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 445302209249515 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (445302209249515 + 2^44*3^4*m) ↔ P (579068809016519 + 3^32*m) := arm hp d37.1 d37.2 (by norm_num)
  have up2 : P (9*(445302209249515 + 2^44*3^4*m) - 1) ↔ P (64340978779613 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d38.1 d38.2 (by norm_num)
  have q3 : P (169266594447451 + 2^22*3^17*m) ↔ P (9*(169266594447451 + 2^22*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 169266594447451 22 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (169266594447451 + 2^22*3^17*m) ↔ P (579068809016519 + 3^32*m) := arm hp d39.1 d39.2 (by norm_num)
  have up3 : P (9*(169266594447451 + 2^22*3^17*m) - 1) ↔ P (2382999214060 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have L10 := lab_odd hp 23 (5 + 16*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(5 + 16*m)) ↔ P (2382999214063 + 3^27*m) := by
    rw [L10, show 2 + 3^24*(5 + 16*m) = 1412147682407 + 2^4*3^24*m by ring]
    exact arm hp d41.1 d41.2 (by norm_num)
  have L20 := lab_odd hp 24 (5 + 16*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(5 + 16*m)) ↔ P (2382999214060 + 3^27*m) := by
    rw [L20, show 2 + 3^25*(5 + 16*m) = 4236443047217 + 2^4*3^25*m by ring]
    exact arm hp d42.1 d42.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 13 mod 32` of height 48: 5 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^48*(13 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^47*(13 + 32*m)) ↔ P (1 + 2^49*(13 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^48*13 + 2^53*m := by rw [h]; ring
  have q1 : P (868339308036628 + 2^43*3^5*m) ↔ P (9*(868339308036628 + 2^43*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 868339308036628 43 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (868339308036628 + 2^43*3^5*m) ↔ P (38245666400 + 3^23*m) := arm hp d43.1 d43.2 (by norm_num)
  have up1 : P (9*(868339308036628 + 2^43*3^5*m) - 1) ↔ P (9293696934835 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have q2 : P (385928581350763 + 2^45*3^3*m) ↔ P (9*(385928581350763 + 2^45*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 385928581350763 45 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (385928581350763 + 2^45*3^3*m) ↔ P (114736999196 + 3^24*m) := arm hp d45.1 d45.2 (by norm_num)
  have up2 : P (9*(385928581350763 + 2^45*3^3*m) - 1) ↔ P (38245666400 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have q3 : P (1098991936733428 + 2^37*3^9*m) ↔ P (9*(1098991936733428 + 2^37*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1098991936733428 37 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (1098991936733428 + 2^37*3^9*m) ↔ P (114736999196 + 3^24*m) := arm hp d47.1 d47.2 (by norm_num)
  have up3 : P (9*(1098991936733428 + 2^37*3^9*m) - 1) ↔ P (250929817240412 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q4 : P (371328591568978 + 2^18*3^20*m) ↔ P (9*(371328591568978 + 2^18*3^20*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 371328591568978 18 20 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (371328591568978 + 2^18*3^20*m) ↔ P (250929817240412 + 3^31*m) := arm hp d49.1 d49.2 (by norm_num)
  have up4 : P (9*(371328591568978 + 2^18*3^20*m) - 1) ↔ P (250929817240409 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q5 : P (1113985774706932 + 2^18*3^21*m) ↔ P (9*(1113985774706932 + 2^18*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1113985774706932 18 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (1113985774706932 + 2^18*3^21*m) ↔ P (27881090804492 + 3^29*m) := arm hp d51.1 d51.2 (by norm_num)
  have up5 : P (9*(1113985774706932 + 2^18*3^21*m) - 1) ↔ P (250929817240409 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have L10 := lab_odd hp 23 (13 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(13 + 32*m)) ↔ P (9293696934835 + 3^28*m) := by
    rw [L10, show 2 + 3^24*(13 + 32*m) = 3671583974255 + 2^5*3^24*m by ring]
    exact arm hp d53.1 d53.2 (by norm_num)
  have L20 := lab_odd hp 24 (13 + 32*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(13 + 32*m)) ↔ P (27881090804492 + 3^29*m) := by
    rw [L20, show 2 + 3^25*(13 + 32*m) = 11014751922761 + 2^5*3^25*m by ring]
    exact arm hp d54.1 d54.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((up5.symm.trans (q5.symm.trans lo5))))))).trans L2.symm)

/-- The class `n = 29 mod 32` of height 48: 6 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^48*(29 + 32*m))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^47*(29 + 32*m)) ↔ P (1 + 2^49*(29 + 32*m)) := by
  have hsrc : 272 + 432*i = 2^48*29 + 2^53*m := by rw [h]; ring
  have q1 : P (327248749264987 + 2^23*3^16*m) ↔ P (9*(327248749264987 + 2^23*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 327248749264987 23 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (327248749264987 + 2^23*3^16*m) ↔ P (1679299546147460 + 3^32*m) := arm hp d55.1 d55.2 (by norm_num)
  have up1 : P (9*(327248749264987 + 2^23*3^16*m) - 1) ↔ P (62196279486947 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d56.1 d56.2 (by norm_num)
  have q2 : P (290887777124434 + 2^26*3^14*m) ↔ P (9*(290887777124434 + 2^26*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 290887777124434 26 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (290887777124434 + 2^26*3^14*m) ↔ P (559766515382495 + 3^31*m) := arm hp d57.1 d57.2 (by norm_num)
  have up2 : P (9*(290887777124434 + 2^26*3^14*m) - 1) ↔ P (1679299546147460 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d58.1 d58.2 (by norm_num)
  have q3 : P (1291376406823291 + 2^44*3^4*m) ↔ P (9*(1291376406823291 + 2^44*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1291376406823291 44 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (1291376406823291 + 2^44*3^4*m) ↔ P (85317255812 + 3^23*m) := arm hp d59.1 d59.2 (by norm_num)
  have up3 : P (9*(1291376406823291 + 2^44*3^4*m) - 1) ↔ P (559766515382495 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d60.1 d60.2 (by norm_num)
  have q4 : P (2327102216995060 + 2^29*3^14*m) ↔ P (9*(2327102216995060 + 2^29*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2327102216995060 29 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (2327102216995060 + 2^29*3^14*m) ↔ P (85317255812 + 3^23*m) := arm hp d61.1 d61.2 (by norm_num)
  have up4 : P (9*(2327102216995060 + 2^29*3^14*m) - 1) ↔ P (62196279486932 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d62.1 d62.2 (by norm_num)
  have q5 : P (196570957390795 + 2^8*3^25*m) ↔ P (9*(196570957390795 + 2^8*3^25*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 196570957390795 8 25 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (196570957390795 + 2^8*3^25*m) ↔ P (62196279486932 + 3^29*m) := arm hp d63.1 d63.2 (by norm_num)
  have up5 : P (9*(196570957390795 + 2^8*3^25*m) - 1) ↔ P (186588838460794 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d64.1 d64.2 (by norm_num)
  have q6 : P (2485045189730548 + 2^18*3^21*m) ↔ P (9*(2485045189730548 + 2^18*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2485045189730548 18 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (2485045189730548 + 2^18*3^21*m) ↔ P (20732093162311 + 3^28*m) := arm hp d65.1 d65.2 (by norm_num)
  have up6 : P (9*(2485045189730548 + 2^18*3^21*m) - 1) ↔ P (186588838460794 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d66.1 d66.2 (by norm_num)
  have L10 := lab_odd hp 23 (29 + 32*m)
  rw [show 2*23+1 = 47 by norm_num, show 23+1 = 24 by norm_num] at L10
  have L1 : P (1 + 2^47*(29 + 32*m)) ↔ P (62196279486947 + 3^29*m) := by
    rw [L10, show 2 + 3^24*(29 + 32*m) = 8190456557951 + 2^5*3^24*m by ring]
    exact arm hp d67.1 d67.2 (by norm_num)
  have L20 := lab_odd hp 24 (29 + 32*m)
  rw [show 2*24+1 = 49 by norm_num, show 24+1 = 25 by norm_num] at L20
  have L2 : P (1 + 2^49*(29 + 32*m)) ↔ P (20732093162311 + 3^28*m) := by
    rw [L20, show 2 + 3^25*(29 + 32*m) = 24571369673849 + 2^5*3^25*m by ring]
    exact arm hp d68.1 d68.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)))))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 48, every physical cofactor.** -/
theorem q303_a48 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^48*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i 48 n (by norm_num) h, show 48-1 = 47 by norm_num,
    show 48+1 = 49 by norm_num]
  rcases (show n % 4 = 3 ∨ n % 8 = 1 ∨ n % 16 = 5 ∨ n % 32 = 13 ∨ n % 32 = 29 by clear h below hp; omega) with hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 13 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls4 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 29 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls5 hp i m h below

end CollatzConjecture.ThreeSplit303A48
