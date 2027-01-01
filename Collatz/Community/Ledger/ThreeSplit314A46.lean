import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 46, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `46` as
`X_46(n) ↔ X_50(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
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
below the source on its whole class: the price splits into the constant term `3c ≤ 2^46 r`
(or `9c ≤ 1 + 2^50 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_314_46_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A46
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `52` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[32] 95105071448308 = 35303692061 ∧ oddc 32 95105071448308 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[37] 20873541042530 = 2179240249 ∧ oddc 37 20873541042530 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[25] 45864714196 = 529555380902 ∧ oddc 25 45864714196 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[25] 412782427763 = 2179240249 ∧ oddc 25 412782427763 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[3] 470715894136 = 58839486767 ∧ oddc 3 470715894136 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[3] 4236443047216 = 529555380902 ∧ oddc 3 4236443047216 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[46] 356241767401234 = 158866614272 ∧ oddc 46 356241767401234 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[46] 3206175906611105 = 5883948677 ∧ oddc 46 3206175906611105 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[45] 59373627897979 = 5883948677 ∧ oddc 45 59373627897979 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[45] 534362651081810 = 1429799528389 ∧ oddc 45 534362651081810 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[40] 50096498538763 = 476599842812 ∧ oddc 40 50096498538763 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[32] 855945643034771 = 77209174535699 ∧ oddc 32 855945643034771 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[40] 450868486848866 = 1429799528389 ∧ oddc 40 450868486848866 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[4] 282429536482 = 158866614272 ∧ oddc 4 282429536482 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[4] 2541865828330 = 476599842812 ∧ oddc 4 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[28] 882693944377588 = 194170306331 ∧ oddc 28 882693944377588 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[28] 7944245499398291 = 141550153315112 ∧ oddc 28 7944245499398291 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[20] 837869642514667 = 141550153315112 ∧ oddc 20 837869642514667 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[20] 7540826782632002 = 1273951379836000 ∧ oddc 20 7540826782632002 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[47] 870813209198827 = 1273951379836000 ∧ oddc 47 870813209198827 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[47] 7837318882789442 = 5242598270930 ∧ oddc 47 7837318882789442 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[4] 1035574967098 = 194170306331 ∧ oddc 4 1035574967098 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[32] 31701690482770 = 694882570821353 ∧ oddc 32 31701690482770 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[4] 9320174703874 = 5242598270930 ∧ oddc 4 9320174703874 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[41] 500964985405531 = 579068809016309 ∧ oddc 41 500964985405531 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[41] 4508684868649778 = 794333071354 ∧ oddc 41 4508684868649778 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[36] 1268067619307755 = 579068809016312 ∧ oddc 36 1268067619307755 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[36] 11412608573769794 = 579068809016309 ∧ oddc 36 11412608573769794 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[14] 482013075594331 = 579068809016312 ∧ oddc 14 482013075594331 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[14] 4338117680348978 = 21446992926530 ∧ oddc 14 4338117680348978 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[4] 1412147682406 = 794333071354 ∧ oddc 4 1412147682406 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[4] 12709329141646 = 21446992926530 ∧ oddc 4 12709329141646 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[29] 561714328240372 = 556033149949 ∧ oddc 29 561714328240372 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[32] 285315214344929 = 77209174535699 ∧ oddc 32 285315214344929 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[29] 5055428954163347 = 405348166311524 ∧ oddc 29 5055428954163347 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[21] 533189772509419 = 405348166311524 ∧ oddc 21 533189772509419 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[21] 4798707952584770 = 405348166311520 ∧ oddc 21 4798707952584770 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[48] 554153860399339 = 405348166311520 ∧ oddc 48 554153860399339 = 30 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[48] 4987384743594050 = 5004298349525 ∧ oddc 48 4987384743594050 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[5] 659002251790 = 556033149949 ∧ oddc 5 659002251790 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[5] 5931020266102 = 5004298349525 ∧ oddc 5 5931020266102 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[45] 2048390162548075 = 5480898192341 ∧ oddc 45 2048390162548075 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[45] 18435511462932674 = 22555136594 ∧ oddc 45 18435511462932674 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[38] 48009144433195 = 5480898192335 ∧ oddc 38 48009144433195 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[21] 33853318889563 = 694882570821353 ∧ oddc 21 33853318889563 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[38] 432082299898754 = 22555136594 ∧ oddc 38 432082299898754 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[5] 2165293113022 = 5480898192341 ∧ oddc 5 2165293113022 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[5] 19487638017190 = 5480898192335 ∧ oddc 5 19487638017190 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[21] 304679870006066 = 317733228542 ∧ oddc 21 304679870006066 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[3] 94143178828 = 35303692061 ∧ oddc 3 94143178828 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[3] 847288609444 = 317733228542 ∧ oddc 3 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[37] 2319282338059 = 58839486767 ∧ oddc 37 2319282338059 = 20 := by decide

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

/-- The class `n = 1 mod 8` of height 46: 3 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^46*(1 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(1 + 8*m)) ↔ P (1 + 2^50*(1 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^50*1 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (95105071448308 + 2^32*3^11*m) ↔ P (9*(95105071448308 + 2^32*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 95105071448308 32 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (95105071448308 + 2^32*3^11*m) ↔ P (35303692061 + 3^24*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(95105071448308 + 2^32*3^11*m) - 1) ↔ P (77209174535699 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (31701690482770 + 2^32*3^10*m) ↔ P (9*(31701690482770 + 2^32*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31701690482770 32 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (31701690482770 + 2^32*3^10*m) ↔ P (694882570821353 + 3^33*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(31701690482770 + 2^32*3^10*m) - 1) ↔ P (77209174535699 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (33853318889563 + 2^21*3^17*m) ↔ P (9*(33853318889563 + 2^21*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 33853318889563 21 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (33853318889563 + 2^21*3^17*m) ↔ P (694882570821353 + 3^33*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(33853318889563 + 2^21*3^17*m) - 1) ↔ P (317733228542 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have L10 := lab_even hp 23 (1 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(1 + 8*m)) ↔ P (35303692061 + 3^24*m) := by
    rw [L10, show 1 + 3^23*(1 + 8*m) = 94143178828 + 2^3*3^23*m by ring]
    exact arm hp d7.1 d7.2 (by norm_num)
  have L20 := lab_even hp 25 (1 + 8*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(1 + 8*m)) ↔ P (317733228542 + 3^26*m) := by
    rw [L20, show 1 + 3^25*(1 + 8*m) = 847288609444 + 2^3*3^25*m by ring]
    exact arm hp d8.1 d8.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 5 mod 8` of height 46: 2 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^46*(5 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(5 + 8*m)) ↔ P (1 + 2^50*(5 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^50*5 + 2^53*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (2319282338059 + 2^37*3^3*m) ↔ P (9*(2319282338059 + 2^37*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2319282338059 37 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (2319282338059 + 2^37*3^3*m) ↔ P (58839486767 + 3^23*m) := arm hp d9.1 d9.2 (by norm_num)
  have up1 : P (9*(2319282338059 + 2^37*3^3*m) - 1) ↔ P (2179240249 + 3^20*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q2 : P (45864714196 + 2^25*3^7*m) ↔ P (9*(45864714196 + 2^25*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 45864714196 25 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (45864714196 + 2^25*3^7*m) ↔ P (529555380902 + 3^25*m) := arm hp d11.1 d11.2 (by norm_num)
  have up2 : P (9*(45864714196 + 2^25*3^7*m) - 1) ↔ P (2179240249 + 3^20*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have L10 := lab_even hp 23 (5 + 8*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(5 + 8*m)) ↔ P (58839486767 + 3^23*m) := by
    rw [L10, show 1 + 3^23*(5 + 8*m) = 470715894136 + 2^3*3^23*m by ring]
    exact arm hp d13.1 d13.2 (by norm_num)
  have L20 := lab_even hp 25 (5 + 8*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(5 + 8*m)) ↔ P (529555380902 + 3^25*m) := by
    rw [L20, show 1 + 3^25*(5 + 8*m) = 4236443047216 + 2^3*3^25*m by ring]
    exact arm hp d14.1 d14.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 3 mod 16` of height 46: 3 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^46*(3 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(3 + 16*m)) ↔ P (1 + 2^50*(3 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^50*3 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (356241767401234 + 2^46*3^3*m) ↔ P (9*(356241767401234 + 2^46*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 356241767401234 46 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (356241767401234 + 2^46*3^3*m) ↔ P (158866614272 + 3^25*m) := arm hp d15.1 d15.2 (by norm_num)
  have up1 : P (9*(356241767401234 + 2^46*3^3*m) - 1) ↔ P (5883948677 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q2 : P (59373627897979 + 2^45*3^2*m) ↔ P (9*(59373627897979 + 2^45*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 59373627897979 45 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (59373627897979 + 2^45*3^2*m) ↔ P (5883948677 + 3^22*m) := arm hp d17.1 d17.2 (by norm_num)
  have up2 : P (9*(59373627897979 + 2^45*3^2*m) - 1) ↔ P (1429799528389 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q3 : P (50096498538763 + 2^40*3^5*m) ↔ P (9*(50096498538763 + 2^40*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 50096498538763 40 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (50096498538763 + 2^40*3^5*m) ↔ P (476599842812 + 3^26*m) := arm hp d19.1 d19.2 (by norm_num)
  have up3 : P (9*(50096498538763 + 2^40*3^5*m) - 1) ↔ P (1429799528389 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have L10 := lab_even hp 23 (3 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(3 + 16*m)) ↔ P (158866614272 + 3^25*m) := by
    rw [L10, show 1 + 3^23*(3 + 16*m) = 282429536482 + 2^4*3^23*m by ring]
    exact arm hp d21.1 d21.2 (by norm_num)
  have L20 := lab_even hp 25 (3 + 16*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(3 + 16*m)) ↔ P (476599842812 + 3^26*m) := by
    rw [L20, show 1 + 3^25*(3 + 16*m) = 2541865828330 + 2^4*3^25*m by ring]
    exact arm hp d22.1 d22.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The class `n = 11 mod 16` of height 46: 3 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^46*(11 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(11 + 16*m)) ↔ P (1 + 2^50*(11 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^50*11 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (882693944377588 + 2^28*3^14*m) ↔ P (9*(882693944377588 + 2^28*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 882693944377588 28 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (882693944377588 + 2^28*3^14*m) ↔ P (194170306331 + 3^24*m) := arm hp d23.1 d23.2 (by norm_num)
  have up1 : P (9*(882693944377588 + 2^28*3^14*m) - 1) ↔ P (141550153315112 + 3^30*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have q2 : P (837869642514667 + 2^20*3^19*m) ↔ P (9*(837869642514667 + 2^20*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 837869642514667 20 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (837869642514667 + 2^20*3^19*m) ↔ P (141550153315112 + 3^30*m) := arm hp d25.1 d25.2 (by norm_num)
  have up2 : P (9*(837869642514667 + 2^20*3^19*m) - 1) ↔ P (1273951379836000 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d26.1 d26.2 (by norm_num)
  have q3 : P (870813209198827 + 2^47*3^2*m) ↔ P (9*(870813209198827 + 2^47*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 870813209198827 47 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (870813209198827 + 2^47*3^2*m) ↔ P (1273951379836000 + 3^32*m) := arm hp d27.1 d27.2 (by norm_num)
  have up3 : P (9*(870813209198827 + 2^47*3^2*m) - 1) ↔ P (5242598270930 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have L10 := lab_even hp 23 (11 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(11 + 16*m)) ↔ P (194170306331 + 3^24*m) := by
    rw [L10, show 1 + 3^23*(11 + 16*m) = 1035574967098 + 2^4*3^23*m by ring]
    exact arm hp d29.1 d29.2 (by norm_num)
  have L20 := lab_even hp 25 (11 + 16*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(11 + 16*m)) ↔ P (5242598270930 + 3^27*m) := by
    rw [L20, show 1 + 3^25*(11 + 16*m) = 9320174703874 + 2^4*3^25*m by ring]
    exact arm hp d30.1 d30.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 15 mod 16` of height 46: 3 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^46*(15 + 16*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(15 + 16*m)) ↔ P (1 + 2^50*(15 + 16*m)) := by
  have hsrc : 736 + 2592*k = 2^50*15 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (500964985405531 + 2^41*3^5*m) ↔ P (9*(500964985405531 + 2^41*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 500964985405531 41 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (500964985405531 + 2^41*3^5*m) ↔ P (579068809016309 + 3^31*m) := arm hp d31.1 d31.2 (by norm_num)
  have up1 : P (9*(500964985405531 + 2^41*3^5*m) - 1) ↔ P (794333071354 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q2 : P (1268067619307755 + 2^36*3^9*m) ↔ P (9*(1268067619307755 + 2^36*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1268067619307755 36 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1268067619307755 + 2^36*3^9*m) ↔ P (579068809016312 + 3^31*m) := arm hp d33.1 d33.2 (by norm_num)
  have up2 : P (9*(1268067619307755 + 2^36*3^9*m) - 1) ↔ P (579068809016309 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q3 : P (482013075594331 + 2^14*3^22*m) ↔ P (9*(482013075594331 + 2^14*3^22*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 482013075594331 14 22 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (482013075594331 + 2^14*3^22*m) ↔ P (579068809016312 + 3^31*m) := arm hp d35.1 d35.2 (by norm_num)
  have up3 : P (9*(482013075594331 + 2^14*3^22*m) - 1) ↔ P (21446992926530 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have L10 := lab_even hp 23 (15 + 16*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(15 + 16*m)) ↔ P (794333071354 + 3^25*m) := by
    rw [L10, show 1 + 3^23*(15 + 16*m) = 1412147682406 + 2^4*3^23*m by ring]
    exact arm hp d37.1 d37.2 (by norm_num)
  have L20 := lab_even hp 25 (15 + 16*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(15 + 16*m)) ↔ P (21446992926530 + 3^28*m) := by
    rw [L20, show 1 + 3^25*(15 + 16*m) = 12709329141646 + 2^4*3^25*m by ring]
    exact arm hp d38.1 d38.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 7 mod 32` of height 46: 3 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^46*(7 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(7 + 32*m)) ↔ P (1 + 2^50*(7 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^50*7 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (561714328240372 + 2^29*3^14*m) ↔ P (9*(561714328240372 + 2^29*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 561714328240372 29 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (561714328240372 + 2^29*3^14*m) ↔ P (556033149949 + 3^26*m) := arm hp d39.1 d39.2 (by norm_num)
  have up1 : P (9*(561714328240372 + 2^29*3^14*m) - 1) ↔ P (405348166311524 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q2 : P (533189772509419 + 2^21*3^19*m) ↔ P (9*(533189772509419 + 2^21*3^19*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 533189772509419 21 19 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (533189772509419 + 2^21*3^19*m) ↔ P (405348166311524 + 3^32*m) := arm hp d41.1 d41.2 (by norm_num)
  have up2 : P (9*(533189772509419 + 2^21*3^19*m) - 1) ↔ P (405348166311520 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have q3 : P (554153860399339 + 2^48*3^2*m) ↔ P (9*(554153860399339 + 2^48*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 554153860399339 48 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (554153860399339 + 2^48*3^2*m) ↔ P (405348166311520 + 3^32*m) := arm hp d43.1 d43.2 (by norm_num)
  have up3 : P (9*(554153860399339 + 2^48*3^2*m) - 1) ↔ P (5004298349525 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have L10 := lab_even hp 23 (7 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(7 + 32*m)) ↔ P (556033149949 + 3^26*m) := by
    rw [L10, show 1 + 3^23*(7 + 32*m) = 659002251790 + 2^5*3^23*m by ring]
    exact arm hp d45.1 d45.2 (by norm_num)
  have L20 := lab_even hp 25 (7 + 32*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(7 + 32*m)) ↔ P (5004298349525 + 3^28*m) := by
    rw [L20, show 1 + 3^25*(7 + 32*m) = 5931020266102 + 2^5*3^25*m by ring]
    exact arm hp d46.1 d46.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- The class `n = 23 mod 32` of height 46: 2 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^46*(23 + 32*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^46*(23 + 32*m)) ↔ P (1 + 2^50*(23 + 32*m)) := by
  have hsrc : 736 + 2592*k = 2^50*23 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (2048390162548075 + 2^45*3^4*m) ↔ P (9*(2048390162548075 + 2^45*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2048390162548075 45 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (2048390162548075 + 2^45*3^4*m) ↔ P (5480898192341 + 3^27*m) := arm hp d47.1 d47.2 (by norm_num)
  have up1 : P (9*(2048390162548075 + 2^45*3^4*m) - 1) ↔ P (22555136594 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q2 : P (48009144433195 + 2^38*3^5*m) ↔ P (9*(48009144433195 + 2^38*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 48009144433195 38 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (48009144433195 + 2^38*3^5*m) ↔ P (5480898192335 + 3^27*m) := arm hp d49.1 d49.2 (by norm_num)
  have up2 : P (9*(48009144433195 + 2^38*3^5*m) - 1) ↔ P (22555136594 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have L10 := lab_even hp 23 (23 + 32*m)
  rw [show 2*23 = 46 by norm_num] at L10
  have L1 : P (1 + 2^46*(23 + 32*m)) ↔ P (5480898192341 + 3^27*m) := by
    rw [L10, show 1 + 3^23*(23 + 32*m) = 2165293113022 + 2^5*3^23*m by ring]
    exact arm hp d51.1 d51.2 (by norm_num)
  have L20 := lab_even hp 25 (23 + 32*m)
  rw [show 2*25 = 50 by norm_num] at L20
  have L2 : P (1 + 2^50*(23 + 32*m)) ↔ P (5480898192335 + 3^27*m) := by
    rw [L20, show 1 + 3^25*(23 + 32*m) = 19487638017190 + 2^5*3^25*m by ring]
    exact arm hp d52.1 d52.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 46, every physical cofactor.** -/
theorem q314_a46 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^46*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 46 n h]
  rcases (show n % 8 = 1 ∨ n % 8 = 5 ∨ n % 16 = 3 ∨ n % 16 = 11 ∨ n % 16 = 15 ∨ n % 32 = 7 ∨ n % 32 = 23 by clear h below hp; omega) with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls3 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 11 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls4 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 15 + 16*m := ⟨n/16, by clear h below hp; omega⟩
    exact cls5 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls6 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 23 + 32*m := ⟨n/32, by clear h below hp; omega⟩
    exact cls7 hp k m h below

end CollatzConjecture.ThreeSplit314A46
