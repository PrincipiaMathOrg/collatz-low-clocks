import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 38, by a PHYSICAL cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `38` as
`X_38(n) ↔ X_42(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents uniform in the odd cofactor
`n` exists at this height, and none with ternary exponent `eps ≥ 2` on the dyadic classes either
(computed, exhausted: wmid, notes n-63f5822c4a / n-472938306b). What does close the height is the
PHYSICAL congruence of the cofactor: the source equation `46 + 162 k = 2^38 n` forces
`2^38 n = 46 mod 81`, hence `n = 79 mod 81` (multiply by `lam = 7`: `lam*(46 + 162 k) =
(81*23754880847 + 1) n`, and `81` divides `lam*162`). Helpers with `eps = 0` or `1` are `1 mod 9` exactly on
that residue, so they become admissible.

The file therefore writes `n = 79 + 81 q` first, then splits `q` into the 7 dyadic classes
`q = tau mod 2^t` below, which partition the admissible `q` (`n` odd fixes the parity of `q`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label orbit
`t` steps late: with `q = tau + 2^t m` a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps (79 + 81 tau)) + 2^(mu+t) 3^(eps+4) m`, whose centre is a numeral `1 mod 9` and
whose ternary exponent is at least 4, so `facts` applies and `affine_run` (`arm`, `up`) sends its
two arms to `w + 3^D m`. The labels normalise the same way (`lab_even`, `lab_odd`, then `arm`).
Two parents compose when their normal forms agree, so each class is one `Iff.trans` composition,
and `m` needs no parity.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into a constant term and a slope, both
numerals here (`buyC`). Certificates: wmid's `wmid_physclasses_314_38*.json`; this file was
re-verified in exact integers before Lean (every arm normal form, the label join by direct `T`
iteration, every price and rank, 84 cofactors per class, all of them real sources).
No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A38
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `64` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[38] 24842090840212 = 3890347411 ∧ oddc 38 24842090840212 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[38] 223578817561907 = 105039380081 ∧ oddc 38 223578817561907 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[39] 49684181680459 = 3890347411 ∧ oddc 39 49684181680459 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[39] 447157635124130 = 35013126694 ∧ oddc 39 447157635124130 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[39] 49684181680171 = 35013126694 ∧ oddc 39 49684181680171 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[39] 447157635121538 = 2067490118119013 ∧ oddc 39 447157635121538 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[21] 100724072251483 = 2067490118119013 ∧ oddc 21 100724072251483 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[21] 906516650263346 = 945354420722 ∧ oddc 21 906516650263346 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[3] 280105013548 = 105039380081 ∧ oddc 3 280105013548 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[3] 2520945121924 = 945354420722 ∧ oddc 3 2520945121924 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[35] 7279969566196 = 738762444917 ∧ oddc 35 7279969566196 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[35] 65519726095763 = 82084716107 ∧ oddc 35 65519726095763 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[27] 767809290187 = 738762444962 ∧ oddc 27 767809290187 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[27] 6910283611682 = 738762444917 ∧ oddc 27 6910283611682 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[3] 656677728856 = 82084716107 ∧ oddc 3 656677728856 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[3] 5910099559696 = 738762444962 ∧ oddc 3 5910099559696 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[33] 157725694624411 = 21341081850437 ∧ oddc 33 157725694624411 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[33] 1419531251619698 = 263470146302 ∧ oddc 33 1419531251619698 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[30] 59147135484148 = 9758153567 ∧ oddc 30 59147135484148 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[30] 532324219357331 = 21341081850437 ∧ oddc 30 532324219357331 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[36] 5192615460340 = 87823382093 ∧ oddc 36 5192615460340 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[36] 46733539143059 = 9758153567 ∧ oddc 36 46733539143059 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[28] 547658661835 = 790410438902 ∧ oddc 28 547658661835 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[28] 4928927956514 = 87823382093 ∧ oddc 28 4928927956514 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[4] 468391371202 = 263470146302 ∧ oddc 4 468391371202 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[4] 4215522340810 = 790410438902 ∧ oddc 4 4215522340810 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[25] 390450898797067 = 55656270532865 ∧ oddc 25 390450898797067 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[25] 3514058089173602 = 229038150341 ∧ oddc 25 3514058089173602 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[38] 487513147835035 = 55656270532865 ∧ oddc 38 487513147835035 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[38] 4387618330515314 = 76346050114 ∧ oddc 38 4387618330515314 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[40] 216672510148651 = 76346050114 ∧ oddc 40 216672510148651 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[40] 1950052591337858 = 4508157913156709 ∧ oddc 40 1950052591337858 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[22] 439257261146203 = 4508157913156709 ∧ oddc 22 439257261146203 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[22] 3953315350315826 = 6184030059200 ∧ oddc 22 3953315350315826 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[4] 1221536801818 = 229038150341 ∧ oddc 4 1221536801818 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[4] 10993831216354 = 6184030059200 ∧ oddc 4 10993831216354 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[25] 29348830642699 = 12550462527608 ∧ oddc 25 29348830642699 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[25] 264139475784290 = 51647993941 ∧ oddc 25 264139475784290 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[38] 36644660970139 = 12550462527608 ∧ oddc 38 36644660970139 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[38] 329801948731250 = 5738665994 ∧ oddc 38 329801948731250 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[40] 16286515986475 = 5738665994 ∧ oddc 40 16286515986475 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[40] 146578643878274 = 112954162746689 ∧ oddc 40 146578643878274 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[25] 29348830642258 = 37651387582235 ∧ oddc 25 29348830642258 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[25] 264139475780321 = 112954162746689 ∧ oddc 25 264139475780321 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[14] 31340767878235 = 37651387582235 ∧ oddc 14 31340767878235 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[14] 282066910904114 = 1394495836379 ∧ oddc 14 282066910904114 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[4] 91818655894 = 51647993941 ∧ oddc 4 91818655894 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[4] 826367903038 = 1394495836379 ∧ oddc 4 826367903038 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[26] 751552966951435 = 160693580334791 ∧ oddc 26 751552966951435 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[26] 6763976702562914 = 5951614086476 ∧ oddc 26 6763976702562914 = 10 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[39] 938381634699931 = 160693580334791 ∧ oddc 39 938381634699931 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[39] 8445434712299378 = 24492239039 ∧ oddc 39 8445434712299378 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[27] 2061873709012 = 5951614086470 ∧ oddc 27 2061873709012 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[27] 18556863381107 = 24492239039 ∧ oddc 27 18556863381107 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[5] 2351254947742 = 5951614086476 ∧ oddc 5 2351254947742 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[5] 21161294529670 = 5951614086470 ∧ oddc 5 21161294529670 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[35] 189688304370196 = 26405127704 ∧ oddc 35 189688304370196 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[35] 1707194739331763 = 712938447994 ∧ oddc 35 1707194739331763 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[41] 149877178761259 = 26405127704 ∧ oddc 41 149877178761259 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[41] 1348894608851330 = 519732128586305 ∧ oddc 41 1348894608851330 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[23] 303843985588315 = 519732128586305 ∧ oddc 23 303843985588315 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[23] 2734595870294834 = 6416446031930 ∧ oddc 23 2734595870294834 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[5] 844964086510 = 712938447994 ∧ oddc 5 844964086510 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[5] 7604676778582 = 6416446031930 ∧ oddc 5 7604676778582 = 3 := by decide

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

/-- The physical class `n = 241 mod 648` of height 38 (`q = 2 mod 8` in `n = 79 + 81 q`):
4 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(2 + 8*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(2 + 8*m))) ↔ P (1 + 2^42*(79 + 81*(2 + 8*m))) := by
  have hsrc : 736 + 2592*k = 2^42*241 + 2^45*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (24842090840212 + 2^38*3^5*m) ↔ P (9*(24842090840212 + 2^38*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 24842090840212 38 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (24842090840212 + 2^38*3^5*m) ↔ P (3890347411 + 3^21*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(24842090840212 + 2^38*3^5*m) - 1) ↔ P (105039380081 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (49684181680459 + 2^39*3^5*m) ↔ P (9*(49684181680459 + 2^39*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 49684181680459 39 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (49684181680459 + 2^39*3^5*m) ↔ P (3890347411 + 3^21*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(49684181680459 + 2^39*3^5*m) - 1) ↔ P (35013126694 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (49684181680171 + 2^39*3^5*m) ↔ P (9*(49684181680171 + 2^39*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 49684181680171 39 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (49684181680171 + 2^39*3^5*m) ↔ P (35013126694 + 3^23*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(49684181680171 + 2^39*3^5*m) - 1) ↔ P (2067490118119013 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (100724072251483 + 2^21*3^17*m) ↔ P (9*(100724072251483 + 2^21*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 100724072251483 21 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (100724072251483 + 2^21*3^17*m) ↔ P (2067490118119013 + 3^33*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(100724072251483 + 2^21*3^17*m) - 1) ↔ P (945354420722 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(2 + 8*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(2 + 8*m))) ↔ P (105039380081 + 3^24*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(2 + 8*m)) = 280105013548 + 2^3*3^23*m by ring]
    exact arm hp d9.1 d9.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(2 + 8*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(2 + 8*m))) ↔ P (945354420722 + 3^26*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(2 + 8*m)) = 2520945121924 + 2^3*3^25*m by ring]
    exact arm hp d10.1 d10.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The physical class `n = 565 mod 648` of height 38 (`q = 6 mod 8` in `n = 79 + 81 q`):
2 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(6 + 8*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(6 + 8*m))) ↔ P (1 + 2^42*(79 + 81*(6 + 8*m))) := by
  have hsrc : 736 + 2592*k = 2^42*565 + 2^45*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (7279969566196 + 2^35*3^5*m) ↔ P (9*(7279969566196 + 2^35*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7279969566196 35 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (7279969566196 + 2^35*3^5*m) ↔ P (738762444917 + 3^25*m) := arm hp d11.1 d11.2 (by norm_num)
  have up1 : P (9*(7279969566196 + 2^35*3^5*m) - 1) ↔ P (82084716107 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q2 : P (767809290187 + 2^27*3^8*m) ↔ P (9*(767809290187 + 2^27*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 767809290187 27 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (767809290187 + 2^27*3^8*m) ↔ P (738762444962 + 3^25*m) := arm hp d13.1 d13.2 (by norm_num)
  have up2 : P (9*(767809290187 + 2^27*3^8*m) - 1) ↔ P (738762444917 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(6 + 8*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(6 + 8*m))) ↔ P (82084716107 + 3^23*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(6 + 8*m)) = 656677728856 + 2^3*3^23*m by ring]
    exact arm hp d15.1 d15.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(6 + 8*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(6 + 8*m))) ↔ P (738762444962 + 3^25*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(6 + 8*m)) = 5910099559696 + 2^3*3^25*m by ring]
    exact arm hp d16.1 d16.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The physical class `n = 403 mod 1296` of height 38 (`q = 4 mod 16` in `n = 79 + 81 q`):
4 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(4 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(4 + 16*m))) ↔ P (1 + 2^42*(79 + 81*(4 + 16*m))) := by
  have hsrc : 736 + 2592*k = 2^42*403 + 2^46*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (157725694624411 + 2^33*3^10*m) ↔ P (9*(157725694624411 + 2^33*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 157725694624411 33 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (157725694624411 + 2^33*3^10*m) ↔ P (21341081850437 + 3^29*m) := arm hp d17.1 d17.2 (by norm_num)
  have up1 : P (9*(157725694624411 + 2^33*3^10*m) - 1) ↔ P (263470146302 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q2 : P (59147135484148 + 2^30*3^11*m) ↔ P (9*(59147135484148 + 2^30*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 59147135484148 30 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (59147135484148 + 2^30*3^11*m) ↔ P (9758153567 + 3^22*m) := arm hp d19.1 d19.2 (by norm_num)
  have up2 : P (9*(59147135484148 + 2^30*3^11*m) - 1) ↔ P (21341081850437 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q3 : P (5192615460340 + 2^36*3^5*m) ↔ P (9*(5192615460340 + 2^36*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 5192615460340 36 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (5192615460340 + 2^36*3^5*m) ↔ P (87823382093 + 3^24*m) := arm hp d21.1 d21.2 (by norm_num)
  have up3 : P (9*(5192615460340 + 2^36*3^5*m) - 1) ↔ P (9758153567 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q4 : P (547658661835 + 2^28*3^8*m) ↔ P (9*(547658661835 + 2^28*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 547658661835 28 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (547658661835 + 2^28*3^8*m) ↔ P (790410438902 + 3^26*m) := arm hp d23.1 d23.2 (by norm_num)
  have up4 : P (9*(547658661835 + 2^28*3^8*m) - 1) ↔ P (87823382093 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(4 + 16*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(4 + 16*m))) ↔ P (263470146302 + 3^25*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(4 + 16*m)) = 468391371202 + 2^4*3^23*m by ring]
    exact arm hp d25.1 d25.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(4 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(4 + 16*m))) ↔ P (790410438902 + 3^26*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(4 + 16*m)) = 4215522340810 + 2^4*3^25*m by ring]
    exact arm hp d26.1 d26.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)))))).trans L2.symm)

/-- The physical class `n = 1051 mod 1296` of height 38 (`q = 12 mod 16` in `n = 79 + 81 q`):
4 parents link the two labels. -/
theorem cls4 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(12 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(12 + 16*m))) ↔ P (1 + 2^42*(79 + 81*(12 + 16*m))) := by
  have hsrc : 736 + 2592*k = 2^42*1051 + 2^46*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (390450898797067 + 2^25*3^15*m) ↔ P (9*(390450898797067 + 2^25*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 390450898797067 25 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (390450898797067 + 2^25*3^15*m) ↔ P (55656270532865 + 3^29*m) := arm hp d27.1 d27.2 (by norm_num)
  have up1 : P (9*(390450898797067 + 2^25*3^15*m) - 1) ↔ P (229038150341 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q2 : P (487513147835035 + 2^38*3^7*m) ↔ P (9*(487513147835035 + 2^38*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 487513147835035 38 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (487513147835035 + 2^38*3^7*m) ↔ P (55656270532865 + 3^29*m) := arm hp d29.1 d29.2 (by norm_num)
  have up2 : P (9*(487513147835035 + 2^38*3^7*m) - 1) ↔ P (76346050114 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q3 : P (216672510148651 + 2^40*3^5*m) ↔ P (9*(216672510148651 + 2^40*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 216672510148651 40 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (216672510148651 + 2^40*3^5*m) ↔ P (76346050114 + 3^23*m) := arm hp d31.1 d31.2 (by norm_num)
  have up3 : P (9*(216672510148651 + 2^40*3^5*m) - 1) ↔ P (4508157913156709 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q4 : P (439257261146203 + 2^22*3^17*m) ↔ P (9*(439257261146203 + 2^22*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 439257261146203 22 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (439257261146203 + 2^22*3^17*m) ↔ P (4508157913156709 + 3^33*m) := arm hp d33.1 d33.2 (by norm_num)
  have up4 : P (9*(439257261146203 + 2^22*3^17*m) - 1) ↔ P (6184030059200 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(12 + 16*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(12 + 16*m))) ↔ P (229038150341 + 3^24*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(12 + 16*m)) = 1221536801818 + 2^4*3^23*m by ring]
    exact arm hp d35.1 d35.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(12 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(12 + 16*m))) ↔ P (6184030059200 + 3^27*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(12 + 16*m)) = 10993831216354 + 2^4*3^25*m by ring]
    exact arm hp d36.1 d36.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The physical class `n = 79 mod 1296` of height 38 (`q = 0 mod 16` in `n = 79 + 81 q`):
5 parents link the two labels. -/
theorem cls5 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(0 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(0 + 16*m))) ↔ P (1 + 2^42*(79 + 81*(0 + 16*m))) := by
  have hsrc : 736 + 2592*k = 2^42*79 + 2^46*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (29348830642699 + 2^25*3^15*m) ↔ P (9*(29348830642699 + 2^25*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 29348830642699 25 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (29348830642699 + 2^25*3^15*m) ↔ P (12550462527608 + 3^30*m) := arm hp d37.1 d37.2 (by norm_num)
  have up1 : P (9*(29348830642699 + 2^25*3^15*m) - 1) ↔ P (51647993941 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d38.1 d38.2 (by norm_num)
  have q2 : P (36644660970139 + 2^38*3^7*m) ↔ P (9*(36644660970139 + 2^38*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 36644660970139 38 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (36644660970139 + 2^38*3^7*m) ↔ P (12550462527608 + 3^30*m) := arm hp d39.1 d39.2 (by norm_num)
  have up2 : P (9*(36644660970139 + 2^38*3^7*m) - 1) ↔ P (5738665994 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q3 : P (16286515986475 + 2^40*3^5*m) ↔ P (9*(16286515986475 + 2^40*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 16286515986475 40 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (16286515986475 + 2^40*3^5*m) ↔ P (5738665994 + 3^23*m) := arm hp d41.1 d41.2 (by norm_num)
  have up3 : P (9*(16286515986475 + 2^40*3^5*m) - 1) ↔ P (112954162746689 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have q4 : P (29348830642258 + 2^25*3^15*m) ↔ P (9*(29348830642258 + 2^25*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 29348830642258 25 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (29348830642258 + 2^25*3^15*m) ↔ P (37651387582235 + 3^31*m) := arm hp d43.1 d43.2 (by norm_num)
  have up4 : P (9*(29348830642258 + 2^25*3^15*m) - 1) ↔ P (112954162746689 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have q5 : P (31340767878235 + 2^14*3^22*m) ↔ P (9*(31340767878235 + 2^14*3^22*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31340767878235 14 22 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (31340767878235 + 2^14*3^22*m) ↔ P (37651387582235 + 3^31*m) := arm hp d45.1 d45.2 (by norm_num)
  have up5 : P (9*(31340767878235 + 2^14*3^22*m) - 1) ↔ P (1394495836379 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d46.1 d46.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(0 + 16*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(0 + 16*m))) ↔ P (51647993941 + 3^25*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(0 + 16*m)) = 91818655894 + 2^4*3^23*m by ring]
    exact arm hp d47.1 d47.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(0 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(0 + 16*m))) ↔ P (1394495836379 + 3^28*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(0 + 16*m)) = 826367903038 + 2^4*3^25*m by ring]
    exact arm hp d48.1 d48.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The physical class `n = 2023 mod 2592` of height 38 (`q = 24 mod 32` in `n = 79 + 81 q`):
3 parents link the two labels. -/
theorem cls6 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(24 + 32*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(24 + 32*m))) ↔ P (1 + 2^42*(79 + 81*(24 + 32*m))) := by
  have hsrc : 736 + 2592*k = 2^42*2023 + 2^47*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (751552966951435 + 2^26*3^15*m) ↔ P (9*(751552966951435 + 2^26*3^15*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 751552966951435 26 15 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (751552966951435 + 2^26*3^15*m) ↔ P (160693580334791 + 3^30*m) := arm hp d49.1 d49.2 (by norm_num)
  have up1 : P (9*(751552966951435 + 2^26*3^15*m) - 1) ↔ P (5951614086476 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q2 : P (938381634699931 + 2^39*3^7*m) ↔ P (9*(938381634699931 + 2^39*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 938381634699931 39 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (938381634699931 + 2^39*3^7*m) ↔ P (160693580334791 + 3^30*m) := arm hp d51.1 d51.2 (by norm_num)
  have up2 : P (9*(938381634699931 + 2^39*3^7*m) - 1) ↔ P (24492239039 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q3 : P (2061873709012 + 2^27*3^9*m) ↔ P (9*(2061873709012 + 2^27*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 2061873709012 27 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (2061873709012 + 2^27*3^9*m) ↔ P (5951614086470 + 3^27*m) := arm hp d53.1 d53.2 (by norm_num)
  have up3 : P (9*(2061873709012 + 2^27*3^9*m) - 1) ↔ P (24492239039 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(24 + 32*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(24 + 32*m))) ↔ P (5951614086476 + 3^27*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(24 + 32*m)) = 2351254947742 + 2^5*3^23*m by ring]
    exact arm hp d55.1 d55.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(24 + 32*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(24 + 32*m))) ↔ P (5951614086470 + 3^27*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(24 + 32*m)) = 21161294529670 + 2^5*3^25*m by ring]
    exact arm hp d56.1 d56.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The physical class `n = 727 mod 2592` of height 38 (`q = 8 mod 32` in `n = 79 + 81 q`):
3 parents link the two labels. -/
theorem cls7 (k m : ℕ) (h : 46 + 162*k = 2^38*(79 + 81*(8 + 32*m)))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^38*(79 + 81*(8 + 32*m))) ↔ P (1 + 2^42*(79 + 81*(8 + 32*m))) := by
  have hsrc : 736 + 2592*k = 2^42*727 + 2^47*81*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (189688304370196 + 2^35*3^9*m) ↔ P (9*(189688304370196 + 2^35*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 189688304370196 35 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (189688304370196 + 2^35*3^9*m) ↔ P (26405127704 + 3^23*m) := arm hp d57.1 d57.2 (by norm_num)
  have up1 : P (9*(189688304370196 + 2^35*3^9*m) - 1) ↔ P (712938447994 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d58.1 d58.2 (by norm_num)
  have q2 : P (149877178761259 + 2^41*3^5*m) ↔ P (9*(149877178761259 + 2^41*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 149877178761259 41 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (149877178761259 + 2^41*3^5*m) ↔ P (26405127704 + 3^23*m) := arm hp d59.1 d59.2 (by norm_num)
  have up2 : P (9*(149877178761259 + 2^41*3^5*m) - 1) ↔ P (519732128586305 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d60.1 d60.2 (by norm_num)
  have q3 : P (303843985588315 + 2^23*3^17*m) ↔ P (9*(303843985588315 + 2^23*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 303843985588315 23 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (303843985588315 + 2^23*3^17*m) ↔ P (519732128586305 + 3^32*m) := arm hp d61.1 d61.2 (by norm_num)
  have up3 : P (9*(303843985588315 + 2^23*3^17*m) - 1) ↔ P (6416446031930 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d62.1 d62.2 (by norm_num)
  have L10 := lab_even hp 19 (79 + 81*(8 + 32*m))
  rw [show 2*19 = 38 by norm_num] at L10
  have L1 : P (1 + 2^38*(79 + 81*(8 + 32*m))) ↔ P (712938447994 + 3^26*m) := by
    rw [L10, show 1 + 3^19*(79 + 81*(8 + 32*m)) = 844964086510 + 2^5*3^23*m by ring]
    exact arm hp d63.1 d63.2 (by norm_num)
  have L20 := lab_even hp 21 (79 + 81*(8 + 32*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(79 + 81*(8 + 32*m))) ↔ P (6416446031930 + 3^28*m) := by
    rw [L20, show 1 + 3^21*(79 + 81*(8 + 32*m)) = 7604676778582 + 2^5*3^25*m by ring]
    exact arm hp d64.1 d64.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3))))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 38, every physical cofactor.**
The source equation forces `n = 79 mod 81`, which is what makes the `eps ≤ 1` helpers
of the certificate `1 mod 9`. -/
theorem q314_a38 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^38*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  have hlam : 81*(23754880847*n) + n = 7*(2^38*n) := by ring
  have hphys : 322 + 1134*k = 81*(23754880847*n) + n := by rw [hlam, ← h]; ring
  obtain ⟨X, hX⟩ : ∃ X, 23754880847*n = X := ⟨_, rfl⟩
  rw [hX] at hphys
  clear hX hlam
  rw [src314 hp k 38 n h]
  obtain ⟨q, rfl⟩ : ∃ q, n = 79 + 81*q := ⟨n/81, by clear h below hp; omega⟩
  rcases (show q % 8 = 2 ∨ q % 8 = 6 ∨ q % 16 = 4 ∨ q % 16 = 12 ∨ q % 16 = 0 ∨ q % 32 = 24 ∨ q % 32 = 8 by clear h below hp hphys; omega) with hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2 + 8*m := ⟨q/8, by clear h below hp hphys; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 6 + 8*m := ⟨q/8, by clear h below hp hphys; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 4 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls3 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 12 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls4 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 0 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls5 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 24 + 32*m := ⟨q/32, by clear h below hp hphys; omega⟩
    exact cls6 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 8 + 32*m := ⟨q/32, by clear h below hp hphys; omega⟩
    exact cls7 hp k m h below

end CollatzConjecture.ThreeSplit314A38
