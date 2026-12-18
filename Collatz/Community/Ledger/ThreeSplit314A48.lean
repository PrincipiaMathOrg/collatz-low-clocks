import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet, height 48, by a cofactor split

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `48` as
`X_48(n) ↔ X_52(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents that is uniform in the odd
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
below the source on its whole class: the price splits into the constant term `3c ≤ 2^48 r`
(or `9c ≤ 1 + 2^52 r`) and the slope, both numerals here (`buyC`). Certificates and the exact
replay are wmid's `wmid_classes_314_48_neg2000.json`; this file was re-verified in exact integers
before Lean (every arm normal form, the label join by direct `T` iteration, every price and
rank, for 84 cofactors per class). No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit314A48
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `22` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[42] 267181325550955 = 211822152362 ∧ oddc 42 267181325550955 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[2] 2541865828330 = 1906399371248 ∧ oddc 2 2541865828330 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[32] 855945643032820 = 317733228542 ∧ oddc 32 855945643032820 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[32] 7703510787295379 = 694882570819646 ∧ oddc 32 7703510787295379 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[31] 1283918464549243 = 2859599056871 ∧ oddc 31 1283918464549243 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[31] 11555266180943186 = 694882570819646 ∧ oddc 31 11555266180943186 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[3] 847288609444 = 317733228542 ∧ oddc 3 847288609444 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[3] 7625597484988 = 2859599056871 ∧ oddc 3 7625597484988 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[34] 32875827165451 = 247125844421 ∧ oddc 34 32875827165451 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[34] 295882444489058 = 247125844408 ∧ oddc 34 295882444489058 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[41] 17317308136564 = 2224132599788 ∧ oddc 41 17317308136564 = 24 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[42] 2404631929958594 = 23535794707 ∧ oddc 42 2404631929958594 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[41] 155855773229075 = 247125844408 ∧ oddc 41 155855773229075 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[3] 1977006755368 = 247125844421 ∧ oddc 3 1977006755368 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[3] 17793060798304 = 2224132599788 ∧ oddc 3 17793060798304 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[38] 450868486865140 = 23535794707 ∧ oddc 38 450868486865140 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[38] 4057816381786259 = 463255047213223 ∧ oddc 38 4057816381786259 = 22 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[38] 150289495621714 = 463255047213230 ∧ oddc 38 150289495621714 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[38] 1352605460595425 = 463255047213223 ∧ oddc 38 1352605460595425 = 23 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[27] 160489808068699 = 463255047213230 ∧ oddc 27 160489808068699 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[27] 1444408272618290 = 1906399371248 ∧ oddc 27 1444408272618290 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[2] 282429536482 = 211822152362 ∧ oddc 2 282429536482 = 1 := by decide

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

/-- The class `n = 1 mod 4` of height 48: 4 parents link the two labels. -/
theorem cls1 (k m : ℕ) (h : 46 + 162*k = 2^48*(1 + 4*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^48*(1 + 4*m)) ↔ P (1 + 2^52*(1 + 4*m)) := by
  have hsrc : 736 + 2592*k = 2^52*1 + 2^54*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (267181325550955 + 2^42*3^5*m) ↔ P (9*(267181325550955 + 2^42*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 267181325550955 42 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (267181325550955 + 2^42*3^5*m) ↔ P (211822152362 + 3^25*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(267181325550955 + 2^42*3^5*m) - 1) ↔ P (23535794707 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (450868486865140 + 2^38*3^8*m) ↔ P (9*(450868486865140 + 2^38*3^8*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 450868486865140 38 8 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (450868486865140 + 2^38*3^8*m) ↔ P (23535794707 + 3^23*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(450868486865140 + 2^38*3^8*m) - 1) ↔ P (463255047213223 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (150289495621714 + 2^38*3^7*m) ↔ P (9*(150289495621714 + 2^38*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 150289495621714 38 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (150289495621714 + 2^38*3^7*m) ↔ P (463255047213230 + 3^32*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(150289495621714 + 2^38*3^7*m) - 1) ↔ P (463255047213223 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (160489808068699 + 2^27*3^14*m) ↔ P (9*(160489808068699 + 2^27*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 160489808068699 27 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (160489808068699 + 2^27*3^14*m) ↔ P (463255047213230 + 3^32*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(160489808068699 + 2^27*3^14*m) - 1) ↔ P (1906399371248 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have L10 := lab_even hp 24 (1 + 4*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(1 + 4*m)) ↔ P (211822152362 + 3^25*m) := by
    rw [L10, show 1 + 3^24*(1 + 4*m) = 282429536482 + 2^2*3^24*m by ring]
    exact arm hp d9.1 d9.2 (by norm_num)
  have L20 := lab_even hp 26 (1 + 4*m)
  rw [show 2*26 = 52 by norm_num] at L20
  have L2 : P (1 + 2^52*(1 + 4*m)) ↔ P (1906399371248 + 3^27*m) := by
    rw [L20, show 1 + 3^26*(1 + 4*m) = 2541865828330 + 2^2*3^26*m by ring]
    exact arm hp d10.1 d10.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The class `n = 3 mod 8` of height 48: 2 parents link the two labels. -/
theorem cls2 (k m : ℕ) (h : 46 + 162*k = 2^48*(3 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^48*(3 + 8*m)) ↔ P (1 + 2^52*(3 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^52*3 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (855945643032820 + 2^32*3^12*m) ↔ P (9*(855945643032820 + 2^32*3^12*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 855945643032820 32 12 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (855945643032820 + 2^32*3^12*m) ↔ P (317733228542 + 3^25*m) := arm hp d11.1 d11.2 (by norm_num)
  have up1 : P (9*(855945643032820 + 2^32*3^12*m) - 1) ↔ P (694882570819646 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have q2 : P (1283918464549243 + 2^31*3^13*m) ↔ P (9*(1283918464549243 + 2^31*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1283918464549243 31 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1283918464549243 + 2^31*3^13*m) ↔ P (2859599056871 + 3^27*m) := arm hp d13.1 d13.2 (by norm_num)
  have up2 : P (9*(1283918464549243 + 2^31*3^13*m) - 1) ↔ P (694882570819646 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d14.1 d14.2 (by norm_num)
  have L10 := lab_even hp 24 (3 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(3 + 8*m)) ↔ P (317733228542 + 3^25*m) := by
    rw [L10, show 1 + 3^24*(3 + 8*m) = 847288609444 + 2^3*3^24*m by ring]
    exact arm hp d15.1 d15.2 (by norm_num)
  have L20 := lab_even hp 26 (3 + 8*m)
  rw [show 2*26 = 52 by norm_num] at L20
  have L2 : P (1 + 2^52*(3 + 8*m)) ↔ P (2859599056871 + 3^27*m) := by
    rw [L20, show 1 + 3^26*(3 + 8*m) = 7625597484988 + 2^3*3^26*m by ring]
    exact arm hp d16.1 d16.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The class `n = 7 mod 8` of height 48: 2 parents link the two labels. -/
theorem cls3 (k m : ℕ) (h : 46 + 162*k = 2^48*(7 + 8*m))
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (1 + 2^48*(7 + 8*m)) ↔ P (1 + 2^52*(7 + 8*m)) := by
  have hsrc : 736 + 2592*k = 2^52*7 + 2^55*m := by
    have e : (16:ℕ)*(46 + 162*k) = 736 + 2592*k := by ring
    rw [← e, h]; ring
  have q1 : P (32875827165451 + 2^34*3^7*m) ↔ P (9*(32875827165451 + 2^34*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 32875827165451 34 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (32875827165451 + 2^34*3^7*m) ↔ P (247125844421 + 3^24*m) := arm hp d17.1 d17.2 (by norm_num)
  have up1 : P (9*(32875827165451 + 2^34*3^7*m) - 1) ↔ P (247125844408 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q2 : P (17317308136564 + 2^41*3^2*m) ↔ P (9*(17317308136564 + 2^41*3^2*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 17317308136564 41 2 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (17317308136564 + 2^41*3^2*m) ↔ P (2224132599788 + 3^26*m) := arm hp d19.1 d19.2 (by norm_num)
  have up2 : P (9*(17317308136564 + 2^41*3^2*m) - 1) ↔ P (247125844408 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have L10 := lab_even hp 24 (7 + 8*m)
  rw [show 2*24 = 48 by norm_num] at L10
  have L1 : P (1 + 2^48*(7 + 8*m)) ↔ P (247125844421 + 3^24*m) := by
    rw [L10, show 1 + 3^24*(7 + 8*m) = 1977006755368 + 2^3*3^24*m by ring]
    exact arm hp d21.1 d21.2 (by norm_num)
  have L20 := lab_even hp 26 (7 + 8*m)
  rw [show 2*26 = 52 by norm_num] at L20
  have L2 : P (1 + 2^52*(7 + 8*m)) ↔ P (2224132599788 + 3^26*m) := by
    rw [L20, show 1 + 3^26*(7 + 8*m) = 17793060798304 + 2^3*3^26*m by ring]
    exact arm hp d22.1 d22.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- **Row 314 at the original Three wallet, height 48, every physical cofactor.** -/
theorem q314_a48 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^48*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  rw [src314 hp k 48 n h]
  rcases (show n % 4 = 1 ∨ n % 8 = 3 ∨ n % 8 = 7 by clear h below hp; omega) with hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + 4*m := ⟨n/4, by clear h below hp; omega⟩
    exact cls1 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls2 hp k m h below
  · obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 8*m := ⟨n/8, by clear h below hp; omega⟩
    exact cls3 hp k m h below

end CollatzConjecture.ThreeSplit314A48
