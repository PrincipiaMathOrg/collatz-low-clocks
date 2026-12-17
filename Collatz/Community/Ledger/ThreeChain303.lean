import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet from height 50: chains that meet off the labels

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `a` as
`X_(a-1)(n) ↔ X_(a+1)(n)` with `X_G(n) := P(1 + 2^G n)`, where `272 + 432 i = 2^a n`.
The landed centre ladders buy a single parent whose two arms both run down to `1` or `2`, and
that class is exhausted below `a = 56` (`ThreeCentre303`). Here an arm is allowed to stop at any
forced value: `k` shortcut steps on `c + 2^k 3^E n` reach `T^k(c) + 3^(E + o) n` (`affine_run`),
and when `T^k(c)` is even one further step, legal because the cofactor `n` is odd, normalises the
value to `3 T^k(c) + 1 + 3^(E+o+1) n` (`meet`). Two bought parents whose arms normalise to the
SAME value `κ + 3^e n` compose, so a CHAIN of parents transports a label to a label even though
no single parent joins the two labels.

Two chains do row 303, one per parity of the height (findings note n-63f5822c4a, worker wmid):

* even heights `a = 50 + 2j`: the parents `523 + 2^24 3^(15+j) n`, `667 + 2^37 3^(7+j) n`,
  `244 + 2^29 3^(12+j) n`, `82 + 2^29 3^(11+j) n`, `91 + 2^18 3^(18+j) n`, linking
  `X_(49+2j)` to `X_(51+2j)` through `155 + 3^(29+j) n`, `7 + 3^(25+j) n`, `547 + 3^(31+j) n`,
  `1699 + 3^(32+j) n`;
* odd heights `a = 53 + 2j`: `91 + 2^37 3^(8+j) n`, `235 + 2^32 3^(12+j) n`,
  `82 + 2^40 3^(6+j) n`, `91 + 2^29 3^(13+j) n`, linking `X_(52+2j)` to `X_(54+2j)` through
  `577 + 3^(33+j) n`, `593 + 3^(33+j) n`, `5467 + 3^(35+j) n`.

Every parent is a row-224, row-303 or row-314 parent, so `rank_bottom` prices it at its value,
and each is strictly below the source at EVERY height: raising the height by two multiplies the
source slope by four and the parent slope by three, which is the `ThreeOriginalPrices.gap`
recurrence `K 3^F < 4^F` (`keygen`, one instance per parent). So `q303_even` covers every even
`a ≥ 50` and `q303_odd` every odd `a ≥ 53`, with no upper bound; `q303_chain303` collects them.
At `a = 48` and at `a = 51` the price of every parent of these two chains fails, and the
cofactor-uniform class is exhausted there (computed, note n-63f5822c4a).
Landed before: `a ≥ 74` (`ThreeOriginalPrices.q303_original`), `a ≥ 56` (`ThreeCentre303`).
No rank change, no Low0, no new tariff. -/

namespace CollatzConjecture.ThreeChain303
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`. For each parent centre `c` the lower word is `c`
itself and the upper word is `9c - 1`; `oddc` counts the odd letters. -/

set_option maxRecDepth 8000 in
theorem r523_24 : shortcutStep^[24] 523 = 155 ∧ oddc 24 523 = 14 := by decide
set_option maxRecDepth 8000 in
theorem u523_24 : shortcutStep^[24] 4706 = 2 ∧ oddc 24 4706 = 8 := by decide
set_option maxRecDepth 8000 in
theorem r667_37 : shortcutStep^[37] 667 = 155 ∧ oddc 37 667 = 22 := by decide
set_option maxRecDepth 8000 in
theorem u667_37 : shortcutStep^[37] 6002 = 2 ∧ oddc 37 6002 = 15 := by decide
set_option maxRecDepth 8000 in
theorem r244_29 : shortcutStep^[29] 244 = 2 ∧ oddc 29 244 = 12 := by decide
set_option maxRecDepth 8000 in
theorem u244_29 : shortcutStep^[29] 2195 = 182 ∧ oddc 29 2195 = 16 := by decide
set_option maxRecDepth 8000 in
theorem r82_29 : shortcutStep^[29] 82 = 566 ∧ oddc 29 82 = 20 := by decide
set_option maxRecDepth 8000 in
theorem u82_29 : shortcutStep^[29] 737 = 182 ∧ oddc 29 737 = 17 := by decide
set_option maxRecDepth 8000 in
theorem r91_18 : shortcutStep^[18] 91 = 566 ∧ oddc 18 91 = 13 := by decide
set_option maxRecDepth 8000 in
theorem u91_18 : shortcutStep^[18] 818 = 7 ∧ oddc 18 818 = 7 := by decide
set_option maxRecDepth 8000 in
theorem r91_37 : shortcutStep^[37] 91 = 577 ∧ oddc 37 91 = 25 := by decide
set_option maxRecDepth 8000 in
theorem u91_37 : shortcutStep^[37] 818 = 1 ∧ oddc 37 818 = 16 := by decide
set_option maxRecDepth 8000 in
theorem r235_32 : shortcutStep^[32] 235 = 593 ∧ oddc 32 235 = 21 := by decide
set_option maxRecDepth 8000 in
theorem u235_32 : shortcutStep^[32] 2114 = 577 ∧ oddc 32 2114 = 19 := by decide
set_option maxRecDepth 8000 in
theorem r82_40 : shortcutStep^[40] 82 = 1822 ∧ oddc 40 82 = 28 := by decide
set_option maxRecDepth 8000 in
theorem u82_40 : shortcutStep^[40] 737 = 593 ∧ oddc 40 737 = 25 := by decide
set_option maxRecDepth 8000 in
theorem r91_29 : shortcutStep^[29] 91 = 1822 ∧ oddc 29 91 = 21 := by decide
set_option maxRecDepth 8000 in
theorem u91_29 : shortcutStep^[29] 818 = 1 ∧ oddc 29 818 = 12 := by decide

/-! ## Arithmetic -/

/-- Residues of a parent `c + 2^S 3^E n` with `S ≥ 5`, `E ≥ 2`: it sits in the same row as its
centre and keeps `c % 9`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 144 = c % 144
      ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]
  exact ⟨by omega, by omega, by omega⟩

/-- `3^E n` is odd when `n` is. -/
theorem pow3_odd (E n : ℕ) (hn : n % 2 = 1) : (3^E*n) % 2 = 1 := by
  induction E with
  | zero => simpa using hn
  | succ E ih =>
    have e : (3:ℕ)^(E+1)*n = 3*(3^E*n) := by ring
    rw [e]; omega

/-- **The price recurrence, at every height.** From `3^A < 2^B` (packaged as a `gap` base) the
inequality `3^(A+j) + 1 ≤ 2^(B+2j)` holds for every `j`: the parent slope triples while the
source slope quadruples. -/
theorem keygen (K F0 s A B : ℕ) (hK : K*3^F0 < 4^F0) (hA : K*3^F0 = 2^s*3^A)
    (hB : 2*F0 = s + B) (j : ℕ) : 3^(A+j) + 1 ≤ 2^(B+2*j) := by
  have g := gap K F0 (F0+j) hK (by omega)
  have e1 : K*3^(F0+j) = 2^s*3^(A+j) := by
    rw [pow_add, show K*(3^F0*3^j) = (K*3^F0)*3^j by ring, hA, pow_add]; ring
  have e2 : (4:ℕ)^(F0+j) = 2^s*2^(B+2*j) := by
    rw [show (4:ℕ)^(F0+j) = 2^(2*(F0+j)) by rw [pow_mul]; norm_num, ← pow_add,
      show s + (B+2*j) = 2*(F0+j) by omega]
  rw [e1, e2] at g
  have h2 : (3:ℕ)^(A+j) < 2^(B+2*j) := Nat.lt_of_mul_lt_mul_left g
  omega

/-- The linear price step, for every cofactor `n ≥ 1` at once. -/
theorem pay (s d C E n : ℕ) (hn : 1 ≤ n) (hC : C ≤ 2^s) (hkey : 3^E + 1 ≤ 2^d) :
    C + 2^s*3^E*n < 2^s*2^d*n + 1 := by
  have hZ : 2^s ≤ 2^s*n := Nat.le_mul_of_pos_right _ hn
  have h1 : (3^E + 1)*(2^s*n) ≤ 2^d*(2^s*n) := Nat.mul_le_mul_right _ hkey
  have e1 : (3^E + 1)*(2^s*n) = 2^s*3^E*n + 2^s*n := by ring
  have e2 : (2:ℕ)^d*(2^s*n) = 2^s*2^d*n := by ring
  rw [e1, e2] at h1
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-! ## Arms -/

/-- One shortcut step on an odd value, read as a normalisation: `P u ↔ P (3u+1)`. -/
theorem meet (u : ℕ) (hu : u % 2 = 1) : P u ↔ P (3*u + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 1 + 2*k := ⟨u/2, by omega⟩
  have h1 := hp (1 + 2*k)
  rw [step_one_two] at h1
  have h2 := hp (4 + 2*(3*k))
  rw [step_even_add 4 (3*k) (by decide), show shortcutStep 4 = 2 by decide] at h2
  rw [show 3*(1 + 2*k) + 1 = 4 + 2*(3*k) by ring]
  exact h1.trans h2.symm

/-- An arm whose forced word ends at an ODD value `v`: the parent is `P`-equivalent to
`v + 3^(E+o) n` with no parity assumption on `n`. -/
theorem arm_odd {c k o v E D n : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hD : E + o = D) : P (c + 2^k*3^E*n) ↔ P (v + 3^D*n) := by
  have h1 : c + 2^k*3^E*n = c + 2^k*(3^E*n) := by ring
  rw [h1, affine_run hp k, hr, ho, show (3:ℕ)^o*(3^E*n) = 3^(E+o)*n by ring, hD]

/-- An arm whose forced word ends at an EVEN value `v`: one further step, legal because `n` is
odd, normalises it to `3v + 1 + 3^(E+o+1) n`. -/
theorem arm_even {c k o v K E D n : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o)
    (hv : v % 2 = 0) (hk : 3*v + 1 = K) (hD : E + o + 1 = D) (hn : n % 2 = 1) :
    P (c + 2^k*3^E*n) ↔ P (K + 3^D*n) := by
  rw [arm_odd hp hr ho (rfl : E + o = E + o)]
  have hm := pow3_odd (E+o) n hn
  have hodd : (v + 3^(E+o)*n) % 2 = 1 := by omega
  rw [meet hp _ hodd, show 3*(v + 3^(E+o)*n) + 1 = 3*v + 1 + 3^(E+o+1)*n by ring, hk, hD]

/-- The upper arm `9b - 1` of a parent `b = c + 2^k 3^E n`, odd end. -/
theorem up_odd {c u k o v E D n : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hD : E + 2 + o = D) :
    P (9*(c + 2^k*3^E*n) - 1) ↔ P (v + 3^D*n) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*n) = 2^k*3^(E+2)*n by ring,
    arm_odd hp hr ho (rfl : E + 2 + o = E + 2 + o), hD]

/-- The upper arm `9b - 1`, even end. -/
theorem up_even {c u k o v K E D n : ℕ} (hc : 1 ≤ c) (hu : 9*c - 1 = u)
    (hr : shortcutStep^[k] u = v) (ho : oddc k u = o) (hv : v % 2 = 0) (hk : 3*v + 1 = K)
    (hD : E + 2 + o + 1 = D) (hn : n % 2 = 1) :
    P (9*(c + 2^k*3^E*n) - 1) ↔ P (K + 3^D*n) := by
  rw [ninefold c _ hc, hu, show 9*(2^k*3^E*n) = 2^k*3^(E+2)*n by ring,
    arm_even hp hr ho hv hk (rfl : E + 2 + o + 1 = E + 2 + o + 1) hn, hD]

/-! ## Labels -/

/-- The even grade `2g`, normalised: `X_(2g)(n) ↔ P(1 + 3^g n)`. -/
theorem lab_even (g n : ℕ) : P (1 + 2^(2*g)*n) ↔ P (1 + 3^g*n) := by
  have h1 := grade_transport hp g 0 n
  rw [show (0:ℕ) + 2*g = 2*g by ring, show (2:ℕ)^0*3^g*n = 3^g*n by ring] at h1
  exact h1.symm

/-- The odd grade `2g+1`, normalised: `X_(2g+1)(n) ↔ P(7 + 3^(g+2) n)` for odd `n`. -/
theorem lab_odd (g n : ℕ) (hn : n % 2 = 1) : P (1 + 2^(2*g+1)*n) ↔ P (7 + 3^(g+2)*n) := by
  have t1 : P (1 + 2^1*3^g*n) ↔ P (1 + 2^(2*g+1)*n) := by
    have h1 := grade_transport hp g 1 n
    rw [show (1:ℕ) + 2*g = 2*g+1 by ring] at h1
    exact h1
  have t2 : P (1 + 2^1*3^g*n) ↔ P (2 + 3^(g+1)*n) := by
    rw [show (1:ℕ) + 2^1*3^g*n = 1 + 2*(3^g*n) by ring, hp (1 + 2*(3^g*n)), step_one_two,
      show (2:ℕ) + 3*(3^g*n) = 2 + 3^(g+1)*n by ring]
  have t3 : P (2 + 3^(g+1)*n) ↔ P (7 + 3^(g+2)*n) := by
    have hm := pow3_odd (g+1) n hn
    have hodd : (2 + 3^(g+1)*n) % 2 = 1 := by omega
    rw [meet hp _ hodd, show 3*(2 + 3^(g+1)*n) + 1 = 7 + 3^(g+2)*n by ring]
  exact t1.symm.trans (t2.trans t3)

/-! ## Buying one parent -/

/-- A parent of a row, `1 mod 9`, strictly below the source `91 + 144 i` at every height: the
callback `below` pays for it. -/
theorem buy {i a n c S E d : ℕ} (hn : 1 ≤ n) (h : 272 + 432*i = 2^a*n) (had : S + d = a)
    (hbot : Bottom (c + 2^S*3^E*n)) (h9 : (c + 2^S*3^E*n) % 9 = 1) (hc0 : 0 < c)
    (hC : 3*c ≤ 2^S) (hkey : 3^(E+1) + 1 ≤ 2^d)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (c + 2^S*3^E*n) ↔ P (9*(c + 2^S*3^E*n) - 1) := by
  apply below _ (Nat.lt_of_lt_of_le hc0 (Nat.le_add_right _ _)) h9
  rw [rank_bottom _ hbot, rank_bottom (91 + 144*i) (Or.inr (Or.inl (by omega)))]
  have pp := pay S d (3*c) (E+1) n hn hC hkey
  have e1 : (2:ℕ)^S*2^d*n = 2^a*n := by rw [← pow_add, had]
  have e2 : (2:ℕ)^S*3^(E+1)*n = 3*(2^S*3^E*n) := by rw [pow_succ]; ring
  rw [e1, e2, ← h] at pp
  obtain ⟨A, hA⟩ : ∃ A, (2:ℕ)^S*3^E*n = A := ⟨_, rfl⟩
  rw [hA] at pp ⊢
  omega

/-! ## The two chains -/

/-- **The even family of row 303, price free.** The 5 bought parents link the label
`X_(49+2j)` to `X_(51+2j)` through meeting forms that are not labels. -/
theorem chain_even (j n : ℕ) (hn2 : n % 2 = 1)
    (qe1 : P (523 + 2^24*3^(15+j)*n) ↔ P (9*(523 + 2^24*3^(15+j)*n) - 1))
    (qe2 : P (667 + 2^37*3^(7+j)*n) ↔ P (9*(667 + 2^37*3^(7+j)*n) - 1))
    (qe3 : P (244 + 2^29*3^(12+j)*n) ↔ P (9*(244 + 2^29*3^(12+j)*n) - 1))
    (qe4 : P (82 + 2^29*3^(11+j)*n) ↔ P (9*(82 + 2^29*3^(11+j)*n) - 1))
    (qe5 : P (91 + 2^18*3^(18+j)*n) ↔ P (9*(91 + 2^18*3^(18+j)*n) - 1))
    : P (1 + 2^(49+2*j)*n) ↔ P (1 + 2^(51+2*j)*n) := by
  have L1 : P (1 + 2^(49+2*j)*n) ↔ P (7 + 3^(26+j)*n) := by
    have h1 := lab_odd hp (24+j) n hn2
    rw [show 2*(24+j)+1 = 49+2*j by ring, show 24+j+2 = 26+j by ring] at h1
    exact h1
  have L2 : P (1 + 2^(51+2*j)*n) ↔ P (7 + 3^(27+j)*n) := by
    have h2 := lab_odd hp (25+j) n hn2
    rw [show 2*(25+j)+1 = 51+2*j by ring, show 25+j+2 = 27+j by ring] at h2
    exact h2
  have loe1 : P (523 + 2^24*3^(15+j)*n) ↔ P (155 + 3^(29+j)*n) :=
    arm_odd hp r523_24.1 r523_24.2 (by omega)
  have upe1 : P (9*(523 + 2^24*3^(15+j)*n) - 1) ↔ P (7 + 3^(26+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u523_24.1 u523_24.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe2 : P (667 + 2^37*3^(7+j)*n) ↔ P (155 + 3^(29+j)*n) :=
    arm_odd hp r667_37.1 r667_37.2 (by omega)
  have upe2 : P (9*(667 + 2^37*3^(7+j)*n) - 1) ↔ P (7 + 3^(25+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u667_37.1 u667_37.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe3 : P (244 + 2^29*3^(12+j)*n) ↔ P (7 + 3^(25+j)*n) :=
    arm_even hp r244_29.1 r244_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe3 : P (9*(244 + 2^29*3^(12+j)*n) - 1) ↔ P (547 + 3^(31+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u244_29.1 u244_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe4 : P (82 + 2^29*3^(11+j)*n) ↔ P (1699 + 3^(32+j)*n) :=
    arm_even hp r82_29.1 r82_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe4 : P (9*(82 + 2^29*3^(11+j)*n) - 1) ↔ P (547 + 3^(31+j)*n) :=
    up_even hp (by norm_num) (by norm_num) u82_29.1 u82_29.2 (by norm_num)
      (by norm_num) (by omega) hn2
  have loe5 : P (91 + 2^18*3^(18+j)*n) ↔ P (1699 + 3^(32+j)*n) :=
    arm_even hp r91_18.1 r91_18.2 (by norm_num) (by norm_num) (by omega) hn2
  have upe5 : P (9*(91 + 2^18*3^(18+j)*n) - 1) ↔ P (7 + 3^(27+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_18.1 u91_18.2 (by omega)
  exact L1.trans (((upe1.symm.trans (qe1.symm.trans loe1)).trans
    ((loe2.symm.trans (qe2.trans upe2)).trans
    ((loe3.symm.trans (qe3.trans upe3)).trans
    ((upe4.symm.trans (qe4.symm.trans loe4)).trans
    ((loe5.symm.trans (qe5.trans upe5))))))).trans L2.symm)

/-- **The odd family of row 303, price free.** The 4 bought parents link the label
`X_(52+2j)` to `X_(54+2j)` through meeting forms that are not labels. -/
theorem chain_odd (j n : ℕ) (hn2 : n % 2 = 1)
    (qo1 : P (91 + 2^37*3^(8+j)*n) ↔ P (9*(91 + 2^37*3^(8+j)*n) - 1))
    (qo2 : P (235 + 2^32*3^(12+j)*n) ↔ P (9*(235 + 2^32*3^(12+j)*n) - 1))
    (qo3 : P (82 + 2^40*3^(6+j)*n) ↔ P (9*(82 + 2^40*3^(6+j)*n) - 1))
    (qo4 : P (91 + 2^29*3^(13+j)*n) ↔ P (9*(91 + 2^29*3^(13+j)*n) - 1))
    : P (1 + 2^(52+2*j)*n) ↔ P (1 + 2^(54+2*j)*n) := by
  have L1 : P (1 + 2^(52+2*j)*n) ↔ P (1 + 3^(26+j)*n) := by
    have h1 := lab_even hp (26+j) n
    rw [show 2*(26+j) = 52+2*j by ring] at h1; exact h1
  have L2 : P (1 + 2^(54+2*j)*n) ↔ P (1 + 3^(27+j)*n) := by
    have h2 := lab_even hp (27+j) n
    rw [show 2*(27+j) = 54+2*j by ring] at h2; exact h2
  have loo1 : P (91 + 2^37*3^(8+j)*n) ↔ P (577 + 3^(33+j)*n) :=
    arm_odd hp r91_37.1 r91_37.2 (by omega)
  have upo1 : P (9*(91 + 2^37*3^(8+j)*n) - 1) ↔ P (1 + 3^(26+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_37.1 u91_37.2 (by omega)
  have loo2 : P (235 + 2^32*3^(12+j)*n) ↔ P (593 + 3^(33+j)*n) :=
    arm_odd hp r235_32.1 r235_32.2 (by omega)
  have upo2 : P (9*(235 + 2^32*3^(12+j)*n) - 1) ↔ P (577 + 3^(33+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u235_32.1 u235_32.2 (by omega)
  have loo3 : P (82 + 2^40*3^(6+j)*n) ↔ P (5467 + 3^(35+j)*n) :=
    arm_even hp r82_40.1 r82_40.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo3 : P (9*(82 + 2^40*3^(6+j)*n) - 1) ↔ P (593 + 3^(33+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u82_40.1 u82_40.2 (by omega)
  have loo4 : P (91 + 2^29*3^(13+j)*n) ↔ P (5467 + 3^(35+j)*n) :=
    arm_even hp r91_29.1 r91_29.2 (by norm_num) (by norm_num) (by omega) hn2
  have upo4 : P (9*(91 + 2^29*3^(13+j)*n) - 1) ↔ P (1 + 3^(27+j)*n) :=
    up_odd hp (by norm_num) (by norm_num) u91_29.1 u91_29.2 (by omega)
  exact L1.trans (((upo1.symm.trans (qo1.symm.trans loo1)).trans
    ((upo2.symm.trans (qo2.symm.trans loo2)).trans
    ((upo3.symm.trans (qo3.symm.trans loo3)).trans
    ((loo4.symm.trans (qo4.trans upo4)))))).trans L2.symm)

/-- **Row 303 at the original wallet, the even heights from 50.** -/
theorem q303_even (i j n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^(50+2*j)*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 1 ≤ n := by omega
  have qe1 : P (523 + 2^24*3^(15+j)*n) ↔ P (9*(523 + 2^24*3^(15+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 523 24 (15+j) n (by norm_num) (by omega)
    have ke1 : 3^(15+j+1) + 1 ≤ 2^(26+2*j) := by
      have h := keygen 36 14 2 16 26 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 16+j = 15+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ke1 below
  have qe2 : P (667 + 2^37*3^(7+j)*n) ↔ P (9*(667 + 2^37*3^(7+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 667 37 (7+j) n (by norm_num) (by omega)
    have ke2 : 3^(7+j+1) + 1 ≤ 2^(13+2*j) := by
      have h := keygen 6 7 1 8 13 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 8+j = 7+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ke2 below
  have qe3 : P (244 + 2^29*3^(12+j)*n) ↔ P (9*(244 + 2^29*3^(12+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 244 29 (12+j) n (by norm_num) (by omega)
    have ke3 : 3^(12+j+1) + 1 ≤ 2^(21+2*j) := by
      have h := keygen 18 11 1 13 21 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 13+j = 12+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) ke3 below
  have qe4 : P (82 + 2^29*3^(11+j)*n) ↔ P (9*(82 + 2^29*3^(11+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 82 29 (11+j) n (by norm_num) (by omega)
    have ke4 : 3^(11+j+1) + 1 ≤ 2^(21+2*j) := by
      have h := keygen 6 11 1 12 21 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 12+j = 11+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) ke4 below
  have qe5 : P (91 + 2^18*3^(18+j)*n) ↔ P (9*(91 + 2^18*3^(18+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 91 18 (18+j) n (by norm_num) (by omega)
    have ke5 : 3^(18+j+1) + 1 ≤ 2^(32+2*j) := by
      have h := keygen 36 17 2 19 32 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 19+j = 18+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ke5 below
  rw [src303 hp i (50+2*j) n (by omega) h,
    show 50+2*j-1 = 49+2*j by omega, show 50+2*j+1 = 51+2*j by omega]
  exact chain_even hp j n hn2 qe1 qe2 qe3 qe4 qe5

/-- **Row 303 at the original wallet, the odd heights from 53.** -/
theorem q303_odd (i j n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^(53+2*j)*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 1 ≤ n := by omega
  have qo1 : P (91 + 2^37*3^(8+j)*n) ↔ P (9*(91 + 2^37*3^(8+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 91 37 (8+j) n (by norm_num) (by omega)
    have ko1 : 3^(8+j+1) + 1 ≤ 2^(16+2*j) := by
      have h := keygen 4 9 2 9 16 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 9+j = 8+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ko1 below
  have qo2 : P (235 + 2^32*3^(12+j)*n) ↔ P (9*(235 + 2^32*3^(12+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 235 32 (12+j) n (by norm_num) (by omega)
    have ko2 : 3^(12+j+1) + 1 ≤ 2^(21+2*j) := by
      have h := keygen 18 11 1 13 21 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 13+j = 12+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ko2 below
  have qo3 : P (82 + 2^40*3^(6+j)*n) ↔ P (9*(82 + 2^40*3^(6+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 82 40 (6+j) n (by norm_num) (by omega)
    have ko3 : 3^(6+j+1) + 1 ≤ 2^(13+2*j) := by
      have h := keygen 2 7 1 7 13 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 7+j = 6+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) ko3 below
  have qo4 : P (91 + 2^29*3^(13+j)*n) ↔ P (9*(91 + 2^29*3^(13+j)*n) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 91 29 (13+j) n (by norm_num) (by omega)
    have ko4 : 3^(13+j+1) + 1 ≤ 2^(24+2*j) := by
      have h := keygen 12 13 2 14 24 (by norm_num) (by norm_num) (by norm_num) j
      rw [show 14+j = 13+j+1 by ring] at h; exact h
    exact buy hp hn h (by omega) (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) ko4 below
  rw [src303 hp i (53+2*j) n (by omega) h,
    show 53+2*j-1 = 52+2*j by omega, show 53+2*j+1 = 54+2*j by omega]
  exact chain_odd hp j n hn2 qo1 qo2 qo3 qo4

/-- **Row 303 at the original wallet for every height `a ≥ 52`, and for `a = 50`.** -/
theorem q303_chain303 (i a n : ℕ) (hn2 : n % 2 = 1) (ha : 52 ≤ a ∨ a = 50)
    (h : 272 + 432*i = 2^a*n) (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with hpar | hpar
  · obtain ⟨j, hj⟩ : ∃ j, a = 50 + 2*j := ⟨(a - 50)/2, by omega⟩
    subst hj; exact q303_even hp i j n hn2 h below
  · obtain ⟨j, hj⟩ : ∃ j, a = 53 + 2*j := ⟨(a - 53)/2, by omega⟩
    subst hj; exact q303_odd hp i j n hn2 h below

end CollatzConjecture.ThreeChain303
