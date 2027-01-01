import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet, height 41, by a PHYSICAL cofactor split

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `41` as
`X_40(n) ↔ X_42(n)`, `X_G(n) := P(1 + 2^G n)`. No chain of parents uniform in the odd cofactor
`n` exists at this height, and none with ternary exponent `eps ≥ 2` on the dyadic classes either
(computed, exhausted: wmid, notes n-63f5822c4a / n-472938306b). What does close the height is the
PHYSICAL congruence of the cofactor: the source equation `272 + 432 i = 2^41 n` forces
`2^41 n = 2 mod 27`, hence `n = 22 mod 27` (multiply by `lam = 11`: `lam*(272 + 432 i) =
(27*895898363373 + 1) n`, and `27` divides `lam*432`). Helpers with `eps = 0` or `1` are `1 mod 9` exactly on
that residue, so they become admissible.

The file therefore writes `n = 22 + 27 q` first, then splits `q` into the 8 dyadic classes
`q = tau mod 2^t` below, which partition the admissible `q` (`n` odd fixes the parity of `q`).
On a class every shortcut word is forced for `t` extra steps, so an arm may meet the label orbit
`t` steps late: with `q = tau + 2^t m` a parent `c + 2^mu 3^eps n` becomes
`(c + 2^mu 3^eps (22 + 27 tau)) + 2^(mu+t) 3^(eps+3) m`, whose centre is a numeral `1 mod 9` and
whose ternary exponent is at least 3, so `facts` applies and `affine_run` (`arm`, `up`) sends its
two arms to `w + 3^D m`. The labels normalise the same way (`lab_even`, `lab_odd`, then `arm`).
Two parents compose when their normal forms agree, so each class is one `Iff.trans` composition,
and `m` needs no parity.

Every parent is a row-224, row-303 or row-314 parent (`Bottom`), is `1 mod 9`, and is strictly
below the source on its whole class: the price splits into a constant term and a slope, both
numerals here (`buyC`). Certificates: wmid's `wmid_physclasses_303_41*.json`; this file was
re-verified in exact integers before Lean (every arm normal form, the label join by direct `T`
iteration, every price and rank, 84 cofactors per class, all of them real sources).
No rank change, no Low0, no new tariff.
-/

namespace CollatzConjecture.ThreeSplit303A41
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## The forced words, checked by `decide`: `84` runs on the class centres -/

set_option maxRecDepth 8000 in
theorem d1 : shortcutStep^[20] 98425390104946 = 615853294829 ∧ oddc 20 98425390104946 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d2 : shortcutStep^[20] 885828510944513 = 16628038960382 ∧ oddc 20 885828510944513 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d3 : shortcutStep^[29] 23042432434258 = 16628038960382 ∧ oddc 29 23042432434258 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d4 : shortcutStep^[29] 207381891908321 = 49884116881139 ∧ oddc 29 207381891908321 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d5 : shortcutStep^[29] 69127297302772 = 68428143872 ∧ oddc 29 69127297302772 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d6 : shortcutStep^[29] 622145675724947 = 49884116881139 ∧ oddc 29 622145675724947 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d7 : shortcutStep^[39] 10788957847819 = 281597300 ∧ oddc 39 10788957847819 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d8 : shortcutStep^[39] 97100620630370 = 68428143872 ∧ oddc 39 97100620630370 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d9 : shortcutStep^[29] 31608274843 = 281597300 ∧ oddc 29 31608274843 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d10 : shortcutStep^[29] 284474473586 = 281597299 ∧ oddc 29 284474473586 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d11 : shortcutStep^[26] 11853103060 = 205284431609 ∧ oddc 26 11853103060 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d12 : shortcutStep^[26] 106677927539 = 281597299 ∧ oddc 26 106677927539 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d13 : shortcutStep^[3] 547425150958 = 615853294829 ∧ oddc 3 547425150958 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d14 : shortcutStep^[3] 1642275452872 = 205284431609 ∧ oddc 3 1642275452872 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d15 : shortcutStep^[41] 20203526160532 = 1186475248 ∧ oddc 41 20203526160532 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d16 : shortcutStep^[41] 181831735444787 = 96104495054 ∧ oddc 41 181831735444787 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d17 : shortcutStep^[37] 1262720385163 = 1186475248 ∧ oddc 37 1262720385163 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d18 : shortcutStep^[37] 11364483466466 = 1186475249 ∧ oddc 37 11364483466466 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d19 : shortcutStep^[40] 10101763080523 = 1186475249 ∧ oddc 40 10101763080523 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d20 : shortcutStep^[40] 90915867724706 = 3559425743 ∧ oddc 40 90915867724706 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d21 : shortcutStep^[40] 10101763080235 = 3559425743 ∧ oddc 40 10101763080235 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d22 : shortcutStep^[40] 90915867722114 = 630541592042732 ∧ oddc 40 90915867722114 = 27 := by decide
set_option maxRecDepth 8000 in
theorem d23 : shortcutStep^[22] 20479168217179 = 630541592042732 ∧ oddc 22 20479168217179 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d24 : shortcutStep^[22] 184312513954610 = 96104495053 ∧ oddc 22 184312513954610 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d25 : shortcutStep^[4] 170852435650 = 96104495054 ∧ oddc 4 170852435650 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d26 : shortcutStep^[4] 512557306948 = 96104495053 ∧ oddc 4 512557306948 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d27 : shortcutStep^[36] 1138166332939 = 173249599925 ∧ oddc 36 1138166332939 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d28 : shortcutStep^[36] 10243496996450 = 19249955540 ∧ oddc 36 10243496996450 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d29 : shortcutStep^[17] 128188293067 = 2138883950 ∧ oddc 17 128188293067 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d30 : shortcutStep^[17] 1153694637602 = 19249955540 ∧ oddc 17 1153694637602 = 7 := by decide
set_option maxRecDepth 8000 in
theorem d31 : shortcutStep^[43] 145685290680532 = 2138883950 ∧ oddc 43 145685290680532 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d32 : shortcutStep^[43] 1311167616124787 = 57749866643 ∧ oddc 43 1311167616124787 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d33 : shortcutStep^[40] 54631984005163 = 57749866643 ∧ oddc 40 54631984005163 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d34 : shortcutStep^[40] 491687856046466 = 1136690625106831 ∧ oddc 40 491687856046466 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d35 : shortcutStep^[22] 110754685255771 = 1136690625106831 ∧ oddc 22 110754685255771 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d36 : shortcutStep^[22] 996792167301938 = 1559246399324 ∧ oddc 22 996792167301938 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d37 : shortcutStep^[4] 923997866266 = 173249599925 ∧ oddc 4 923997866266 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d38 : shortcutStep^[4] 2771993598796 = 1559246399324 ∧ oddc 4 2771993598796 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d39 : shortcutStep^[41] 86998857547924 = 5109107699 ∧ oddc 41 86998857547924 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d40 : shortcutStep^[41] 782989717931315 = 137945907865 ∧ oddc 41 782989717931315 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d41 : shortcutStep^[39] 7249904795035 = 5109107699 ∧ oddc 39 7249904795035 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d42 : shortcutStep^[39] 65249143155314 = 413837723560 ∧ oddc 39 65249143155314 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d43 : shortcutStep^[29] 573478797259 = 413837723594 ∧ oddc 29 573478797259 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d44 : shortcutStep^[29] 5161309175330 = 413837723560 ∧ oddc 29 5161309175330 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d45 : shortcutStep^[4] 735711508612 = 137945907865 ∧ oddc 4 735711508612 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d46 : shortcutStep^[4] 2207134525834 = 413837723594 ∧ oddc 4 2207134525834 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d47 : shortcutStep^[41] 176059299397780 = 31017852902 ∧ oddc 41 176059299397780 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d48 : shortcutStep^[41] 1584533694580019 = 837482028317 ∧ oddc 41 1584533694580019 = 19 := by decide
set_option maxRecDepth 8000 in
theorem d49 : shortcutStep^[39] 44014824849547 = 31017852901 ∧ oddc 39 44014824849547 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d50 : shortcutStep^[39] 396133423645922 = 31017852902 ∧ oddc 39 396133423645922 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d51 : shortcutStep^[40] 88029649698859 = 31017852901 ∧ oddc 40 88029649698859 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d52 : shortcutStep^[40] 792266847289730 = 1831573195926272 ∧ oddc 40 792266847289730 = 26 := by decide
set_option maxRecDepth 8000 in
theorem d53 : shortcutStep^[22] 178461323034715 = 1831573195926272 ∧ oddc 22 178461323034715 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d54 : shortcutStep^[22] 1606151907312434 = 2512446084947 ∧ oddc 22 1606151907312434 = 8 := by decide
set_option maxRecDepth 8000 in
theorem d55 : shortcutStep^[4] 1488856939228 = 837482028317 ∧ oddc 4 1488856939228 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d56 : shortcutStep^[4] 4466570817682 = 2512446084947 ∧ oddc 4 4466570817682 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d57 : shortcutStep^[32] 85630909780 = 69517763995 ∧ oddc 32 85630909780 = 20 := by decide
set_option maxRecDepth 8000 in
theorem d58 : shortcutStep^[32] 770678188019 = 858243995 ∧ oddc 32 770678188019 = 14 := by decide
set_option maxRecDepth 8000 in
theorem d59 : shortcutStep^[25] 6020923348 = 23172587999 ∧ oddc 25 6020923348 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d60 : shortcutStep^[25] 54188310131 = 858243995 ∧ oddc 25 54188310131 = 12 := by decide
set_option maxRecDepth 8000 in
theorem d61 : shortcutStep^[40] 65764539236395 = 23172587999 ∧ oddc 40 65764539236395 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d62 : shortcutStep^[40] 591880853127554 = 456106049571104 ∧ oddc 40 591880853127554 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d63 : shortcutStep^[25] 118509835124818 = 152035349857040 ∧ oddc 25 118509835124818 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d64 : shortcutStep^[25] 1066588516123361 = 456106049571104 ∧ oddc 25 1066588516123361 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d65 : shortcutStep^[14] 126553227254875 = 152035349857040 ∧ oddc 14 126553227254875 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d66 : shortcutStep^[14] 1138979045293874 = 5630938883594 ∧ oddc 14 1138979045293874 = 4 := by decide
set_option maxRecDepth 8000 in
theorem d67 : shortcutStep^[4] 1112284223920 = 69517763995 ∧ oddc 4 1112284223920 = 0 := by decide
set_option maxRecDepth 8000 in
theorem d68 : shortcutStep^[4] 3336852671758 = 5630938883594 ∧ oddc 4 3336852671758 = 3 := by decide
set_option maxRecDepth 8000 in
theorem d69 : shortcutStep^[35] 331786223515 = 101007785618 ∧ oddc 35 331786223515 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d70 : shortcutStep^[35] 2986076011634 = 3741029096 ∧ oddc 35 2986076011634 = 16 := by decide
set_option maxRecDepth 8000 in
theorem d71 : shortcutStep^[26] 157468852180 = 303023356850 ∧ oddc 26 157468852180 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d72 : shortcutStep^[26] 1417219669619 = 3741029096 ∧ oddc 26 1417219669619 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d73 : shortcutStep^[5] 359138793304 = 101007785618 ∧ oddc 5 359138793304 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d74 : shortcutStep^[5] 1077416379910 = 303023356850 ∧ oddc 5 1077416379910 = 2 := by decide
set_option maxRecDepth 8000 in
theorem d75 : shortcutStep^[33] 143612968276 = 174884030113 ∧ oddc 33 143612968276 = 21 := by decide
set_option maxRecDepth 8000 in
theorem d76 : shortcutStep^[33] 1292516714483 = 239895788 ∧ oddc 33 1292516714483 = 13 := by decide
set_option maxRecDepth 8000 in
theorem d77 : shortcutStep^[26] 10097786836 = 19431558902 ∧ oddc 26 10097786836 = 17 := by decide
set_option maxRecDepth 8000 in
theorem d78 : shortcutStep^[26] 90880081523 = 239895788 ∧ oddc 26 90880081523 = 11 := by decide
set_option maxRecDepth 8000 in
theorem d79 : shortcutStep^[41] 110294760161323 = 19431558902 ∧ oddc 41 110294760161323 = 18 := by decide
set_option maxRecDepth 8000 in
theorem d80 : shortcutStep^[41] 992652841451906 = 382471373856539 ∧ oddc 41 992652841451906 = 25 := by decide
set_option maxRecDepth 8000 in
theorem d81 : shortcutStep^[23] 223599081554011 = 382471373856539 ∧ oddc 23 223599081554011 = 15 := by decide
set_option maxRecDepth 8000 in
theorem d82 : shortcutStep^[23] 2012391733986098 = 4721868813044 ∧ oddc 23 2012391733986098 = 9 := by decide
set_option maxRecDepth 8000 in
theorem d83 : shortcutStep^[5] 1865429654536 = 174884030113 ∧ oddc 5 1865429654536 = 1 := by decide
set_option maxRecDepth 8000 in
theorem d84 : shortcutStep^[5] 5596288963606 = 4721868813044 ∧ oddc 5 5596288963606 = 3 := by decide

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

/-- The physical class `n = 157 mod 216` of height 41 (`q = 5 mod 8` in `n = 22 + 27 q`):
6 parents link the two labels. -/
theorem cls1 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(5 + 8*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(5 + 8*m))) ↔ P (1 + 2^42*(22 + 27*(5 + 8*m))) := by
  have hsrc : 272 + 432*i = 2^41*157 + 2^44*27*m := by rw [h]; ring
  have q1 : P (98425390104946 + 2^20*3^17*m) ↔ P (9*(98425390104946 + 2^20*3^17*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 98425390104946 20 17 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (98425390104946 + 2^20*3^17*m) ↔ P (615853294829 + 3^25*m) := arm hp d1.1 d1.2 (by norm_num)
  have up1 : P (9*(98425390104946 + 2^20*3^17*m) - 1) ↔ P (16628038960382 + 3^28*m) :=
    up hp (by norm_num) (by norm_num) d2.1 d2.2 (by norm_num)
  have q2 : P (23042432434258 + 2^29*3^10*m) ↔ P (9*(23042432434258 + 2^29*3^10*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 23042432434258 29 10 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (23042432434258 + 2^29*3^10*m) ↔ P (16628038960382 + 3^28*m) := arm hp d3.1 d3.2 (by norm_num)
  have up2 : P (9*(23042432434258 + 2^29*3^10*m) - 1) ↔ P (49884116881139 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d4.1 d4.2 (by norm_num)
  have q3 : P (69127297302772 + 2^29*3^11*m) ↔ P (9*(69127297302772 + 2^29*3^11*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 69127297302772 29 11 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (69127297302772 + 2^29*3^11*m) ↔ P (68428143872 + 3^23*m) := arm hp d5.1 d5.2 (by norm_num)
  have up3 : P (9*(69127297302772 + 2^29*3^11*m) - 1) ↔ P (49884116881139 + 3^29*m) :=
    up hp (by norm_num) (by norm_num) d6.1 d6.2 (by norm_num)
  have q4 : P (10788957847819 + 2^39*3^3*m) ↔ P (9*(10788957847819 + 2^39*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10788957847819 39 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (10788957847819 + 2^39*3^3*m) ↔ P (281597300 + 3^18*m) := arm hp d7.1 d7.2 (by norm_num)
  have up4 : P (9*(10788957847819 + 2^39*3^3*m) - 1) ↔ P (68428143872 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d8.1 d8.2 (by norm_num)
  have q5 : P (31608274843 + 2^29*3^4*m) ↔ P (9*(31608274843 + 2^29*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 31608274843 29 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (31608274843 + 2^29*3^4*m) ↔ P (281597300 + 3^18*m) := arm hp d9.1 d9.2 (by norm_num)
  have up5 : P (9*(31608274843 + 2^29*3^4*m) - 1) ↔ P (281597299 + 3^18*m) :=
    up hp (by norm_num) (by norm_num) d10.1 d10.2 (by norm_num)
  have q6 : P (11853103060 + 2^26*3^5*m) ↔ P (9*(11853103060 + 2^26*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 11853103060 26 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo6 : P (11853103060 + 2^26*3^5*m) ↔ P (205284431609 + 3^24*m) := arm hp d11.1 d11.2 (by norm_num)
  have up6 : P (9*(11853103060 + 2^26*3^5*m) - 1) ↔ P (281597299 + 3^18*m) :=
    up hp (by norm_num) (by norm_num) d12.1 d12.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(5 + 8*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(5 + 8*m))) ↔ P (615853294829 + 3^25*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(5 + 8*m)) = 547425150958 + 2^3*3^23*m by ring]
    exact arm hp d13.1 d13.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(5 + 8*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(5 + 8*m))) ↔ P (205284431609 + 3^24*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(5 + 8*m)) = 1642275452872 + 2^3*3^24*m by ring]
    exact arm hp d14.1 d14.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5)).trans
    ((up6.symm.trans (q6.symm.trans lo6)))))))).trans L2.symm)

/-- The physical class `n = 49 mod 432` of height 41 (`q = 1 mod 16` in `n = 22 + 27 q`):
5 parents link the two labels. -/
theorem cls2 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(1 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(1 + 16*m))) ↔ P (1 + 2^42*(22 + 27*(1 + 16*m))) := by
  have hsrc : 272 + 432*i = 2^41*49 + 2^45*27*m := by rw [h]; ring
  have q1 : P (20203526160532 + 2^41*3^4*m) ↔ P (9*(20203526160532 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 20203526160532 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (20203526160532 + 2^41*3^4*m) ↔ P (1186475248 + 3^21*m) := arm hp d15.1 d15.2 (by norm_num)
  have up1 : P (9*(20203526160532 + 2^41*3^4*m) - 1) ↔ P (96104495054 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d16.1 d16.2 (by norm_num)
  have q2 : P (1262720385163 + 2^37*3^4*m) ↔ P (9*(1262720385163 + 2^37*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1262720385163 37 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (1262720385163 + 2^37*3^4*m) ↔ P (1186475248 + 3^21*m) := arm hp d17.1 d17.2 (by norm_num)
  have up2 : P (9*(1262720385163 + 2^37*3^4*m) - 1) ↔ P (1186475249 + 3^21*m) :=
    up hp (by norm_num) (by norm_num) d18.1 d18.2 (by norm_num)
  have q3 : P (10101763080523 + 2^40*3^4*m) ↔ P (9*(10101763080523 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10101763080523 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (10101763080523 + 2^40*3^4*m) ↔ P (1186475249 + 3^21*m) := arm hp d19.1 d19.2 (by norm_num)
  have up3 : P (9*(10101763080523 + 2^40*3^4*m) - 1) ↔ P (3559425743 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d20.1 d20.2 (by norm_num)
  have q4 : P (10101763080235 + 2^40*3^4*m) ↔ P (9*(10101763080235 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10101763080235 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (10101763080235 + 2^40*3^4*m) ↔ P (3559425743 + 3^22*m) := arm hp d21.1 d21.2 (by norm_num)
  have up4 : P (9*(10101763080235 + 2^40*3^4*m) - 1) ↔ P (630541592042732 + 3^33*m) :=
    up hp (by norm_num) (by norm_num) d22.1 d22.2 (by norm_num)
  have q5 : P (20479168217179 + 2^22*3^16*m) ↔ P (9*(20479168217179 + 2^22*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 20479168217179 22 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (20479168217179 + 2^22*3^16*m) ↔ P (630541592042732 + 3^33*m) := arm hp d23.1 d23.2 (by norm_num)
  have up5 : P (9*(20479168217179 + 2^22*3^16*m) - 1) ↔ P (96104495053 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d24.1 d24.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(1 + 16*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(1 + 16*m))) ↔ P (96104495054 + 3^25*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(1 + 16*m)) = 170852435650 + 2^4*3^23*m by ring]
    exact arm hp d25.1 d25.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(1 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(1 + 16*m))) ↔ P (96104495053 + 3^25*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(1 + 16*m)) = 512557306948 + 2^4*3^24*m by ring]
    exact arm hp d26.1 d26.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The physical class `n = 265 mod 432` of height 41 (`q = 9 mod 16` in `n = 22 + 27 q`):
5 parents link the two labels. -/
theorem cls3 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(9 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(9 + 16*m))) ↔ P (1 + 2^42*(22 + 27*(9 + 16*m))) := by
  have hsrc : 272 + 432*i = 2^41*265 + 2^45*27*m := by rw [h]; ring
  have q1 : P (1138166332939 + 2^36*3^3*m) ↔ P (9*(1138166332939 + 2^36*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 1138166332939 36 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (1138166332939 + 2^36*3^3*m) ↔ P (173249599925 + 3^24*m) := arm hp d27.1 d27.2 (by norm_num)
  have up1 : P (9*(1138166332939 + 2^36*3^3*m) - 1) ↔ P (19249955540 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d28.1 d28.2 (by norm_num)
  have q2 : P (128188293067 + 2^17*3^13*m) ↔ P (9*(128188293067 + 2^17*3^13*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 128188293067 17 13 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (128188293067 + 2^17*3^13*m) ↔ P (2138883950 + 3^20*m) := arm hp d29.1 d29.2 (by norm_num)
  have up2 : P (9*(128188293067 + 2^17*3^13*m) - 1) ↔ P (19249955540 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d30.1 d30.2 (by norm_num)
  have q3 : P (145685290680532 + 2^43*3^3*m) ↔ P (9*(145685290680532 + 2^43*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 145685290680532 43 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (145685290680532 + 2^43*3^3*m) ↔ P (2138883950 + 3^20*m) := arm hp d31.1 d31.2 (by norm_num)
  have up3 : P (9*(145685290680532 + 2^43*3^3*m) - 1) ↔ P (57749866643 + 3^23*m) :=
    up hp (by norm_num) (by norm_num) d32.1 d32.2 (by norm_num)
  have q4 : P (54631984005163 + 2^40*3^4*m) ↔ P (9*(54631984005163 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 54631984005163 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (54631984005163 + 2^40*3^4*m) ↔ P (57749866643 + 3^23*m) := arm hp d33.1 d33.2 (by norm_num)
  have up4 : P (9*(54631984005163 + 2^40*3^4*m) - 1) ↔ P (1136690625106831 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d34.1 d34.2 (by norm_num)
  have q5 : P (110754685255771 + 2^22*3^16*m) ↔ P (9*(110754685255771 + 2^22*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 110754685255771 22 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (110754685255771 + 2^22*3^16*m) ↔ P (1136690625106831 + 3^32*m) := arm hp d35.1 d35.2 (by norm_num)
  have up5 : P (9*(110754685255771 + 2^22*3^16*m) - 1) ↔ P (1559246399324 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d36.1 d36.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(9 + 16*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(9 + 16*m))) ↔ P (173249599925 + 3^24*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(9 + 16*m)) = 923997866266 + 2^4*3^23*m by ring]
    exact arm hp d37.1 d37.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(9 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(9 + 16*m))) ↔ P (1559246399324 + 3^26*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(9 + 16*m)) = 2771993598796 + 2^4*3^24*m by ring]
    exact arm hp d38.1 d38.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The physical class `n = 211 mod 432` of height 41 (`q = 7 mod 16` in `n = 22 + 27 q`):
3 parents link the two labels. -/
theorem cls4 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(7 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(7 + 16*m))) ↔ P (1 + 2^42*(22 + 27*(7 + 16*m))) := by
  have hsrc : 272 + 432*i = 2^41*211 + 2^45*27*m := by rw [h]; ring
  have q1 : P (86998857547924 + 2^41*3^4*m) ↔ P (9*(86998857547924 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 86998857547924 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (86998857547924 + 2^41*3^4*m) ↔ P (5109107699 + 3^21*m) := arm hp d39.1 d39.2 (by norm_num)
  have up1 : P (9*(86998857547924 + 2^41*3^4*m) - 1) ↔ P (137945907865 + 3^24*m) :=
    up hp (by norm_num) (by norm_num) d40.1 d40.2 (by norm_num)
  have q2 : P (7249904795035 + 2^39*3^3*m) ↔ P (9*(7249904795035 + 2^39*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 7249904795035 39 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (7249904795035 + 2^39*3^3*m) ↔ P (5109107699 + 3^21*m) := arm hp d41.1 d41.2 (by norm_num)
  have up2 : P (9*(7249904795035 + 2^39*3^3*m) - 1) ↔ P (413837723560 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d42.1 d42.2 (by norm_num)
  have q3 : P (573478797259 + 2^29*3^7*m) ↔ P (9*(573478797259 + 2^29*3^7*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 573478797259 29 7 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (573478797259 + 2^29*3^7*m) ↔ P (413837723594 + 3^25*m) := arm hp d43.1 d43.2 (by norm_num)
  have up3 : P (9*(573478797259 + 2^29*3^7*m) - 1) ↔ P (413837723560 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d44.1 d44.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(7 + 16*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(7 + 16*m))) ↔ P (137945907865 + 3^24*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(7 + 16*m)) = 735711508612 + 2^4*3^23*m by ring]
    exact arm hp d45.1 d45.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(7 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(7 + 16*m))) ↔ P (413837723594 + 3^25*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(7 + 16*m)) = 2207134525834 + 2^4*3^24*m by ring]
    exact arm hp d46.1 d46.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((lo2.symm.trans (q2.trans up2)).trans
    ((up3.symm.trans (q3.symm.trans lo3))))).trans L2.symm)

/-- The physical class `n = 427 mod 432` of height 41 (`q = 15 mod 16` in `n = 22 + 27 q`):
4 parents link the two labels. -/
theorem cls5 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(15 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(15 + 16*m))) ↔ P (1 + 2^42*(22 + 27*(15 + 16*m))) := by
  have hsrc : 272 + 432*i = 2^41*427 + 2^45*27*m := by rw [h]; ring
  have q1 : P (176059299397780 + 2^41*3^4*m) ↔ P (9*(176059299397780 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 176059299397780 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (176059299397780 + 2^41*3^4*m) ↔ P (31017852902 + 3^22*m) := arm hp d47.1 d47.2 (by norm_num)
  have up1 : P (9*(176059299397780 + 2^41*3^4*m) - 1) ↔ P (837482028317 + 3^25*m) :=
    up hp (by norm_num) (by norm_num) d48.1 d48.2 (by norm_num)
  have q2 : P (44014824849547 + 2^39*3^4*m) ↔ P (9*(44014824849547 + 2^39*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 44014824849547 39 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (44014824849547 + 2^39*3^4*m) ↔ P (31017852901 + 3^22*m) := arm hp d49.1 d49.2 (by norm_num)
  have up2 : P (9*(44014824849547 + 2^39*3^4*m) - 1) ↔ P (31017852902 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d50.1 d50.2 (by norm_num)
  have q3 : P (88029649698859 + 2^40*3^4*m) ↔ P (9*(88029649698859 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 88029649698859 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (88029649698859 + 2^40*3^4*m) ↔ P (31017852901 + 3^22*m) := arm hp d51.1 d51.2 (by norm_num)
  have up3 : P (9*(88029649698859 + 2^40*3^4*m) - 1) ↔ P (1831573195926272 + 3^32*m) :=
    up hp (by norm_num) (by norm_num) d52.1 d52.2 (by norm_num)
  have q4 : P (178461323034715 + 2^22*3^16*m) ↔ P (9*(178461323034715 + 2^22*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 178461323034715 22 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (178461323034715 + 2^22*3^16*m) ↔ P (1831573195926272 + 3^32*m) := arm hp d53.1 d53.2 (by norm_num)
  have up4 : P (9*(178461323034715 + 2^22*3^16*m) - 1) ↔ P (2512446084947 + 3^26*m) :=
    up hp (by norm_num) (by norm_num) d54.1 d54.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(15 + 16*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(15 + 16*m))) ↔ P (837482028317 + 3^25*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(15 + 16*m)) = 1488856939228 + 2^4*3^23*m by ring]
    exact arm hp d55.1 d55.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(15 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(15 + 16*m))) ↔ P (2512446084947 + 3^26*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(15 + 16*m)) = 4466570817682 + 2^4*3^24*m by ring]
    exact arm hp d56.1 d56.2 (by norm_num)
  exact L1.trans (((up1.symm.trans (q1.symm.trans lo1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- The physical class `n = 319 mod 432` of height 41 (`q = 11 mod 16` in `n = 22 + 27 q`):
5 parents link the two labels. -/
theorem cls6 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(11 + 16*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(11 + 16*m))) ↔ P (1 + 2^42*(22 + 27*(11 + 16*m))) := by
  have hsrc : 272 + 432*i = 2^41*319 + 2^45*27*m := by rw [h]; ring
  have q1 : P (85630909780 + 2^32*3^3*m) ↔ P (9*(85630909780 + 2^32*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 85630909780 32 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (85630909780 + 2^32*3^3*m) ↔ P (69517763995 + 3^23*m) := arm hp d57.1 d57.2 (by norm_num)
  have up1 : P (9*(85630909780 + 2^32*3^3*m) - 1) ↔ P (858243995 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d58.1 d58.2 (by norm_num)
  have q2 : P (6020923348 + 2^25*3^5*m) ↔ P (9*(6020923348 + 2^25*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 6020923348 25 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (6020923348 + 2^25*3^5*m) ↔ P (23172587999 + 3^22*m) := arm hp d59.1 d59.2 (by norm_num)
  have up2 : P (9*(6020923348 + 2^25*3^5*m) - 1) ↔ P (858243995 + 3^19*m) :=
    up hp (by norm_num) (by norm_num) d60.1 d60.2 (by norm_num)
  have q3 : P (65764539236395 + 2^40*3^4*m) ↔ P (9*(65764539236395 + 2^40*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 65764539236395 40 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (65764539236395 + 2^40*3^4*m) ↔ P (23172587999 + 3^22*m) := arm hp d61.1 d61.2 (by norm_num)
  have up3 : P (9*(65764539236395 + 2^40*3^4*m) - 1) ↔ P (456106049571104 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d62.1 d62.2 (by norm_num)
  have q4 : P (118509835124818 + 2^25*3^14*m) ↔ P (9*(118509835124818 + 2^25*3^14*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 118509835124818 25 14 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inr (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (118509835124818 + 2^25*3^14*m) ↔ P (152035349857040 + 3^30*m) := arm hp d63.1 d63.2 (by norm_num)
  have up4 : P (9*(118509835124818 + 2^25*3^14*m) - 1) ↔ P (456106049571104 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d64.1 d64.2 (by norm_num)
  have q5 : P (126553227254875 + 2^14*3^21*m) ↔ P (9*(126553227254875 + 2^14*3^21*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 126553227254875 14 21 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo5 : P (126553227254875 + 2^14*3^21*m) ↔ P (152035349857040 + 3^30*m) := arm hp d65.1 d65.2 (by norm_num)
  have up5 : P (9*(126553227254875 + 2^14*3^21*m) - 1) ↔ P (5630938883594 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d66.1 d66.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(11 + 16*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(11 + 16*m))) ↔ P (69517763995 + 3^23*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(11 + 16*m)) = 1112284223920 + 2^4*3^23*m by ring]
    exact arm hp d67.1 d67.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(11 + 16*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(11 + 16*m))) ↔ P (5630938883594 + 3^27*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(11 + 16*m)) = 3336852671758 + 2^4*3^24*m by ring]
    exact arm hp d68.1 d68.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((up4.symm.trans (q4.symm.trans lo4)).trans
    ((lo5.symm.trans (q5.trans up5))))))).trans L2.symm)

/-- The physical class `n = 103 mod 864` of height 41 (`q = 3 mod 32` in `n = 22 + 27 q`):
2 parents link the two labels. -/
theorem cls7 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(3 + 32*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(3 + 32*m))) ↔ P (1 + 2^42*(22 + 27*(3 + 32*m))) := by
  have hsrc : 272 + 432*i = 2^41*103 + 2^46*27*m := by rw [h]; ring
  have q1 : P (331786223515 + 2^35*3^4*m) ↔ P (9*(331786223515 + 2^35*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 331786223515 35 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (331786223515 + 2^35*3^4*m) ↔ P (101007785618 + 3^25*m) := arm hp d69.1 d69.2 (by norm_num)
  have up1 : P (9*(331786223515 + 2^35*3^4*m) - 1) ↔ P (3741029096 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d70.1 d70.2 (by norm_num)
  have q2 : P (157468852180 + 2^26*3^9*m) ↔ P (9*(157468852180 + 2^26*3^9*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 157468852180 26 9 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (157468852180 + 2^26*3^9*m) ↔ P (303023356850 + 3^26*m) := arm hp d71.1 d71.2 (by norm_num)
  have up2 : P (9*(157468852180 + 2^26*3^9*m) - 1) ↔ P (3741029096 + 3^22*m) :=
    up hp (by norm_num) (by norm_num) d72.1 d72.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(3 + 32*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(3 + 32*m))) ↔ P (101007785618 + 3^25*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(3 + 32*m)) = 359138793304 + 2^5*3^23*m by ring]
    exact arm hp d73.1 d73.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(3 + 32*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(3 + 32*m))) ↔ P (303023356850 + 3^26*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(3 + 32*m)) = 1077416379910 + 2^5*3^24*m by ring]
    exact arm hp d74.1 d74.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)))).trans L2.symm)

/-- The physical class `n = 535 mod 864` of height 41 (`q = 19 mod 32` in `n = 22 + 27 q`):
4 parents link the two labels. -/
theorem cls8 (i m : ℕ) (h : 272 + 432*i = 2^41*(22 + 27*(19 + 32*m)))
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (1 + 2^40*(22 + 27*(19 + 32*m))) ↔ P (1 + 2^42*(22 + 27*(19 + 32*m))) := by
  have hsrc : 272 + 432*i = 2^41*535 + 2^46*27*m := by rw [h]; ring
  have q1 : P (143612968276 + 2^33*3^3*m) ↔ P (9*(143612968276 + 2^33*3^3*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 143612968276 33 3 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo1 : P (143612968276 + 2^33*3^3*m) ↔ P (174884030113 + 3^24*m) := arm hp d75.1 d75.2 (by norm_num)
  have up1 : P (9*(143612968276 + 2^33*3^3*m) - 1) ↔ P (239895788 + 3^18*m) :=
    up hp (by norm_num) (by norm_num) d76.1 d76.2 (by norm_num)
  have q2 : P (10097786836 + 2^26*3^5*m) ↔ P (9*(10097786836 + 2^26*3^5*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 10097786836 26 5 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inl (by omega)) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo2 : P (10097786836 + 2^26*3^5*m) ↔ P (19431558902 + 3^22*m) := arm hp d77.1 d77.2 (by norm_num)
  have up2 : P (9*(10097786836 + 2^26*3^5*m) - 1) ↔ P (239895788 + 3^18*m) :=
    up hp (by norm_num) (by norm_num) d78.1 d78.2 (by norm_num)
  have q3 : P (110294760161323 + 2^41*3^4*m) ↔ P (9*(110294760161323 + 2^41*3^4*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 110294760161323 41 4 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo3 : P (110294760161323 + 2^41*3^4*m) ↔ P (19431558902 + 3^22*m) := arm hp d79.1 d79.2 (by norm_num)
  have up3 : P (9*(110294760161323 + 2^41*3^4*m) - 1) ↔ P (382471373856539 + 3^31*m) :=
    up hp (by norm_num) (by norm_num) d80.1 d80.2 (by norm_num)
  have q4 : P (223599081554011 + 2^23*3^16*m) ↔ P (9*(223599081554011 + 2^23*3^16*m) - 1) := by
    obtain ⟨m288, m144, m9⟩ := facts 223599081554011 23 16 m (by norm_num) (by norm_num)
    exact buyC hp hsrc (Or.inr (Or.inl (by omega))) (by omega) (by norm_num) (by norm_num) (by norm_num) below
  have lo4 : P (223599081554011 + 2^23*3^16*m) ↔ P (382471373856539 + 3^31*m) := arm hp d81.1 d81.2 (by norm_num)
  have up4 : P (9*(223599081554011 + 2^23*3^16*m) - 1) ↔ P (4721868813044 + 3^27*m) :=
    up hp (by norm_num) (by norm_num) d82.1 d82.2 (by norm_num)
  have L10 := lab_even hp 20 (22 + 27*(19 + 32*m))
  rw [show 2*20 = 40 by norm_num] at L10
  have L1 : P (1 + 2^40*(22 + 27*(19 + 32*m))) ↔ P (174884030113 + 3^24*m) := by
    rw [L10, show 1 + 3^20*(22 + 27*(19 + 32*m)) = 1865429654536 + 2^5*3^23*m by ring]
    exact arm hp d83.1 d83.2 (by norm_num)
  have L20 := lab_even hp 21 (22 + 27*(19 + 32*m))
  rw [show 2*21 = 42 by norm_num] at L20
  have L2 : P (1 + 2^42*(22 + 27*(19 + 32*m))) ↔ P (4721868813044 + 3^27*m) := by
    rw [L20, show 1 + 3^21*(22 + 27*(19 + 32*m)) = 5596288963606 + 2^5*3^24*m by ring]
    exact arm hp d84.1 d84.2 (by norm_num)
  exact L1.trans (((lo1.symm.trans (q1.trans up1)).trans
    ((up2.symm.trans (q2.symm.trans lo2)).trans
    ((lo3.symm.trans (q3.trans up3)).trans
    ((lo4.symm.trans (q4.trans up4)))))).trans L2.symm)

/-- **Row 303 at the original Three wallet, height 41, every physical cofactor.**
The source equation forces `n = 22 mod 27`, which is what makes the `eps ≤ 1` helpers
of the certificate `1 mod 9`. -/
theorem q303_a41 (i n : ℕ) (hn2 : n % 2 = 1) (h : 272 + 432*i = 2^41*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hlam : 27*(895898363373*n) + n = 11*(2^41*n) := by ring
  have hphys : 2992 + 4752*i = 27*(895898363373*n) + n := by rw [hlam, ← h]; ring
  obtain ⟨X, hX⟩ : ∃ X, 895898363373*n = X := ⟨_, rfl⟩
  rw [hX] at hphys
  clear hX hlam
  rw [src303 hp i 41 n (by norm_num) h, show 41-1 = 40 by norm_num,
    show 41+1 = 42 by norm_num]
  obtain ⟨q, rfl⟩ : ∃ q, n = 22 + 27*q := ⟨n/27, by clear h below hp; omega⟩
  rcases (show q % 8 = 5 ∨ q % 16 = 1 ∨ q % 16 = 9 ∨ q % 16 = 7 ∨ q % 16 = 15 ∨ q % 16 = 11 ∨ q % 32 = 3 ∨ q % 32 = 19 by clear h below hp hphys; omega) with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, rfl⟩ : ∃ m, q = 5 + 8*m := ⟨q/8, by clear h below hp hphys; omega⟩
    exact cls1 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 1 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls2 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 9 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls3 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 7 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls4 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 15 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls5 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 11 + 16*m := ⟨q/16, by clear h below hp hphys; omega⟩
    exact cls6 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 3 + 32*m := ⟨q/32, by clear h below hp hphys; omega⟩
    exact cls7 hp i m h below
  · obtain ⟨m, rfl⟩ : ∃ m, q = 19 + 32*m := ⟨q/32, by clear h below hp hphys; omega⟩
    exact cls8 hp i m h below

end CollatzConjecture.ThreeSplit303A41
