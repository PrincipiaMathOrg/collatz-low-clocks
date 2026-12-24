import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet from height 51: chains that meet off the labels

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `a` as `X_a(n) ↔ X_(a+4)(n)`,
`X_G(n) := P(1 + 2^G n)`. Here three bottom parents are bought and their arms meet at forced values
that are NOT labels (findings note n-63f5822c4a):

* even grade `G = 2e + 26`: `244 + 2^32 3^e n` (lower arm on `X_G`, upper arm on `206 + 3^(e+20) n`),
  `235 + 2^24 3^(e+5) n` (arms on `206 + 3^(e+20) n` and `1822 + 3^(e+22) n`),
  `91 + 2^29 3^(e+1) n` (arms on `1822 + 3^(e+22) n` and `X_(G+4)`);
* odd grade `G = 2e + 25`, `n` odd: `244 + 2^29 3^(e+1) n` (lower arm on `X_G`, upper arm on
  `182 + 3^(e+19) n`), `82 + 2^29 3^e n` (arms on `566 + 3^(e+20) n` and `182 + 3^(e+19) n`),
  `91 + 2^18 3^(e+7) n` (arms on `566 + 3^(e+20) n` and `7 + 3^(e+16) n`, which is `X_(G+4)` for odd `n`).

`chain_even` and `chain_odd` are the price-free label identities. `q314_meeting` is the row-314
callback from `TriplingAgreementBelowWith rank P (82 + 288h)` at the ORIGINAL rank for every height
`a ≥ 51` with odd cofactor (every parent has an exact height). The dearest helper costs `36/37` of the
source slope at the base; the price is the recurrence `37·3^e ≤ 4^e` from `e = 13`, so all heights are
covered. Landed before: `a ≥ 73` (`ThreeOriginalPrices.q314_original`). No rank change, no Low0. -/

namespace CollatzConjecture.ThreeMeetingChain
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## Centre runs (checked by `decide`) -/

set_option maxRecDepth 8000 in
theorem r244e : shortcutStep^[32] 244 = 1 ∧ oddc 32 244 = 13 := by decide
set_option maxRecDepth 8000 in
theorem r2195e : shortcutStep^[32] 2195 = 206 ∧ oddc 32 2195 = 18 := by decide
set_option maxRecDepth 8000 in
theorem r235 : shortcutStep^[24] 235 = 206 ∧ oddc 24 235 = 15 := by decide
set_option maxRecDepth 8000 in
theorem r2114 : shortcutStep^[24] 2114 = 1822 ∧ oddc 24 2114 = 15 := by decide
set_option maxRecDepth 8000 in
theorem r91e : shortcutStep^[29] 91 = 1822 ∧ oddc 29 91 = 21 := by decide
set_option maxRecDepth 8000 in
theorem r818e : shortcutStep^[29] 818 = 1 ∧ oddc 29 818 = 12 := by decide
set_option maxRecDepth 8000 in
theorem r244o : shortcutStep^[29] 244 = 2 ∧ oddc 29 244 = 12 := by decide
set_option maxRecDepth 8000 in
theorem r2195o : shortcutStep^[29] 2195 = 182 ∧ oddc 29 2195 = 16 := by decide
set_option maxRecDepth 8000 in
theorem r82 : shortcutStep^[29] 82 = 566 ∧ oddc 29 82 = 20 := by decide
set_option maxRecDepth 8000 in
theorem r737 : shortcutStep^[29] 737 = 182 ∧ oddc 29 737 = 17 := by decide
set_option maxRecDepth 8000 in
theorem r91o : shortcutStep^[18] 91 = 566 ∧ oddc 18 91 = 13 := by decide
set_option maxRecDepth 8000 in
theorem r818o : shortcutStep^[18] 818 = 7 ∧ oddc 18 818 = 7 := by decide

/-- Residues of a helper `c + 2^S 3^E n` with `S ≥ 5`, `E ≥ 2`. -/
theorem facts (c S E n : ℕ) (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = c % 288 ∧ (c + 2^S*3^E*n) % 9 = c % 9 := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]; omega

/-- `37·3^e ≤ 4^e` from `e = 13` on (58989951 ≤ 67108864). -/
theorem g37 (e : ℕ) (he : 13 ≤ e) : 37*3^e ≤ 4^e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e _ ih =>
    calc 37*3^(e+1) = 3*(37*3^e) := by ring
      _ ≤ 3*4^e := Nat.mul_le_mul_left 3 ih
      _ ≤ 4^(e+1) := by rw [pow_succ]; omega

/-- The linear price step: slope `9M ≤ K T`, source slope `Y ≥ (K+1) T n`, constant `9c ≤ T`. -/
theorem afford (K c M T Y n : ℕ) (hn : 1 ≤ n) (hM : 9*M ≤ K*T) (hY : (K+1)*T*n ≤ Y)
    (hc : 9*c ≤ T) : 9*(c + M*n) < 2 + Y := by
  have h1 : 9*(M*n) ≤ K*(T*n) := by
    calc 9*(M*n) = (9*M)*n := by ring
      _ ≤ (K*T)*n := Nat.mul_le_mul_right n hM
      _ = K*(T*n) := by ring
  have h2 : (K+1)*T*n = K*(T*n) + T*n := by ring
  have h3 : T ≤ T*n := Nat.le_mul_of_pos_right T hn
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- An arm: `k` forced steps from `c + 2^k 3^e n` end at `v + 3^(e+o) n`. -/
theorem arm {c k v o : ℕ} (hr : shortcutStep^[k] c = v) (ho : oddc k c = o) (e n : ℕ) :
    P (c + 2^k*3^e*n) ↔ P (v + 3^(e+o)*n) := by
  have h1 : c + 2^k*3^e*n = c + 2^k*(3^e*n) := by ring
  rw [h1, affine_run hp k, hr, ho]
  have h2 : 3^o*(3^e*n) = 3^(e+o)*n := by rw [pow_add]; ring
  rw [h2]

/-- `1 + 3^E n` is the label `X_(2E)`. -/
theorem one_label (E n : ℕ) : P (1 + 3^E*n) ↔ P (1 + 2^(2*E)*n) := by
  have h := grade_transport hp E 0 n
  rw [show 1 + 2^0*3^E*n = 1 + 3^E*n by ring, show 0 + 2*E = 2*E by omega] at h
  exact h

/-- `2 + 3^(E+1) n` is the label `X_(2E+1)` (reverse the odd letter from `1 + 2·3^E n`). -/
theorem two_label (E n : ℕ) : P (2 + 3^(E+1)*n) ↔ P (1 + 2^(1+2*E)*n) := by
  have h2 : 2 + 3^(E+1)*n = 2 + 3*(3^E*n) := by ring
  rw [h2, ← step_one_two, ← hp]
  have h3 : 1 + 2*(3^E*n) = 1 + 2^1*3^E*n := by ring
  rw [h3, grade_transport hp]

/-- For odd `n`, `7 + 3^(E+2) n` is the label `X_(2E+1)`: `7 + 9w` and `2 + 3w` have the same
successor when `w` is odd. -/
theorem seven_label (E n : ℕ) (hn : n % 2 = 1) : P (7 + 3^(E+2)*n) ↔ P (1 + 2^(1+2*E)*n) := by
  have hw : (3^E*n) % 2 = 1 :=
    Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hn))
  have e7 : 7 + 3^(E+2)*n = 7 + 9*(3^E*n) := by ring
  have s : shortcutStep (7 + 9*(3^E*n)) = shortcutStep (2 + 3*(3^E*n)) := by
    generalize 3^E*n = w at hw
    have h1 : Even (7 + 9*w) := by rw [Nat.even_iff]; omega
    have h2 : ¬ Even (2 + 3*w) := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_pos h1, if_neg h2]
    omega
  rw [e7, hp (7 + 9*(3^E*n)), s, ← hp, ← step_one_two, ← hp]
  have h3 : 1 + 2*(3^E*n) = 1 + 2^1*3^E*n := by ring
  rw [h3, grade_transport hp]

/-- **Even grades, price-free.** Three comparisons give `X_(2e+26)(n) ↔ X_(2e+30)(n)`. -/
theorem chain_even (e n : ℕ)
    (q1 : P (244 + 2^32*3^e*n) ↔ P (9*(244 + 2^32*3^e*n) - 1))
    (q2 : P (235 + 2^24*3^(e+5)*n) ↔ P (9*(235 + 2^24*3^(e+5)*n) - 1))
    (q3 : P (91 + 2^29*3^(e+1)*n) ↔ P (9*(91 + 2^29*3^(e+1)*n) - 1)) :
    P (1 + 2^(2*e+26)*n) ↔ P (1 + 2^(2*e+30)*n) := by
  have lo1 : P (244 + 2^32*3^e*n) ↔ P (1 + 2^(2*e+26)*n) := by
    rw [arm hp r244e.1 r244e.2 e n, one_label hp (e+13) n, show 2*(e+13) = 2*e+26 by omega]
  have up1 : P (9*(244 + 2^32*3^e*n) - 1) ↔ P (206 + 3^(e+20)*n) := by
    rw [ninefold 244 _ (by decide), show 9*244 - 1 = 2195 by norm_num,
      show 9*(2^32*3^e*n) = 2^32*3^(e+2)*n by ring, arm hp r2195e.1 r2195e.2 (e+2) n,
      show e + 2 + 18 = e + 20 by omega]
  have lo2 : P (235 + 2^24*3^(e+5)*n) ↔ P (206 + 3^(e+20)*n) := by
    rw [arm hp r235.1 r235.2 (e+5) n, show e + 5 + 15 = e + 20 by omega]
  have up2 : P (9*(235 + 2^24*3^(e+5)*n) - 1) ↔ P (1822 + 3^(e+22)*n) := by
    rw [ninefold 235 _ (by decide), show 9*235 - 1 = 2114 by norm_num,
      show 9*(2^24*3^(e+5)*n) = 2^24*3^(e+7)*n by ring, arm hp r2114.1 r2114.2 (e+7) n,
      show e + 7 + 15 = e + 22 by omega]
  have lo3 : P (91 + 2^29*3^(e+1)*n) ↔ P (1822 + 3^(e+22)*n) := by
    rw [arm hp r91e.1 r91e.2 (e+1) n, show e + 1 + 21 = e + 22 by omega]
  have up3 : P (9*(91 + 2^29*3^(e+1)*n) - 1) ↔ P (1 + 2^(2*e+30)*n) := by
    rw [ninefold 91 _ (by decide), show 9*91 - 1 = 818 by norm_num,
      show 9*(2^29*3^(e+1)*n) = 2^29*3^(e+3)*n by ring, arm hp r818e.1 r818e.2 (e+3) n,
      show e + 3 + 12 = e + 15 by omega, one_label hp (e+15) n,
      show 2*(e+15) = 2*e+30 by omega]
  exact lo1.symm.trans (q1.trans (up1.trans (lo2.symm.trans (q2.trans (up2.trans
    (lo3.symm.trans (q3.trans up3)))))))

/-- **Odd grades, price-free, odd cofactor.** Three comparisons give
`X_(2e+25)(n) ↔ X_(2e+29)(n)`. -/
theorem chain_odd (e n : ℕ) (hn : n % 2 = 1)
    (q1 : P (244 + 2^29*3^(e+1)*n) ↔ P (9*(244 + 2^29*3^(e+1)*n) - 1))
    (q2 : P (82 + 2^29*3^e*n) ↔ P (9*(82 + 2^29*3^e*n) - 1))
    (q3 : P (91 + 2^18*3^(e+7)*n) ↔ P (9*(91 + 2^18*3^(e+7)*n) - 1)) :
    P (1 + 2^(2*e+25)*n) ↔ P (1 + 2^(2*e+29)*n) := by
  have lo1 : P (244 + 2^29*3^(e+1)*n) ↔ P (1 + 2^(2*e+25)*n) := by
    rw [arm hp r244o.1 r244o.2 (e+1) n, show e + 1 + 12 = (e + 12) + 1 by omega,
      two_label hp (e+12) n, show 1 + 2*(e+12) = 2*e+25 by omega]
  have up1 : P (9*(244 + 2^29*3^(e+1)*n) - 1) ↔ P (182 + 3^(e+19)*n) := by
    rw [ninefold 244 _ (by decide), show 9*244 - 1 = 2195 by norm_num,
      show 9*(2^29*3^(e+1)*n) = 2^29*3^(e+3)*n by ring, arm hp r2195o.1 r2195o.2 (e+3) n,
      show e + 3 + 16 = e + 19 by omega]
  have lo2 : P (82 + 2^29*3^e*n) ↔ P (566 + 3^(e+20)*n) := by
    rw [arm hp r82.1 r82.2 e n]
  have up2 : P (9*(82 + 2^29*3^e*n) - 1) ↔ P (182 + 3^(e+19)*n) := by
    rw [ninefold 82 _ (by decide), show 9*82 - 1 = 737 by norm_num,
      show 9*(2^29*3^e*n) = 2^29*3^(e+2)*n by ring, arm hp r737.1 r737.2 (e+2) n,
      show e + 2 + 17 = e + 19 by omega]
  have lo3 : P (91 + 2^18*3^(e+7)*n) ↔ P (566 + 3^(e+20)*n) := by
    rw [arm hp r91o.1 r91o.2 (e+7) n, show e + 7 + 13 = e + 20 by omega]
  have up3 : P (9*(91 + 2^18*3^(e+7)*n) - 1) ↔ P (1 + 2^(2*e+29)*n) := by
    rw [ninefold 91 _ (by decide), show 9*91 - 1 = 818 by norm_num,
      show 9*(2^18*3^(e+7)*n) = 2^18*3^(e+9)*n by ring, arm hp r818o.1 r818o.2 (e+9) n,
      show e + 9 + 7 = (e + 14) + 2 by omega, seven_label hp (e+14) n hn,
      show 1 + 2*(e+14) = 2*e+29 by omega]
  exact lo1.symm.trans (q1.trans (up1.trans (up2.symm.trans (q2.symm.trans (lo2.trans
    (lo3.symm.trans (q3.trans up3)))))))

/-- Buy one bottom helper below a row-314 parent. -/
theorem buy (h c S E n : ℕ) (hc : c = 244 ∨ c = 235 ∨ c = 91 ∨ c = 82) (hS : 5 ≤ S) (hE : 2 ≤ E)
    (hlt : c + 2^S*3^E*n < 82 + 288*h)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (c + 2^S*3^E*n) ↔ P (9*(c + 2^S*3^E*n) - 1) := by
  obtain ⟨m288, m9⟩ := facts c S E n hS hE
  have bot : Bottom (c + 2^S*3^E*n) := by
    unfold Bottom
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  apply below _ (by rcases hc with rfl | rfl | rfl | rfl <;> omega)
    (by rcases hc with rfl | rfl | rfl | rfl <;> omega)
  rw [rank_bottom _ bot, rank_bottom (82 + 288*h) (by unfold Bottom; omega)]
  exact hlt

/-- Row 314, even height `a = 2e + 26 ≥ 52`, at the original wallet. -/
theorem q314_even (h e n : ℕ) (he : 13 ≤ e) (hh : 46 + 162*h = 2^(2*e+26)*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at hh; omega
    · exact h0
  have src9 : 9*(82 + 288*h) = 2 + 2^(2*e+30)*n := by
    have : 2^(2*e+30)*n = 16*(2^(2*e+26)*n) := by
      rw [show 2*e+30 = (2*e+26)+4 by omega, pow_add]; ring
    omega
  have e4 : (2:ℕ)^(2*e+30) = 2^30*4^e := by
    rw [show 2*e+30 = 30 + 2*e by ring, pow_add, pow_mul]; norm_num
  have hY : (36+1)*(2^30*3^e)*n ≤ 2^(2*e+30)*n := by
    rw [e4]
    calc (36+1)*(2^30*3^e)*n = 2^30*(37*3^e)*n := by ring
      _ ≤ 2^30*4^e*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (g37 e he))
  have hT : (2:ℕ)^30 ≤ 2^30*3^e := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) e)
  have p30 : (2:ℕ)^30 = 1073741824 := by norm_num
  rw [src314 hp h (2*e+26) n hh, show 2*e+26+4 = 2*e+30 by omega]
  apply chain_even hp e n
  · apply buy hp h 244 32 e n (Or.inl rfl) (by norm_num) (by omega) _ below
    have := afford 36 244 (2^32*3^e) (2^30*3^e) (2^(2*e+30)*n) n hn
      (Nat.le_of_eq (by ring)) hY (by omega)
    omega
  · apply buy hp h 235 24 (e+5) n (Or.inr (Or.inl rfl)) (by norm_num) (by omega) _ below
    have hM : 9*(2^24*3^(e+5)) ≤ 36*(2^30*3^e) := by
      calc 9*(2^24*3^(e+5)) = 2187*(2^24*3^e) := by ring
        _ ≤ 2304*(2^24*3^e) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 36*(2^30*3^e) := by ring
    have := afford 36 235 (2^24*3^(e+5)) (2^30*3^e) (2^(2*e+30)*n) n hn hM hY (by omega)
    omega
  · apply buy hp h 91 29 (e+1) n (Or.inr (Or.inr (Or.inl rfl))) (by norm_num) (by omega) _ below
    have hM : 9*(2^29*3^(e+1)) ≤ 36*(2^30*3^e) := by
      calc 9*(2^29*3^(e+1)) = 27*(2^29*3^e) := by ring
        _ ≤ 72*(2^29*3^e) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 36*(2^30*3^e) := by ring
    have := afford 36 91 (2^29*3^(e+1)) (2^30*3^e) (2^(2*e+30)*n) n hn hM hY (by omega)
    omega

/-- Row 314, odd height `a = 2e + 25 ≥ 49`, odd cofactor, at the original wallet. -/
theorem q314_odd (h e n : ℕ) (he : 12 ≤ e) (hodd : n % 2 = 1) (hh : 46 + 162*h = 2^(2*e+25)*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by omega
  have src9 : 9*(82 + 288*h) = 2 + 2^(2*e+29)*n := by
    have : 2^(2*e+29)*n = 16*(2^(2*e+25)*n) := by
      rw [show 2*e+29 = (2*e+25)+4 by omega, pow_add]; ring
    omega
  have e4 : (2:ℕ)^(2*e+29) = 2^27*4^(e+1) := by
    rw [show 2*e+29 = 27 + 2*(e+1) by ring, pow_add, pow_mul]; norm_num
  have hY : (110+1)*(2^27*3^e)*n ≤ 2^(2*e+29)*n := by
    rw [e4]
    calc (110+1)*(2^27*3^e)*n = 2^27*(37*3^(e+1))*n := by ring
      _ ≤ 2^27*4^(e+1)*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left _ (g37 (e+1) (by omega)))
  have hT : (2:ℕ)^27 ≤ 2^27*3^e := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) e)
  have p27 : (2:ℕ)^27 = 134217728 := by norm_num
  rw [src314 hp h (2*e+25) n hh, show 2*e+25+4 = 2*e+29 by omega]
  apply chain_odd hp e n hodd
  · apply buy hp h 244 29 (e+1) n (Or.inl rfl) (by norm_num) (by omega) _ below
    have hM : 9*(2^29*3^(e+1)) ≤ 110*(2^27*3^e) := by
      calc 9*(2^29*3^(e+1)) = 108*(2^27*3^e) := by ring
        _ ≤ 110*(2^27*3^e) := Nat.mul_le_mul_right _ (by norm_num)
    have := afford 110 244 (2^29*3^(e+1)) (2^27*3^e) (2^(2*e+29)*n) n hn hM hY (by omega)
    omega
  · apply buy hp h 82 29 e n (Or.inr (Or.inr (Or.inr rfl))) (by norm_num) (by omega) _ below
    have hM : 9*(2^29*3^e) ≤ 110*(2^27*3^e) := by
      calc 9*(2^29*3^e) = 36*(2^27*3^e) := by ring
        _ ≤ 110*(2^27*3^e) := Nat.mul_le_mul_right _ (by norm_num)
    have := afford 110 82 (2^29*3^e) (2^27*3^e) (2^(2*e+29)*n) n hn hM hY (by omega)
    omega
  · apply buy hp h 91 18 (e+7) n (Or.inr (Or.inr (Or.inl rfl))) (by norm_num) (by omega) _ below
    have hM : 9*(2^18*3^(e+7)) ≤ 110*(2^27*3^e) := by
      calc 9*(2^18*3^(e+7)) = 19683*(2^18*3^e) := by ring
        _ ≤ 56320*(2^18*3^e) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 110*(2^27*3^e) := by ring
    have := afford 110 91 (2^18*3^(e+7)) (2^27*3^e) (2^(2*e+29)*n) n hn hM hY (by omega)
    omega

/-- **Row 314 at the original wallet, every height `a ≥ 51`, odd cofactor.** -/
theorem q314_meeting (h a n : ℕ) (ha : 51 ≤ a) (hodd : n % 2 = 1) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with p | p
  · obtain ⟨e, rfl⟩ : ∃ e, a = 2*e + 26 := ⟨(a - 26)/2, by omega⟩
    exact q314_even hp h e n (by omega) hh below
  · obtain ⟨e, rfl⟩ : ∃ e, a = 2*e + 25 := ⟨(a - 25)/2, by omega⟩
    exact q314_odd hp h e n (by omega) hodd hh below

end CollatzConjecture.ThreeMeetingChain
