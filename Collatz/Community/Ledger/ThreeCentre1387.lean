import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet from height 49: the gap-two ladder on centre 1387

`ThreeSourceNormalForms.src224` reads the row-224 callback at height `j ≥ 20` as
`X_(j-2)(n) ↔ X_(j+2)(n)` with `X_G(n) := P(1 + 2^G n)`. The row-303 parent 1387 is the centre of
a ladder whose two arms differ by TWO grades: `Q(1387 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G-2)(n))`
(`ladder1387`). Two such parents, at grades `j` and `j + 2`, pay the whole callback, and both lie
below the source from `j = 49` on (`q224_centre1387`). The landed `q224_original` uses four
gap-one gates on the centre 7444 and needs `j ≥ 61`; note n-c407df3af1 gives 57 with the centre
4411. At `j = 48` the grade-50 parent costs `81/64` of the source slope, so 49 is sharp for this
centre. No Low0, no scaling law, no rank change. -/

namespace CollatzConjecture.ThreeCentre1387
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## Centre runs (checked by `decide`). Row-303 centre 1387: 43 steps to 2 and 44 steps to 1,
21 odd; upper 12482 = 9·1387 − 1: 36 steps to 1, 14 odd. -/

theorem run1387a : shortcutStep^[43] 1387 = 2 ∧ oddc 43 1387 = 20 + 1 := by decide
theorem run1387b : shortcutStep^[44] 1387 = 1 ∧ oddc 44 1387 = 21 := by decide
theorem run12482 : shortcutStep^[36] 12482 = 1 ∧ oddc 36 12482 = 14 := by decide

/-- Row membership of the 1387 ladder parents. -/
theorem centre1387_facts (S E n : ℕ) (hS : 4 ≤ S) (hE : 2 ≤ E) :
    (1387 + 2^S*3^E*n) % 144 = 91 ∧ (1387 + 2^S*3^E*n) % 9 = 1 ∧ 0 < 1387 + 2^S*3^E*n := by
  obtain ⟨a, rfl⟩ : ∃ a, S = a + 4 := ⟨S - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, E = b + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(a+4)*3^(b+2)*n = 144*(2^a*3^b*n) := by ring
  rw [e1]; omega

/-- `4·3^E + 1 ≤ 4^E` from `E = 5` on (973 ≤ 1024). -/
theorem gap5 (E : ℕ) (hE : 5 ≤ E) : 4*3^E + 1 ≤ 4^E := by
  induction E, hE using Nat.le_induction with
  | base => norm_num
  | succ E _ ih =>
    calc 4*3^(E+1) + 1 ≤ 3*(4*3^E + 1) := by rw [pow_succ]; omega
      _ ≤ 3*4^E := Nat.mul_le_mul_left 3 ih
      _ ≤ 4^(E+1) := by rw [pow_succ]; omega

/-- The linear price step. -/
theorem lin (B X Y n : ℕ) (hn : 1 ≤ n) (hB : 2^39 ≤ B) (hXY : X + 1 ≤ Y) :
    1387 + B*X*n < 20 + B*Y*n := by
  have h1 : B*(X+1)*n ≤ B*Y*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left B hXY)
  have h2 : B*(X+1)*n = B*X*n + B*n := by ring
  have h3 : 2^39 ≤ B*n := le_trans hB (Nat.le_mul_of_pos_right B hn)
  have h4 : (2:ℕ)^39 = 549755813888 := by norm_num
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Gap-two ladder on the centre 1387 (row 303).** For `G ≥ 45`, `S = 43 + (G+1) % 2` and
`2E + 41 + (G+1) % 2 = G`, the parent `1387 + 2^S 3^E n` satisfies
`Q(1387 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G-2)(n))`. At `S = 43` the lower arm stops at 2 and
reverses the legal odd letter from `1 + 2·3^(E+20) n`. -/
theorem ladder1387 (G S E n : ℕ) (hS : S = 43 + (G+1) % 2) (hE : 2*E + 41 + (G+1) % 2 = G) :
    (P (1387 + 2^S*3^E*n) ↔ P (9*(1387 + 2^S*3^E*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G-2)*n)) := by
  subst hS
  have lo : P (1387 + 2^(43 + (G+1) % 2)*3^E*n) ↔ P (1 + 2^G*n) := by
    rcases Nat.mod_two_eq_zero_or_one (G+1) with h | h
    · rw [h, Nat.add_zero, centre_two hp run1387a.1 run1387a.2]
      rw [show 1 + 2*(E+20) = G by omega]
    · rw [h, show (43:ℕ) + 1 = 44 + 0 from rfl, centre_one hp run1387b.1 run1387b.2]
      rw [show 0 + 2*(E+21) = G by omega]
  have up : P (9*(1387 + 2^(43 + (G+1) % 2)*3^E*n) - 1) ↔ P (1 + 2^(G-2)*n) := by
    rw [ninefold 1387 _ (by decide), show 9*1387 - 1 = 12482 by norm_num,
      show 9*(2^(43 + (G+1) % 2)*3^E*n) = 2^(36 + (7 + (G+1) % 2))*3^(E+2)*n by ring,
      centre_one hp run12482.1 run12482.2]
    rw [show 7 + (G+1) % 2 + 2*(E+2+14) = G - 2 by omega]
  rw [lo, up]

/-- One purchased 1387 gate below a row-224 parent, given its price. -/
theorem gate1387 (k G E n : ℕ) (hE : 2*E + 41 + (G+1) % 2 = G) (hE2 : 2 ≤ E)
    (hlt : 1387 + 2^(43 + (G+1) % 2)*3^E*n < 244 + 288*k)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (1 + 2^G*n) ↔ P (1 + 2^(G-2)*n) := by
  rw [← ladder1387 hp G (43 + (G+1) % 2) E n rfl hE]
  obtain ⟨m144, m9, pos⟩ := centre1387_facts (43 + (G+1) % 2) E n (by omega) hE2
  apply below _ pos m9
  rw [rank_bottom _ (Or.inr (Or.inl m144)), rank_bottom (244 + 288*k) (Or.inl (by omega))]
  exact hlt

/-- **Row 224 at the original wallet, every height `j ≥ 49`.** With `56 + 72k = 2^j n`, the
callback at `244 + 288k` follows from `TriplingAgreementBelowWith rank P (244 + 288k)`: buy the
two row-303 parents of the 1387 ladder at grades `j` and `j + 2`, which give
`X_(j-2) ↔ X_j ↔ X_(j+2)`. The dearer one costs at most `243/256` of the source slope.
`ThreeOriginalPrices.q224_original` needs `j ≥ 61` with four 7444 gates. -/
theorem q224_centre1387 (k j n : ℕ) (hj : 49 ≤ j) (h : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  rw [src224 hp k j n (by omega) h]
  -- gate at grade j
  obtain ⟨E1, hE1⟩ : ∃ E, 2*E + 41 + (j+1) % 2 = j := ⟨(j - 41 - (j+1) % 2)/2, by omega⟩
  have e41 : (4:ℕ)^E1 = 2^(2*E1) := by rw [pow_mul]; norm_num
  have g1 : P (1 + 2^j*n) ↔ P (1 + 2^(j-2)*n) := by
    apply gate1387 hp k j E1 n hE1 (by omega) _ below
    have hc : 4*(2^j*n) = 2^(43 + (j+1) % 2)*4^E1*n := by
      rw [e41, ← pow_add, show 43 + (j+1) % 2 + 2*E1 = j + 2 by omega]; ring
    have := lin (2^(43 + (j+1) % 2)) (3^E1) (4^E1) n hn
      (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.succ_le_of_lt (Nat.pow_lt_pow_left (by norm_num) (by omega)))
    rw [← hc] at this
    omega
  -- gate at grade j + 2
  obtain ⟨E2, hE2⟩ : ∃ E, 2*E + 41 + (j+2+1) % 2 = j + 2 := ⟨(j + 2 - 41 - (j+2+1) % 2)/2, by omega⟩
  have e42 : (4:ℕ)^E2 = 2^(2*E2) := by rw [pow_mul]; norm_num
  have g2 : P (1 + 2^(j+2)*n) ↔ P (1 + 2^(j+2-2)*n) := by
    apply gate1387 hp k (j+2) E2 n hE2 (by omega) _ below
    have hc : 4*(2^j*n) = 2^(41 + (j+2+1) % 2)*4^E2*n := by
      rw [e42, ← pow_add, show 41 + (j+2+1) % 2 + 2*E2 = j + 2 by omega]; ring
    have hs : 2^(43 + (j+2+1) % 2)*3^E2*n = 2^(41 + (j+2+1) % 2)*(4*3^E2)*n := by ring
    have := lin (2^(41 + (j+2+1) % 2)) (4*3^E2) (4^E2) n hn
      (Nat.pow_le_pow_right (by norm_num) (by omega)) (gap5 E2 (by omega))
    rw [← hc, ← hs] at this
    omega
  rw [show j + 2 - 2 = j by omega] at g2
  exact g1.symm.trans g2.symm

end CollatzConjecture.ThreeCentre1387
