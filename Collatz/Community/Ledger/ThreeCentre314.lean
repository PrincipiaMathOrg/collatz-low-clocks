import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 314 at the original Three wallet from height 57: the centres 6004 and 532

`ThreeSourceNormalForms.src314` reads the row-314 callback at height `a` as
`X_a(n) ↔ X_(a+4)(n)` with `X_G(n) := P(1 + 2^G n)`. Two row-224 parents carry ladders whose two
arms differ by THREE and by SEVEN grades: `Q(6004 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+3)(n))`
(`ladder6004`, `S = 45 + G % 2`) and `Q(532 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+7)(n))`
(`ladder532`, `S = 48 + G % 2`). Bought at the SAME lower grade `G = a - 3` they give
`X_a ↔ X_(a-3) ↔ X_(a+4)`, the whole row-314 callback (`q314_centre314`).

Both gates lie strictly below the source for every `a ≥ 57`, and the price is a two-step
recurrence, not a finite table: with `a = 2F + 57 + (a+1) % 2` the 6004 gate costs
`2^(45 + (a+1)%2) 3^(F+8)` against the source slope `2^(a+4)/9`, which is the inequality
`3^(F+10) + 1 ≤ 2^(2F+16)`, and the 532 gate costs `2^(48 + (a+1)%2) 3^(F+6)`, which is
`3^(F+8) + 1 ≤ 2^(2F+13)`. Each propagates from its base by `ThreeOriginalPrices.gap`
(`K 3^F < 4^F` from `F` to `F+1`), so ALL heights are covered, with no height bound beyond 57.
Both bases are sharp: `9·3^7 > 4^7` and `6·3^6 > 4^6`, so `a = 56` fails both gates, and 57 is
the exact cutoff for this pair. `ThreeOriginalPrices.q314_original` needs `a ≥ 73` with the
gap-one centre 7444; note n-c407df3af1 gives 71 with a two-gate route.
No Low0, no scaling law, no rank change. -/

namespace CollatzConjecture.ThreeCentre314
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## Centre runs (checked by `decide`). Row-224 centre 6004: 34 steps to 2 and 35 to 1, 14 odd;
upper 54035 = 9·6004 − 1: 45 steps to 2 and 46 to 1, 19 odd. Row-224 centre 532: 21 steps to 2
and 22 to 1, 8 odd; upper 4787 = 9·532 − 1: 48 steps to 2 and 49 to 1, 23 odd. -/

theorem run6004 : shortcutStep^[35] 6004 = 1 ∧ oddc 35 6004 = 14 := by decide
set_option maxRecDepth 8000 in
theorem run54035a : shortcutStep^[45] 54035 = 2 ∧ oddc 45 54035 = 18 + 1 := by decide
set_option maxRecDepth 8000 in
theorem run54035b : shortcutStep^[46] 54035 = 1 ∧ oddc 46 54035 = 19 := by decide
theorem run532 : shortcutStep^[22] 532 = 1 ∧ oddc 22 532 = 8 := by decide
set_option maxRecDepth 8000 in
theorem run4787a : shortcutStep^[48] 4787 = 2 ∧ oddc 48 4787 = 22 + 1 := by decide
set_option maxRecDepth 8000 in
theorem run4787b : shortcutStep^[49] 4787 = 1 ∧ oddc 49 4787 = 23 := by decide

/-- Row membership of a gate parent on a centre `244 mod 288` that is `1 mod 9`. -/
theorem gate_facts (c S E n : ℕ) (hc : c % 288 = 244) (hc9 : c % 9 = 1) (hc0 : 0 < c)
    (hS : 5 ≤ S) (hE : 2 ≤ E) :
    (c + 2^S*3^E*n) % 288 = 244 ∧ (c + 2^S*3^E*n) % 9 = 1 ∧ 0 < c + 2^S*3^E*n := by
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 5 := ⟨S - 5, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e1 : 2^(u+5)*3^(v+2)*n = 288*(2^u*3^v*n) := by ring
  rw [e1]; omega

/-- **The price recurrence for the 6004 gate**, covering every height:
`3^(F+10) + 1 ≤ 2^(2F+16)`. Base `F = 0`: `59049 + 1 ≤ 65536`. Propagated by `gap 9 8`, and
`9·3^7 = 19683 > 16384 = 4^7`, so the base is sharp. -/
theorem key6004 (F : ℕ) : 3^(F+10) + 1 ≤ 2^(2*F+16) := by
  have g := gap 9 8 (F+8) (by norm_num) (by omega)
  have e1 : (4:ℕ)^(F+8) = 2^(2*F+16) := by
    rw [show (4:ℕ)^(F+8) = 2^(2*(F+8)) by rw [pow_mul]; norm_num, show 2*(F+8) = 2*F+16 by omega]
  have e2 : 9*(3:ℕ)^(F+8) = 3^(F+10) := by
    rw [show F + 10 = (F+8) + 1 + 1 by omega, pow_succ, pow_succ]; ring
  rw [e1, e2] at g
  omega

/-- **The price recurrence for the 532 gate**, covering every height: `3^(F+8) + 1 ≤ 2^(2F+13)`.
Base `F = 0`: `6561 + 1 ≤ 8192`. Propagated by `gap 6 7`, and `6·3^6 = 4374 > 4096 = 4^6`, so the
base is sharp. -/
theorem key532 (F : ℕ) : 3^(F+8) + 1 ≤ 2^(2*F+13) := by
  have g := gap 6 7 (F+7) (by norm_num) (by omega)
  have e1 : (4:ℕ)^(F+7) = 2*2^(2*F+13) := by
    rw [show (4:ℕ)^(F+7) = 2^(2*(F+7)) by rw [pow_mul]; norm_num,
      show 2*(F+7) = (2*F+13) + 1 by omega, pow_succ]
    ring
  have e2 : 6*(3:ℕ)^(F+7) = 2*3^(F+8) := by rw [show F + 8 = (F+7) + 1 by omega, pow_succ]; ring
  rw [e1, e2] at g
  omega

/-- The linear price step: a helper of slope `2^s 3^E` under a source of slope `2^s 2^d`, with the
helper's constant `C` no larger than `2^s`. Holds for every cofactor `n ≥ 1` at once. -/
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

/-- **Gap-three ladder on the row-224 centre 6004.** For `S = 45 + G % 2` and
`2E + 38 + G % 2 = G`, the parent `6004 + 2^S 3^E n` satisfies
`Q(6004 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+3)(n))`. At `S = 45` the upper arm stops at 2 and reverses
the legal odd letter from `1 + 2·3^(E+20) n`. -/
theorem ladder6004 (G S E n : ℕ) (hS : S = 45 + G % 2) (hE : 2*E + 38 + G % 2 = G) :
    (P (6004 + 2^S*3^E*n) ↔ P (9*(6004 + 2^S*3^E*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G+3)*n)) := by
  subst hS
  have lo : P (6004 + 2^(45 + G % 2)*3^E*n) ↔ P (1 + 2^G*n) := by
    rw [show 45 + G % 2 = 35 + (10 + G % 2) by omega, centre_one hp run6004.1 run6004.2]
    rw [show 10 + G % 2 + 2*(E+14) = G by omega]
  have up : P (9*(6004 + 2^(45 + G % 2)*3^E*n) - 1) ↔ P (1 + 2^(G+3)*n) := by
    rw [ninefold 6004 _ (by decide), show 9*6004 - 1 = 54035 by norm_num,
      show 9*(2^(45 + G % 2)*3^E*n) = 2^(45 + G % 2)*3^(E+2)*n by ring]
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · rw [h, Nat.add_zero, centre_two hp run54035a.1 run54035a.2]
      rw [show 1 + 2*(E+2+18) = G + 3 by omega]
    · rw [h, show (45:ℕ) + 1 = 46 + 0 from rfl, centre_one hp run54035b.1 run54035b.2]
      rw [show 0 + 2*(E+2+19) = G + 3 by omega]
  rw [lo, up]

/-- **Gap-seven ladder on the row-224 centre 532.** For `S = 48 + G % 2` and
`2E + 42 + G % 2 = G`, the parent `532 + 2^S 3^E n` satisfies
`Q(532 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+7)(n))`. At `S = 48` the upper arm stops at 2 and reverses
the legal odd letter from `1 + 2·3^(E+24) n`. -/
theorem ladder532 (G S E n : ℕ) (hS : S = 48 + G % 2) (hE : 2*E + 42 + G % 2 = G) :
    (P (532 + 2^S*3^E*n) ↔ P (9*(532 + 2^S*3^E*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G+7)*n)) := by
  subst hS
  have lo : P (532 + 2^(48 + G % 2)*3^E*n) ↔ P (1 + 2^G*n) := by
    rw [show 48 + G % 2 = 22 + (26 + G % 2) by omega, centre_one hp run532.1 run532.2]
    rw [show 26 + G % 2 + 2*(E+8) = G by omega]
  have up : P (9*(532 + 2^(48 + G % 2)*3^E*n) - 1) ↔ P (1 + 2^(G+7)*n) := by
    rw [ninefold 532 _ (by decide), show 9*532 - 1 = 4787 by norm_num,
      show 9*(2^(48 + G % 2)*3^E*n) = 2^(48 + G % 2)*3^(E+2)*n by ring]
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · rw [h, Nat.add_zero, centre_two hp run4787a.1 run4787a.2]
      rw [show 1 + 2*(E+2+22) = G + 7 by omega]
    · rw [h, show (48:ℕ) + 1 = 49 + 0 from rfl, centre_one hp run4787b.1 run4787b.2]
      rw [show 0 + 2*(E+2+23) = G + 7 by omega]
  rw [lo, up]

/-- **Row 314 at the original wallet, every height `a ≥ 57`.** With `46 + 162m = 2^a n`, the
callback at `82 + 288m` follows from `TriplingAgreementBelowWith rank P (82 + 288m)`: buy the
6004 gate and the 532 gate at the common lower grade `a - 3`, which give
`X_a ↔ X_(a-3) ↔ X_(a+4)`. Both gates are row-224 parents, so at `rank` they are their own value,
and both prices hold at every height by `key6004` / `key532`.
`ThreeOriginalPrices.q314_original` needs `a ≥ 73`. -/
theorem q314_centre314 (m a n : ℕ) (ha : 57 ≤ a) (h : 46 + 162*m = 2^a*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*m)) :
    P (82 + 288*m) ↔ P (9*(82 + 288*m) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  rw [src314 hp m a n h]
  obtain ⟨q, hq1, hq⟩ : ∃ q, q ≤ 1 ∧ (a+1) % 2 = q := ⟨(a+1) % 2, by omega, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, 2*F + 57 + q = a := ⟨(a - 57 - q)/2, by omega⟩
  have hsrc : rank (82 + 288*m) = 82 + 288*m :=
    rank_bottom _ (Or.inr (Or.inr (by omega)))
  have h16 : (2:ℕ)^(a+4)*n = 16*(2^a*n) := by rw [pow_add]; ring
  -- the 6004 gate at the lower grade `2F + 54 + q = a - 3`
  have g1 : P (1 + 2^(2*F+54+q)*n) ↔ P (1 + 2^(2*F+54+q+3)*n) := by
    rw [← ladder6004 hp (2*F+54+q) (45+q) (F+8) n (by omega) (by omega)]
    obtain ⟨m288, m9, pos⟩ := gate_facts 6004 (45+q) (F+8) n (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by omega)
    apply below _ pos m9
    rw [rank_bottom _ (Or.inl m288), hsrc]
    have pp := pay (45+q) (2*F+16) 54036 (F+10) n hn
      (le_trans (by norm_num : (54036:ℕ) ≤ 2^45) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (key6004 F)
    have e1 : (2:ℕ)^(45+q)*2^(2*F+16)*n = 2^(a+4)*n := by
      rw [← pow_add, show 45 + q + (2*F+16) = a + 4 by omega]
    have e2 : (2:ℕ)^(45+q)*3^(F+10)*n = 9*(2^(45+q)*3^(F+8)*n) := by
      rw [show F + 10 = (F+8) + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [e1, e2, h16, ← h] at pp
    obtain ⟨A, hA⟩ : ∃ A, (2:ℕ)^(45+q)*3^(F+8)*n = A := ⟨_, rfl⟩
    rw [hA] at pp ⊢
    omega
  -- the 532 gate at the same lower grade
  have g2 : P (1 + 2^(2*F+54+q)*n) ↔ P (1 + 2^(2*F+54+q+7)*n) := by
    rw [← ladder532 hp (2*F+54+q) (48+q) (F+6) n (by omega) (by omega)]
    obtain ⟨m288, m9, pos⟩ := gate_facts 532 (48+q) (F+6) n (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by omega)
    apply below _ pos m9
    rw [rank_bottom _ (Or.inl m288), hsrc]
    have pp := pay (48+q) (2*F+13) 4788 (F+8) n hn
      (le_trans (by norm_num : (4788:ℕ) ≤ 2^48) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (key532 F)
    have e1 : (2:ℕ)^(48+q)*2^(2*F+13)*n = 2^(a+4)*n := by
      rw [← pow_add, show 48 + q + (2*F+13) = a + 4 by omega]
    have e2 : (2:ℕ)^(48+q)*3^(F+8)*n = 9*(2^(48+q)*3^(F+6)*n) := by
      rw [show F + 8 = (F+6) + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [e1, e2, h16, ← h] at pp
    obtain ⟨A, hA⟩ : ∃ A, (2:ℕ)^(48+q)*3^(F+6)*n = A := ⟨_, rfl⟩
    rw [hA] at pp ⊢
    omega
  rw [show 2*F+54+q+3 = a by omega] at g1
  rw [show 2*F+54+q+7 = a + 4 by omega] at g2
  exact g1.symm.trans g2

end CollatzConjecture.ThreeCentre314
