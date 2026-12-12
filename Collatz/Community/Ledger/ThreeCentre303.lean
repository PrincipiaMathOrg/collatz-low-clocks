import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 303 at the original Three wallet from height 56: the centres 1396 and 532

`ThreeSourceNormalForms.src303` reads the row-303 callback at height `a` as
`X_(a-1)(n) ↔ X_(a+1)(n)` with `X_G(n) := P(1 + 2^G n)`. Two row-224 parents carry ladders whose
two arms differ by FIVE and by SEVEN grades: `Q(1396 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+5)(n))`
(`ladder1396`, `S = 43 + G % 2`) and `Q(532 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+7)(n))`
(`ladder532`, `S = 48 + G % 2`). Bought at the SAME lower grade `G = a - 6` they give
`X_(a-1) ↔ X_(a-6) ↔ X_(a+1)`, the whole row-303 callback (`q303_centre303`).

Both gates lie strictly below the source for every `a ≥ 56`, and the price is a two-step
recurrence, not a finite table: with `a = 2F + 56 + a % 2` the 1396 gate costs
`2^(43 + a%2) 3^(F+7)` against the source slope `2^a/3`, which is the inequality
`3^(F+8) + 1 ≤ 2^(2F+13)`, and the 532 gate costs `2^(48 + a%2) 3^(F+4)`, which is
`3^(F+5) + 1 ≤ 2^(2F+8)`. Each propagates from its base by `ThreeOriginalPrices.gap`
(`K 3^F < 4^F` from `F` to `F+1`), so ALL heights are covered, with no height bound beyond 56.
Both bases are sharp: `6·3^6 > 4^6` and `3·3^3 > 4^3`, so `a = 55` fails both gates, and 56 is
the exact cutoff for this pair. `ThreeOriginalPrices.q303_original` needs `a ≥ 74` with the
gap-one centre 7444; note n-c407df3af1 gives 70 with a two-gate route.
No Low0, no scaling law, no rank change. -/

namespace CollatzConjecture.ThreeCentre303
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## Centre runs (checked by `decide`). Row-224 centre 1396: 24 steps to 2 and 25 to 1, 9 odd;
upper 12563 = 9·1396 − 1: 43 steps to 2 and 44 to 1, 19 odd. Row-224 centre 532: 21 steps to 2
and 22 to 1, 8 odd; upper 4787 = 9·532 − 1: 48 steps to 2 and 49 to 1, 23 odd. -/

theorem run1396 : shortcutStep^[25] 1396 = 1 ∧ oddc 25 1396 = 9 := by decide
theorem run12563a : shortcutStep^[43] 12563 = 2 ∧ oddc 43 12563 = 18 + 1 := by decide
theorem run12563b : shortcutStep^[44] 12563 = 1 ∧ oddc 44 12563 = 19 := by decide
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

/-- **The price recurrence for the 1396 gate**, covering every height: `3^(F+8) + 1 ≤ 2^(2F+13)`.
Base `F = 0`: `6561 + 1 ≤ 8192`. Propagated by `gap 6 7`, and `6·3^6 = 4374 > 4096 = 4^6`, so the
base is sharp. -/
theorem key1396 (F : ℕ) : 3^(F+8) + 1 ≤ 2^(2*F+13) := by
  have g := gap 6 7 (F+7) (by norm_num) (by omega)
  have e1 : (4:ℕ)^(F+7) = 2*2^(2*F+13) := by
    rw [show (4:ℕ)^(F+7) = 2^(2*(F+7)) by rw [pow_mul]; norm_num,
      show 2*(F+7) = (2*F+13) + 1 by omega, pow_succ]
    ring
  have e2 : 6*(3:ℕ)^(F+7) = 2*3^(F+8) := by rw [show F + 8 = (F+7) + 1 by omega, pow_succ]; ring
  rw [e1, e2] at g
  omega

/-- **The price recurrence for the 532 gate**, covering every height: `3^(F+5) + 1 ≤ 2^(2F+8)`.
Base `F = 0`: `243 + 1 ≤ 256`. Propagated by `gap 3 4`, and `3·3^3 = 81 > 64 = 4^3`, so the base
is sharp. -/
theorem key532 (F : ℕ) : 3^(F+5) + 1 ≤ 2^(2*F+8) := by
  have g := gap 3 4 (F+4) (by norm_num) (by omega)
  have e1 : (4:ℕ)^(F+4) = 2^(2*F+8) := by rw [show (4:ℕ)^(F+4) = 2^(2*(F+4)) by rw [pow_mul]; norm_num,
    show 2*(F+4) = 2*F+8 by omega]
  have e2 : 3*(3:ℕ)^(F+4) = 3^(F+5) := by rw [show F + 5 = (F+4) + 1 by omega, pow_succ]; ring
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

/-- **Gap-five ladder on the row-224 centre 1396.** For `S = 43 + G % 2` and
`2E + 36 + G % 2 = G`, the parent `1396 + 2^S 3^E n` satisfies
`Q(1396 + 2^S 3^E n) ↔ (X_G(n) ↔ X_(G+5)(n))`. At `S = 43` the upper arm stops at 2 and reverses
the legal odd letter from `1 + 2·3^(E+20) n`. -/
theorem ladder1396 (G S E n : ℕ) (hS : S = 43 + G % 2) (hE : 2*E + 36 + G % 2 = G) :
    (P (1396 + 2^S*3^E*n) ↔ P (9*(1396 + 2^S*3^E*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G+5)*n)) := by
  subst hS
  have lo : P (1396 + 2^(43 + G % 2)*3^E*n) ↔ P (1 + 2^G*n) := by
    rw [show 43 + G % 2 = 25 + (18 + G % 2) by omega, centre_one hp run1396.1 run1396.2]
    rw [show 18 + G % 2 + 2*(E+9) = G by omega]
  have up : P (9*(1396 + 2^(43 + G % 2)*3^E*n) - 1) ↔ P (1 + 2^(G+5)*n) := by
    rw [ninefold 1396 _ (by decide), show 9*1396 - 1 = 12563 by norm_num,
      show 9*(2^(43 + G % 2)*3^E*n) = 2^(43 + G % 2)*3^(E+2)*n by ring]
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · rw [h, Nat.add_zero, centre_two hp run12563a.1 run12563a.2]
      rw [show 1 + 2*(E+2+18) = G + 5 by omega]
    · rw [h, show (43:ℕ) + 1 = 44 + 0 from rfl, centre_one hp run12563b.1 run12563b.2]
      rw [show 0 + 2*(E+2+19) = G + 5 by omega]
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

/-- **Row 303 at the original wallet, every height `a ≥ 56`.** With `272 + 432i = 2^a n`, the
callback at `91 + 144i` follows from `TriplingAgreementBelowWith rank P (91 + 144i)`: buy the
1396 gate and the 532 gate at the common lower grade `a - 6`, which give
`X_(a-1) ↔ X_(a-6) ↔ X_(a+1)`. Both gates are row-224 parents, so at `rank` they are their own
value, and both prices hold at every height by `key1396` / `key532`.
`ThreeOriginalPrices.q303_original` needs `a ≥ 74`. -/
theorem q303_centre303 (i a n : ℕ) (ha : 56 ≤ a) (h : 272 + 432*i = 2^a*n)
    (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  rw [src303 hp i a n (by omega) h]
  obtain ⟨r, hr1, hr⟩ : ∃ r, r ≤ 1 ∧ a % 2 = r := ⟨a % 2, by omega, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, 2*F + 56 + r = a := ⟨(a - 56 - r)/2, by omega⟩
  have hsrc : rank (91 + 144*i) = 91 + 144*i :=
    rank_bottom _ (Or.inr (Or.inl (by omega)))
  -- the 1396 gate at the lower grade `2F + 50 + r = a - 6`
  have g1 : P (1 + 2^(2*F+50+r)*n) ↔ P (1 + 2^(2*F+50+r+5)*n) := by
    rw [← ladder1396 hp (2*F+50+r) (43+r) (F+7) n (by omega) (by omega)]
    obtain ⟨m288, m9, pos⟩ := gate_facts 1396 (43+r) (F+7) n (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by omega)
    apply below _ pos m9
    rw [rank_bottom _ (Or.inl m288), hsrc]
    have pp := pay (43+r) (2*F+13) 4188 (F+8) n hn
      (le_trans (by norm_num : (4188:ℕ) ≤ 2^43) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (key1396 F)
    have e1 : (2:ℕ)^(43+r)*2^(2*F+13)*n = 2^a*n := by
      rw [← pow_add, show 43 + r + (2*F+13) = a by omega]
    have e2 : (2:ℕ)^(43+r)*3^(F+8)*n = 3*(2^(43+r)*3^(F+7)*n) := by
      rw [show F + 8 = (F+7) + 1 by omega, pow_succ]; ring
    rw [e1, e2, ← h] at pp
    obtain ⟨A, hA⟩ : ∃ A, (2:ℕ)^(43+r)*3^(F+7)*n = A := ⟨_, rfl⟩
    rw [hA] at pp ⊢
    omega
  -- the 532 gate at the same lower grade
  have g2 : P (1 + 2^(2*F+50+r)*n) ↔ P (1 + 2^(2*F+50+r+7)*n) := by
    rw [← ladder532 hp (2*F+50+r) (48+r) (F+4) n (by omega) (by omega)]
    obtain ⟨m288, m9, pos⟩ := gate_facts 532 (48+r) (F+4) n (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by omega)
    apply below _ pos m9
    rw [rank_bottom _ (Or.inl m288), hsrc]
    have pp := pay (48+r) (2*F+8) 1596 (F+5) n hn
      (le_trans (by norm_num : (1596:ℕ) ≤ 2^48) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (key532 F)
    have e1 : (2:ℕ)^(48+r)*2^(2*F+8)*n = 2^a*n := by
      rw [← pow_add, show 48 + r + (2*F+8) = a by omega]
    have e2 : (2:ℕ)^(48+r)*3^(F+5)*n = 3*(2^(48+r)*3^(F+4)*n) := by
      rw [show F + 5 = (F+4) + 1 by omega, pow_succ]; ring
    rw [e1, e2, ← h] at pp
    obtain ⟨A, hA⟩ : ∃ A, (2:ℕ)^(48+r)*3^(F+4)*n = A := ⟨_, rfl⟩
    rw [hA] at pp ⊢
    omega
  rw [show a - 1 = 2*F+50+r+5 by omega, show a + 1 = 2*F+50+r+7 by omega]
  exact g1.symm.trans g2

end CollatzConjecture.ThreeCentre303
