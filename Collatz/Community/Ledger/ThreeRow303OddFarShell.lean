import Collatz.Community.Ledger.ThreeRow314EvenFarShell

/-! # Row 303 at the original Three wallet, every odd height `a = 2e+1 ≥ 17`: far half-shells `V ≥ 11`

Strategy I (@anton). Row-303 parent `B = 91 + 144 i` with `272 + 432 i = 2^(2e+1) n`,
`e ≥ 8`. Shell `V`: `X = 3^e n + 1 = 2^V w`; far half: `3^V w ≡ 1 (mod 4)` (the half without the shell
wall point `3^V w = -1`). For EVERY odd height `a = 2e+1 ≥ 17` and EVERY `V ≥ 11` the callback
`P B ↔ P (9B - 1)` follows from `TriplingAgreementBelowWith rank P B` at the ORIGINAL rank, using two
row-224 helpers below `B` that are the same affine functions of `m = 3^(e-6) n` (so `X = 729 m + 1`) at
every height: `H1 = 324 m - 8 = 4·3^(e-2) n - 8` and `H2 = 4096 m - 44 = 2^12·3^(e-6) n - 44`.

Write `V = u + 11`, `Y = 2^u w`, so `729 m + 1 = 2^11 Y`, `Y = 236 + 729 z`, `m = 663 + 2^11 z`. Joins:
* `B`: one step to `1 + 4^e n`, the ladder `T^2 (1 + 4s) = 1 + 3s` (`e` times) to `X = 2^11 Y`, 11 halvings
  to `Y`; `T^7 H1 = 64 Y`, 6 halvings to `Y` (zero class);
* `T^11 (9 H1 - 1) = 108 Y - 1`, escalator 2 steps to `243 Y - 1`; `T^23 (9 H2 - 1) = 243 Y - 1`;
* `T^13 H2 = 1024 Y - 1`, escalator `u + 10` steps to `3^(V-1) w - 1`;
* `9B - 1`: one step to `1 + 4^e (3n)`, ladder to `1 + 3^(e+1) n = 6144 Y - 2`, one halving, escalator
  `u + 10` to `3^V w - 1`; on the far half `3^(V-1) w - 1` and `3^V w - 1` meet after two steps.
Price: `3·2^12·3^(e-6) < 2^(2e+1)` for `e ≥ 8`, so both helpers lie below `B`.

Found and replayed by the strategy-I search (jobs strategy-i-graph-v1, strategy-i-uniform-v1; exact
replay 150 parents per height at a = 17..51). Reuses the landed lemmas of
`ThreeRow314EvenFarShell` (@mali's workers; framework @DreamingOfClouds, @erichou). No axiom. -/

namespace CollatzConjecture.StrategyI.ThreeRow303OddFarShell
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem half_iff (x : ℕ) : P (2*x) ↔ P x := by
  rw [hp (2*x), ThreeRow314EvenFarShell.step_half]

/-- `j` halvings. -/
theorem pow2_iff : ∀ (j x : ℕ), P (2^j*x) ↔ P x
  | 0, x => by simp
  | j+1, x => by
    rw [show 2^(j+1)*x = 2*(2^j*x) by ring]
    exact (half_iff hp _).trans (pow2_iff j x)

/-- `B = 91 + 144 i` is odd: one step to `137 + 216 i`. -/
theorem entry303 (i : ℕ) : P (91 + 144*i) ↔ P (137 + 216*i) := by
  rw [hp (91 + 144*i), show 91 + 144*i = 1 + 2*(45 + 72*i) by ring, step_one_two]
  rw [show 2 + 3*(45 + 72*i) = 137 + 216*i by ring]

/-- `9B - 1 = 2 (409 + 648 i)`: one halving. -/
theorem uentry303 (i : ℕ) : P (9*(91 + 144*i) - 1) ↔ P (409 + 648*i) := by
  rw [show 9*(91 + 144*i) - 1 = 2*(409 + 648*i) by omega]
  exact half_iff hp _

/-! Decided centre runs (`Y = 236 + 729 z`, `m = 663 + 2^11 z`). -/
omit hp in
theorem d1 : shortcutStep^[7] 214804 = 15104 ∧ oddc 7 214804 = 2 := by decide
omit hp in
theorem d2 : shortcutStep^[11] 1933235 = 25487 ∧ oddc 11 1933235 = 3 := by decide
omit hp in
theorem d3 : shortcutStep^[13] 2715604 = 241663 ∧ oddc 13 2715604 = 6 := by decide
omit hp in
theorem d4 : shortcutStep^[23] 24440435 = 57347 ∧ oddc 23 24440435 = 9 := by decide

/-- The four helper arms (independent of the height). -/
theorem arms303 (m Y z : ℕ) (hY : Y = 236 + 729*z) (hm : m = 663 + 2048*z) :
    (P (324*m - 8) ↔ P (64*Y)) ∧ (P (9*(324*m - 8) - 1) ↔ P (108*Y - 1)) ∧
    (P (4096*m - 44) ↔ P (1024*Y - 1)) ∧ (P (9*(4096*m - 44) - 1) ↔ P (243*Y - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ThreeRow314EvenFarShell.run_iff hp 7 214804 (5184*z) _ _ _ _
      (by rw [hm]; norm_num <;> omega) d1 (by rw [hY]; norm_num <;> omega)
  · exact ThreeRow314EvenFarShell.run_iff hp 11 1933235 (2916*z) _ _ _ _
      (by rw [hm]; norm_num <;> omega) d2 (by rw [hY]; norm_num <;> omega)
  · exact ThreeRow314EvenFarShell.run_iff hp 13 2715604 (1024*z) _ _ _ _
      (by rw [hm]; norm_num <;> omega) d3 (by rw [hY]; norm_num <;> omega)
  · exact ThreeRow314EvenFarShell.run_iff hp 23 24440435 (9*z) _ _ _ _
      (by rw [hm]; norm_num <;> omega) d4 (by rw [hY]; norm_num <;> omega)

omit hp in
/-- Coordinates: `236 = 2^-11 mod 729` (`236·2^11 = 1 + 729·663`). -/
theorem coords303 (m Y : ℕ) (hX : 729*m + 1 = 2048*Y) :
    ∃ z, Y = 236 + 729*z ∧ m = 663 + 2048*z := by
  have c1 : Y + 729*(663*Y) = 236 + 729*(236*m) := by omega
  have c2 : Y = 236 + 729*(236*m - 663*Y) := by omega
  exact ⟨236*m - 663*Y, c2, by omega⟩

omit hp in
/-- Rows, residues and the price `3·2^12·3^(e-6) < 2^(2e+1)` (here `A = 3^s n ≤ Q = 4^s n`). -/
theorem facts303 (i Q A m Y : ℕ) (h' : 136 + 216*i = 65536*Q) (hAQ : A ≤ Q) (hm : m = 9*A)
    (hX : 729*m + 1 = 2048*Y) :
    (Bottom (324*m - 8) ∧ 0 < 324*m - 8 ∧ (324*m - 8) % 9 = 1 ∧ 324*m - 8 < 91 + 144*i) ∧
    (Bottom (4096*m - 44) ∧ 0 < 4096*m - 44 ∧ (4096*m - 44) % 9 = 1 ∧
      4096*m - 44 < 91 + 144*i) ∧
    Bottom (91 + 144*i) := by
  unfold Bottom
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- Far-half merge: for `c = 3^(u+10) w` with `3c ≡ 1 (mod 4)`, `c - 1` and `3c - 1` meet in two steps. -/
theorem tail303 (u w : ℕ) (hw : 3^(u+11)*w % 4 = 1) :
    P (3^(u+10)*w - 1) ↔ P (3^(u+10)*(3*w) - 1) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(u+10)*w := ⟨_, rfl⟩
  have ec : 3^(u+11)*w = 3*c := by rw [hc]; ring
  rw [ec] at hw
  have c4 : c % 4 = 3 := by omega
  have g3 : 3^(u+10)*(3*w) = 3*c := by rw [hc]; ring
  rw [← hc, g3, show c - 1 = 4*(c/4) + 2 by omega, ThreeRow314EvenFarShell.two_odd hp,
    show 3*c - 1 = 4*(3*(c/4) + 2) by omega, ThreeRow314EvenFarShell.two_even hp]

/-- **Row 303, every odd height `2e+1 ≥ 17`, far half-shells `V ≥ 11`**: the callback at the
original Three rank, with the two row-224 helpers `324 m - 8` and `4096 m - 44` (`m = 3^(e-6) n`). -/
theorem q303_odd_far_shell (e i n V w : ℕ) (he : 8 ≤ e) (h : 272 + 432*i = 2^(2*e+1)*n)
    (hV : 11 ≤ V) (hs : 3^e*n + 1 = 2^V*w) (hw : 3^V*w % 4 = 1)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 11 := ⟨V - 11, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, e = s + 8 := ⟨e - 8, by omega⟩
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hw; exact absurd hw (by decide)
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^u*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 3^s*n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4^s*n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 9*A := ⟨_, rfl⟩
  have hX : 729*m + 1 = 2048*Y := by
    have e1 : 729*m + 1 = 3^(s+8)*n + 1 := by rw [hm, hA]; ring
    have e2 : 2048*Y = 2^(u+11)*w := by rw [hY]; ring
    exact e1.trans (hs.trans e2.symm)
  have h' : 136 + 216*i = 65536*Q := by
    have e : 2^(2*(s+8)+1)*n = 2*(65536*Q) := by
      rw [hQ, pow_succ, pow_mul, show (2:ℕ)^2 = 4 by norm_num]; ring
    have := h.trans e
    omega
  have hAQ : A ≤ Q := by
    rw [hA, hQ]; exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by norm_num) s)
  have Y1 : 1 ≤ Y := by omega
  -- ladders
  have LB : P (1 + 65536*Q) ↔ P (1 + 6561*A) := by
    have e1 : 1 + 4^(s+8)*n = 1 + 65536*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+8)*n = 1 + 6561*A := by rw [hA]; ring
    exact (ThreeRow314EvenFarShell.pc (P := P) e1).symm.trans
      ((ThreeRow314EvenFarShell.ladder_iff hp (s+8) n).trans (ThreeRow314EvenFarShell.pc (P := P) e2))
  have LU : P (1 + 196608*Q) ↔ P (1 + 19683*A) := by
    have e1 : 1 + 4^(s+8)*(3*n) = 1 + 196608*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+8)*(3*n) = 1 + 19683*A := by rw [hA]; ring
    exact (ThreeRow314EvenFarShell.pc (P := P) e1).symm.trans
      ((ThreeRow314EvenFarShell.ladder_iff hp (s+8) (3*n)).trans
        (ThreeRow314EvenFarShell.pc (P := P) e2))
  have H11 : P (2048*Y) ↔ P Y := by
    have := pow2_iff hp 11 Y; norm_num at this; exact this
  have H6 : P (64*Y) ↔ P Y := by
    have := pow2_iff hp 6 Y; norm_num at this; exact this
  -- lower label: B ~ Y
  have Bc : P (91 + 144*i) ↔ P Y := by
    have a1 : 137 + 216*i = 1 + 65536*Q := by omega
    have a2 : 1 + 6561*A = 2048*Y := by omega
    exact (entry303 hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a1).trans
      (LB.trans ((ThreeRow314EvenFarShell.pc (P := P) a2).trans H11)))
  -- upper label: 9B - 1 ~ 3^(u+10) (3w) - 1
  have Uc : P (9*(91 + 144*i) - 1) ↔ P (3^(u+10)*(3*w) - 1) := by
    have a3 : 409 + 648*i = 1 + 196608*Q := by omega
    have a4 : 1 + 19683*A = 2*(3072*Y - 1) := by omega
    have e3 : 3072*Y = 2^(u+10)*(3*w) := by rw [hY]; ring
    have esc3 : P (3072*Y - 1) ↔ P (3^(u+10)*(3*w) - 1) := by
      rw [e3]; exact ThreeRow314EvenFarShell.esc_iff hp (u+10) (3*w) (by omega)
    exact (uentry303 hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a3).trans (LU.trans
      ((ThreeRow314EvenFarShell.pc (P := P) a4).trans ((half_iff hp _).trans esc3))))
  -- escalators on the helper side
  have E2 : P (108*Y - 1) ↔ P (243*Y - 1) := by
    have := ThreeRow314EvenFarShell.esc_iff hp 2 (27*Y) (by omega)
    rw [show 2^2*(27*Y) = 108*Y by ring, show 3^2*(27*Y) = 243*Y by ring] at this
    exact this
  have E3 : P (1024*Y - 1) ↔ P (3^(u+10)*w - 1) := by
    rw [show 1024*Y = 2^(u+10)*w by rw [hY]; ring]
    exact ThreeRow314EvenFarShell.esc_iff hp (u+10) w w1
  have M : P (3^(u+10)*w - 1) ↔ P (3^(u+10)*(3*w) - 1) := tail303 hp u w hw
  obtain ⟨z, hYz, hmz⟩ := coords303 m Y hX
  obtain ⟨aH1, aU1, aH2, aU2⟩ := arms303 hp m Y z hYz hmz
  obtain ⟨f1, f2, bB⟩ := facts303 i Q A m Y h' hAQ hm hX
  -- the helpers, bought below B at the original rank
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 91 + 144*i → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy _ f1.1 f1.2.1 f1.2.2.1 f1.2.2.2
  have b2 := buy _ f2.1 f2.2.1 f2.2.2.1 f2.2.2.2
  exact Bc.trans ((aH1.trans H6).symm.trans (b1.trans ((aU1.trans E2).trans (aU2.symm.trans
    (b2.symm.trans ((aH2.trans E3).trans (M.trans Uc.symm)))))))

/-- **The residual on the whole shell `V ≥ 11` (both halves), odd heights `2e+1 ≥ 17`**: the callback is
equivalent to the comparison of the two consecutive escalator tops `3^(V-1) w - 1` and `3^V w - 1`. On the far
half they meet in two steps (`q303_odd_far_shell`); on the near half (`3^V w ≡ 3 mod 4`) this comparison is
exactly what is left. -/
theorem q303_odd_shell_iff (e i n V w : ℕ) (he : 8 ≤ e) (h : 272 + 432*i = 2^(2*e+1)*n)
    (hV : 11 ≤ V) (hs : 3^e*n + 1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91 + 144*i)) :
    (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) ↔ (P (3^(V-1)*w - 1) ↔ P (3^V*w - 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 11 := ⟨V - 11, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, e = s + 8 := ⟨e - 8, by omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^u*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 3^s*n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4^s*n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 9*A := ⟨_, rfl⟩
  have hX : 729*m + 1 = 2048*Y := by
    have e1 : 729*m + 1 = 3^(s+8)*n + 1 := by rw [hm, hA]; ring
    have e2 : 2048*Y = 2^(u+11)*w := by rw [hY]; ring
    exact e1.trans (hs.trans e2.symm)
  have h' : 136 + 216*i = 65536*Q := by
    have e : 2^(2*(s+8)+1)*n = 2*(65536*Q) := by
      rw [hQ, pow_succ, pow_mul, show (2:ℕ)^2 = 4 by norm_num]; ring
    have := h.trans e
    omega
  have hAQ : A ≤ Q := by
    rw [hA, hQ]; exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by norm_num) s)
  have Y1 : 1 ≤ Y := by omega
  have LB : P (1 + 65536*Q) ↔ P (1 + 6561*A) := by
    have e1 : 1 + 4^(s+8)*n = 1 + 65536*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+8)*n = 1 + 6561*A := by rw [hA]; ring
    exact (ThreeRow314EvenFarShell.pc (P := P) e1).symm.trans
      ((ThreeRow314EvenFarShell.ladder_iff hp (s+8) n).trans (ThreeRow314EvenFarShell.pc (P := P) e2))
  have LU : P (1 + 196608*Q) ↔ P (1 + 19683*A) := by
    have e1 : 1 + 4^(s+8)*(3*n) = 1 + 196608*Q := by rw [hQ]; ring
    have e2 : 1 + 3^(s+8)*(3*n) = 1 + 19683*A := by rw [hA]; ring
    exact (ThreeRow314EvenFarShell.pc (P := P) e1).symm.trans
      ((ThreeRow314EvenFarShell.ladder_iff hp (s+8) (3*n)).trans
        (ThreeRow314EvenFarShell.pc (P := P) e2))
  have H11 : P (2048*Y) ↔ P Y := by
    have := pow2_iff hp 11 Y; norm_num at this; exact this
  have H6 : P (64*Y) ↔ P Y := by
    have := pow2_iff hp 6 Y; norm_num at this; exact this
  have Bc : P (91 + 144*i) ↔ P Y := by
    have a1 : 137 + 216*i = 1 + 65536*Q := by omega
    have a2 : 1 + 6561*A = 2048*Y := by omega
    exact (entry303 hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a1).trans
      (LB.trans ((ThreeRow314EvenFarShell.pc (P := P) a2).trans H11)))
  have Uc : P (9*(91 + 144*i) - 1) ↔ P (3^(u+10)*(3*w) - 1) := by
    have a3 : 409 + 648*i = 1 + 196608*Q := by omega
    have a4 : 1 + 19683*A = 2*(3072*Y - 1) := by omega
    have e3 : 3072*Y = 2^(u+10)*(3*w) := by rw [hY]; ring
    have esc3 : P (3072*Y - 1) ↔ P (3^(u+10)*(3*w) - 1) := by
      rw [e3]; exact ThreeRow314EvenFarShell.esc_iff hp (u+10) (3*w) (by omega)
    exact (uentry303 hp i).trans ((ThreeRow314EvenFarShell.pc (P := P) a3).trans (LU.trans
      ((ThreeRow314EvenFarShell.pc (P := P) a4).trans ((half_iff hp _).trans esc3))))
  have E2 : P (108*Y - 1) ↔ P (243*Y - 1) := by
    have := ThreeRow314EvenFarShell.esc_iff hp 2 (27*Y) (by omega)
    rw [show 2^2*(27*Y) = 108*Y by ring, show 3^2*(27*Y) = 243*Y by ring] at this
    exact this
  have E3 : P (1024*Y - 1) ↔ P (3^(u+10)*w - 1) := by
    rw [show 1024*Y = 2^(u+10)*w by rw [hY]; ring]
    exact ThreeRow314EvenFarShell.esc_iff hp (u+10) w w1
  obtain ⟨z, hYz, hmz⟩ := coords303 m Y hX
  obtain ⟨aH1, aU1, aH2, aU2⟩ := arms303 hp m Y z hYz hmz
  obtain ⟨f1, f2, bB⟩ := facts303 i Q A m Y h' hAQ hm hX
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 91 + 144*i → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy _ f1.1 f1.2.1 f1.2.2.1 f1.2.2.2
  have b2 := buy _ f2.1 f2.2.1 f2.2.2.1 f2.2.2.2
  have L : P (91 + 144*i) ↔ P (3^(u+10)*w - 1) :=
    Bc.trans ((aH1.trans H6).symm.trans (b1.trans ((aU1.trans E2).trans (aU2.symm.trans
      (b2.symm.trans (aH2.trans E3))))))
  rw [show u + 11 - 1 = u + 10 by omega, show 3^(u+11)*w = 3^(u+10)*(3*w) by ring]
  exact ⟨fun hq => L.symm.trans (hq.trans Uc), fun hr => L.trans (hr.trans Uc.symm)⟩

end CollatzConjecture.StrategyI.ThreeRow303OddFarShell

#print axioms CollatzConjecture.StrategyI.ThreeRow303OddFarShell.q303_odd_far_shell
#print axioms CollatzConjecture.StrategyI.ThreeRow303OddFarShell.q303_odd_shell_iff
