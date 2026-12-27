import Collatz.Community.Ledger.ThreeRow314Height22FarShell

/-! # Row 314 at the original Three wallet, height 41: the far half-shells `V ≥ 7`

Row-314 parent `B = 82 + 288k` with `46 + 162k = 2^41 n`. Shell `V`: `3^22 n + 1 = 2^V w`
(`V = v₂(n - ν)`, `ν = -3^(-22)`); far half: `3^V w ≡ 1 (mod 4)`. For EVERY `V ≥ 7` the callback
follows from `TriplingAgreementBelowWith rank P B` at the original rank, with five bottom helpers
that are fixed affine functions of `n` (independent of `V`):
`h1 = (2^41 n + 692)/9`, `h2 = (2^30 n - 236)/9` (row 314), `h3 = 2^10 3^20 n + 91`,
`h5 = 2^18 3^15 n + 91` (row 303), `h4 = 2^21 3^13 n + 82` (row 314).
Germs at `ν`: `L=(2,43) -h1- (2,32) -h2- (-1,21) ~ (-1,22) -h3- (-17,287) -h4- (-17,285) -h5- (-1,23)=U`;
the only `V`-dependent join is `(-1,21) ~ (-1,22)`: escalator, then two steps on the far half.

Coordinates `V = u + 7`, `Y = 2^u w`, `3^22 n + 1 = 128 Y`, `Y = 1653144413621 + 3^26 z`,
`n = 6743 + 10368 z`, `B = 26360913443888242 + 2^52·9 z`.

Method: the shell ladder of @mali (n-85d3e588c8, `ThreeRow314Height22FarShell`, whose `escalator`,
`esc_iff`, `two_odd`, `two_even` are reused); an independent 7-helper far-half chain for odd `a ≥ 41`,
`V ≥ 8`, is @mali's n-492725ccf0. Helper `91 + 2^18 3^15 n`: @erichou (n-5ad072a4e1). -/

namespace CollatzConjecture.ThreeRow314Height41FarShell
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.ThreeRow314Height22FarShell (escalator)

/-! Decided centre runs. -/
theorem dB : shortcutStep^[52] 26360913443888242 = 44634899167769 ∧
    oddc 52 26360913443888242 = 27 := by decide +kernel
theorem dU : shortcutStep^[52] 237248220994994177 = 10846280497767380 ∧
    oddc 52 237248220994994177 = 30 := by decide +kernel
theorem dH1 : shortcutStep^[48] 1647557090243092 = 20409190292 ∧
    oddc 48 1647557090243092 = 20 := by decide +kernel
theorem dU1 : shortcutStep^[48] 14828013812187827 = 44634899167769 ∧
    oddc 48 14828013812187827 = 25 := by decide +kernel
theorem dH2 : shortcutStep^[37] 804471235444 = 1205142277529708 ∧
    oddc 37 804471235444 = 30 := by decide +kernel
theorem dU2 : shortcutStep^[37] 7240241118995 = 20409190292 ∧
    oddc 37 7240241118995 = 18 := by decide +kernel
theorem dH3 : shortcutStep^[17] 24075660509125723 = 97616524479906347 ∧
    oddc 17 24075660509125723 = 12 := by decide +kernel
theorem dU3 : shortcutStep^[17] 216680944582131506 = 3615426832589126 ∧
    oddc 17 216680944582131506 = 7 := by decide +kernel
theorem dH4 : shortcutStep^[28] 22545474495971410 = 97616524479906347 ∧
    oddc 28 22545474495971410 = 19 := by decide +kernel
theorem dU4 : shortcutStep^[28] 202909270463742689 = 32538841493302109 ∧
    oddc 28 202909270463742689 = 16 := by decide +kernel
theorem dH5 : shortcutStep^[25] 25363658807967835 = 32538841493302109 ∧
    oddc 25 25363658807967835 = 16 := by decide +kernel
theorem dU5 : shortcutStep^[25] 228272929271710514 = 10846280497767380 ∧
    oddc 25 228272929271710514 = 13 := by decide +kernel

/-! Coordinates by explicit linear witnesses (`11 = 2^-41 mod 81`, `89 = 3^-26 mod 128`). -/
theorem c1 (k n : ℕ) (h' : 46 + 162*k = 2199023255552*n) :
    n = 20 + 81*(6 + 22*k - 298632787791*n) := by omega

theorem c2a (q Y : ℕ) (hs' : 31381059609*(20 + 81*q) + 1 = 128*Y) :
    q + 55858286104109 + 128*(1767391083760*q) = 128*(89*Y) := by omega

theorem c2b (q Y : ℕ) (e : q + 55858286104109 + 128*(1767391083760*q) = 128*(89*Y)) :
    q + 128*(436392860189 + 1767391083760*q) = 83 + 128*(89*Y) := by omega

theorem c2c (q A B : ℕ) (e2 : q + 128*A = 83 + 128*B) : q = 83 + 128*(q/128) := by
  have h : (q + 128*A) % 128 = (83 + 128*B) % 128 := by rw [e2]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h
  have := Nat.mod_add_div q 128
  omega

theorem c3 (k z Y : ℕ) (h' : 46 + 162*k = 2199023255552*(20 + 81*(83 + 128*z)))
    (hs' : 31381059609*(20 + 81*(83 + 128*z)) + 1 = 128*Y) :
    Y = 1653144413621 + 2541865828329*z ∧ 82 + 288*k = 26360913443888242 + 40532396646334464*z := by
  constructor <;> omega

theorem coords (k n Y : ℕ) (h' : 46 + 162*k = 2199023255552*n)
    (hs' : 31381059609*n + 1 = 128*Y) :
    ∃ z, n = 6743 + 10368*z ∧ Y = 1653144413621 + 2541865828329*z ∧
      82 + 288*k = 26360913443888242 + 40532396646334464*z := by
  obtain ⟨q, hq⟩ : ∃ q, n = 20 + 81*q := ⟨_, c1 k n h'⟩
  subst hq
  obtain ⟨z, hz⟩ : ∃ z, q = 83 + 128*z := ⟨_, c2c q _ _ (c2b q Y (c2a q Y hs'))⟩
  subst hz
  exact ⟨z, by ring, c3 k z Y h' hs'⟩

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- A forced run with a decided centre. -/
theorem run_iff (S c t x x' v o : ℕ) (hx : x = c + 2^S*t)
    (hd : shortcutStep^[S] c = v ∧ oddc S c = o) (hx' : v + 3^o*t = x') : P x ↔ P x' := by
  rw [hx, affine_run hp S c t, hd.1, hd.2, hx']

/-- The twelve fixed arms (`B`, `9B-1`, `h_i`, `9h_i-1`) in the coordinate `z`. -/
theorem arms (z : ℕ) :
    (P (26360913443888242 + 40532396646334464*z) ↔ P (44634899167769 + 3^29*z)) ∧
    (P (9*(26360913443888242 + 40532396646334464*z) - 1) ↔ P (10846280497767380 + 3^34*z)) ∧
    (P (1647557090243092 + 2533274790395904*z) ↔ P (20409190292 + 3^22*z)) ∧
    (P (9*(1647557090243092 + 2533274790395904*z) - 1) ↔ P (44634899167769 + 3^29*z)) ∧
    (P (804471235444 + 1236950581248*z) ↔ P (1205142277529708 + 3^32*z)) ∧
    (P (9*(804471235444 + 1236950581248*z) - 1) ↔ P (20409190292 + 3^22*z)) ∧
    (P (24075660509125723 + 2^17*3^24*z) ↔ P (97616524479906347 + 3^36*z)) ∧
    (P (9*(24075660509125723 + 2^17*3^24*z) - 1) ↔ P (3615426832589126 + 3^33*z)) ∧
    (P (22545474495971410 + 2^28*3^17*z) ↔ P (97616524479906347 + 3^36*z)) ∧
    (P (9*(22545474495971410 + 2^28*3^17*z) - 1) ↔ P (32538841493302109 + 3^35*z)) ∧
    (P (25363658807967835 + 2^25*3^19*z) ↔ P (32538841493302109 + 3^35*z)) ∧
    (P (9*(25363658807967835 + 2^25*3^19*z) - 1) ↔ P (10846280497767380 + 3^34*z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact run_iff hp 52 _ (9*z) _ _ _ _ (by ring) dB (by ring)
  · exact run_iff hp 52 _ (81*z) _ _ _ _ (by norm_num <;> omega) dU (by ring)
  · exact run_iff hp 48 _ (9*z) _ _ _ _ (by ring) dH1 (by ring)
  · exact run_iff hp 48 _ (81*z) _ _ _ _ (by norm_num <;> omega) dU1 (by ring)
  · exact run_iff hp 37 _ (9*z) _ _ _ _ (by ring) dH2 (by ring)
  · exact run_iff hp 37 _ (81*z) _ _ _ _ (by norm_num <;> omega) dU2 (by ring)
  · exact run_iff hp 17 _ (3^24*z) _ _ _ _ (by ring) dH3 (by ring)
  · exact run_iff hp 17 _ (3^26*z) _ _ _ _ (by norm_num <;> omega) dU3 (by ring)
  · exact run_iff hp 28 _ (3^17*z) _ _ _ _ (by ring) dH4 (by ring)
  · exact run_iff hp 28 _ (3^19*z) _ _ _ _ (by norm_num <;> omega) dU4 (by ring)
  · exact run_iff hp 25 _ (3^19*z) _ _ _ _ (by ring) dH5 (by ring)
  · exact run_iff hp 25 _ (3^21*z) _ _ _ _ (by norm_num <;> omega) dU5 (by ring)

/-- The `V`-dependent join `(-1,21) ~ (-1,22)`: escalator of length `u`, then two steps. -/
theorem tail (u w Y : ℕ) (w1 : 1 ≤ w) (hy : Y = 2^u*w) (hw : 3^(u+7)*w % 4 = 1) :
    P (729*Y - 1) ↔ P (2187*Y - 1) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3^(u+6)*w := ⟨_, rfl⟩
  have ec : 3^(u+7)*w = 3*c := by rw [hc]; ring
  rw [ec] at hw
  have c4 : c % 4 = 3 := by omega
  have e1 : 729*Y = 2^u*(729*w) := by rw [hy]; ring
  have e3 : 2187*Y = 2^u*(2187*w) := by rw [hy]; ring
  have g1 : 3^u*(729*w) = c := by rw [hc]; ring
  have g3 : 3^u*(2187*w) = 3*c := by rw [hc]; ring
  clear hy hc
  rw [e1, e3, ThreeRow314Height22FarShell.esc_iff hp u _ (by omega), g1,
    ThreeRow314Height22FarShell.esc_iff hp u _ (by omega), g3,
    show c - 1 = 4*(c/4) + 2 by omega, ThreeRow314Height22FarShell.two_odd hp,
    show 3*c - 1 = 4*(3*(c/4) + 2) by omega, ThreeRow314Height22FarShell.two_even hp]

/-- **Row 314, height 41, far half-shells `V ≥ 7`**: the callback at the original Three rank. -/
theorem q314_a41_far_shell (k n V w : ℕ) (h : 46 + 162*k = 2^41*n) (hV : 7 ≤ V)
    (hs : 3^22*n + 1 = 2^V*w) (hw : 3^V*w % 4 = 1)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 7 := ⟨V - 7, by omega⟩
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hw; exact absurd hw (by decide)
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^u*w := ⟨_, rfl⟩
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^u*w) = 2^(u+7)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, hnz, hYz, hkz⟩ := coords k n Y h' hs'
  have tl := tail hp u w Y w1 hY hw
  clear h hs hw hY hs' h'
  have bB : Bottom (82 + 288*k) := by unfold Bottom; omega
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy (1647557090243092 + 2533274790395904*z) (by unfold Bottom; omega) (by omega)
    (by omega) (by omega)
  have b2 := buy (804471235444 + 1236950581248*z) (by unfold Bottom; omega) (by omega)
    (by omega) (by omega)
  have b3 := buy (24075660509125723 + 2^17*3^24*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  have b4 := buy (22545474495971410 + 2^28*3^17*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  have b5 := buy (25363658807967835 + 2^25*3^19*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  obtain ⟨aB, aU, aH1, aU1, aH2, aU2, aH3, aU3, aH4, aU4, aH5, aU5⟩ := arms hp z
  have j3a : P (1205142277529708 + 3^32*z) ↔ P (729*Y - 1) := by
    rw [hYz]; exact Iff.of_eq (congrArg P (by norm_num <;> omega))
  have j3b : P (3615426832589126 + 3^33*z) ↔ P (2187*Y - 1) := by
    rw [hYz]; exact Iff.of_eq (congrArg P (by norm_num <;> omega))
  rw [hkz]
  exact aB.trans (aU1.symm.trans (b1.symm.trans (aH1.trans (aU2.symm.trans (b2.symm.trans
    ((aH2.trans j3a).trans (tl.trans ((aU3.trans j3b).symm.trans (b3.symm.trans
      (aH3.trans (aH4.symm.trans (b4.trans (aU4.trans (aH5.symm.trans (b5.trans
        (aU5.trans aU.symm))))))))))))))))


end CollatzConjecture.ThreeRow314Height41FarShell
