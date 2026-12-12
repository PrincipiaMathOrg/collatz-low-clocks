import Collatz.Community.Ledger.TriplingProfile214Core

/-!
# Adjacent comparisons `P n ↔ P (n-1)`: the first two levels of the pair chain

For a shortcut-invariant label `P` the adjacent comparison at `n` is settled, or moved to another
exact comparison, by the residue of `n` mod 4 (mod 8 in one case):

* `n = 8t+5`: it holds (`adj_five`), three shortcut steps merge `8t+5` and `8t+4`;
* `n = 4t+2`: it is the adjacent comparison at the smaller `3t+2` (`adj_two`);
* `n = 4c`: it is the tripling comparison `Q P c`, i.e. `P c ↔ P (9c-1)` (`adj_four_iff_Q`);
* `n = 4t+3`: it is `P (9t+8) ↔ P (3t+2)`, i.e. `P (3w+2) ↔ P w` at `w = 3t+2` (`adj_three`);
* `n = 8t+1`: it is `P (9t+2) ↔ P t` (`adj_one`).

Differences: `P x ↔ P (x+2d)` is `P s ↔ P (s+d)` at `x = 2s` and `P (3s+2) ↔ P (3s+2+3d)` at
`x = 2s+1` (`diff_even`, `diff_odd`).

For the (2;1,4) class `k = 22+32j`, where `Q P B` is the adjacent comparison at `y = 4526+6561j`
once the parent `298+432j` is paid (`Profile214AdjacentReduction.reduction_paid`): on `j = 4i` it is
the adjacent comparison at `3395+19683i` (`y_class_zero`), and on `j = 4i+2` it is `Q P (4412+6561i)`
(`y_class_two`).

The class `k = 4t` has the gate `c = 10+432t`: `zero_mod_four`, `zero_mod_four_paid`.
-/

namespace CollatzConjecture.AdjacentPairChain
open Function
open TriplingProfile214 (Q)

private theorem ev (n : ℕ) : shortcutStep (2*n) = n := by
  have e : Even (2*n) := ⟨n, by ring⟩
  rw [shortcutStep, if_pos e]; omega

private theorem od (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  have o : ¬Even (2*n+1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rw [shortcutStep, if_neg o]; omega

private theorem lab {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (h : shortcutStep a = b) : P a ↔ P b := by rw [← h]; exact inv a

/-- `8t+5` and `8t+4` merge after three shortcut steps. -/
theorem adj_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (8*t+5) ↔ P (8*t+4) := by
  have a1 : P (8*t+5) ↔ P (12*t+8) :=
    lab inv (by rw [show 8*t+5 = 2*(4*t+2)+1 by ring, od]; ring)
  have a2 : P (12*t+8) ↔ P (6*t+4) := lab inv (by rw [show 12*t+8 = 2*(6*t+4) by ring, ev])
  have a3 : P (6*t+4) ↔ P (3*t+2) := lab inv (by rw [show 6*t+4 = 2*(3*t+2) by ring, ev])
  have b1 : P (8*t+4) ↔ P (4*t+2) := lab inv (by rw [show 8*t+4 = 2*(4*t+2) by ring, ev])
  have b2 : P (4*t+2) ↔ P (2*t+1) := lab inv (by rw [show 4*t+2 = 2*(2*t+1) by ring, ev])
  have b3 : P (2*t+1) ↔ P (3*t+2) := lab inv (od t)
  exact (a1.trans (a2.trans a3)).trans (b1.trans (b2.trans b3)).symm

/-- The adjacent comparison at `4t+2` is the adjacent comparison at `3t+2`. -/
theorem adj_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (4*t+2) ↔ P (4*t+1)) ↔ (P (3*t+2) ↔ P (3*t+1)) := by
  have a1 : P (4*t+2) ↔ P (2*t+1) := lab inv (by rw [show 4*t+2 = 2*(2*t+1) by ring, ev])
  have a2 : P (2*t+1) ↔ P (3*t+2) := lab inv (od t)
  have b1 : P (4*t+1) ↔ P (6*t+2) :=
    lab inv (by rw [show 4*t+1 = 2*(2*t)+1 by ring, od]; ring)
  have b2 : P (6*t+2) ↔ P (3*t+1) := lab inv (by rw [show 6*t+2 = 2*(3*t+1) by ring, ev])
  rw [a1, a2, b1, b2]

/-- The adjacent comparison at `4(t+1)` is `P (t+1) ↔ P (9t+8)`. -/
theorem adj_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (4*t+4) ↔ P (4*t+3)) ↔ (P (t+1) ↔ P (9*t+8)) := by
  have a1 : P (4*t+4) ↔ P (2*t+2) := lab inv (by rw [show 4*t+4 = 2*(2*t+2) by ring, ev])
  have a2 : P (2*t+2) ↔ P (t+1) := lab inv (by rw [show 2*t+2 = 2*(t+1) by ring, ev])
  have b1 : P (4*t+3) ↔ P (6*t+5) :=
    lab inv (by rw [show 4*t+3 = 2*(2*t+1)+1 by ring, od]; ring)
  have b2 : P (6*t+5) ↔ P (9*t+8) :=
    lab inv (by rw [show 6*t+5 = 2*(3*t+2)+1 by ring, od]; ring)
  rw [a1, a2, b1, b2]

/-- The adjacent comparison at `4c` is the tripling comparison at `c`. -/
theorem adj_four_iff_Q {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ) (hc : 0 < c) :
    (P (4*c) ↔ P (4*c-1)) ↔ Q P c := by
  obtain ⟨t, rfl⟩ : ∃ t, c = t+1 := ⟨c-1, by omega⟩
  have h := adj_four inv t
  rw [show 4*(t+1) = 4*t+4 by ring, show 4*t+4-1 = 4*t+3 by omega]
  unfold Q
  rw [show 9*(t+1)-1 = 9*t+8 by omega]
  exact h

/-- The adjacent comparison at `4t+3` is `P (9t+8) ↔ P (3t+2)`. -/
theorem adj_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (4*t+3) ↔ P (4*t+2)) ↔ (P (9*t+8) ↔ P (3*t+2)) := by
  have a1 : P (4*t+3) ↔ P (6*t+5) :=
    lab inv (by rw [show 4*t+3 = 2*(2*t+1)+1 by ring, od]; ring)
  have a2 : P (6*t+5) ↔ P (9*t+8) :=
    lab inv (by rw [show 6*t+5 = 2*(3*t+2)+1 by ring, od]; ring)
  have b1 : P (4*t+2) ↔ P (2*t+1) := lab inv (by rw [show 4*t+2 = 2*(2*t+1) by ring, ev])
  have b2 : P (2*t+1) ↔ P (3*t+2) := lab inv (od t)
  rw [a1, a2, b1, b2]

/-- The adjacent comparison at `8t+1` is `P (9t+2) ↔ P t`. -/
theorem adj_one {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (8*t+1) ↔ P (8*t)) ↔ (P (9*t+2) ↔ P t) := by
  have a1 : P (8*t+1) ↔ P (12*t+2) :=
    lab inv (by rw [show 8*t+1 = 2*(4*t)+1 by ring, od]; ring)
  have a2 : P (12*t+2) ↔ P (6*t+1) := lab inv (by rw [show 12*t+2 = 2*(6*t+1) by ring, ev])
  have a3 : P (6*t+1) ↔ P (9*t+2) :=
    lab inv (by rw [show 6*t+1 = 2*(3*t)+1 by ring, od]; ring)
  have b1 : P (8*t) ↔ P (4*t) := lab inv (by rw [show 8*t = 2*(4*t) by ring, ev])
  have b2 : P (4*t) ↔ P (2*t) := lab inv (by rw [show 4*t = 2*(2*t) by ring, ev])
  have b3 : P (2*t) ↔ P t := lab inv (ev t)
  rw [a1, a2, a3, b1, b2, b3]

/-- An even difference at an even point halves. -/
theorem diff_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s d : ℕ) :
    (P (2*s) ↔ P (2*s+2*d)) ↔ (P s ↔ P (s+d)) := by
  have a : P (2*s) ↔ P s := lab inv (ev s)
  have b : P (2*s+2*d) ↔ P (s+d) := lab inv (by rw [show 2*s+2*d = 2*(s+d) by ring, ev])
  rw [a, b]

/-- An even difference at an odd point is multiplied by 3/2. -/
theorem diff_odd {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (s d : ℕ) :
    (P (2*s+1) ↔ P (2*s+1+2*d)) ↔ (P (3*s+2) ↔ P (3*s+2+3*d)) := by
  have a : P (2*s+1) ↔ P (3*s+2) := lab inv (od s)
  have b : P (2*s+1+2*d) ↔ P (3*s+2+3*d) :=
    lab inv (by rw [show 2*s+1+2*d = 2*(s+d)+1 by ring, od]; ring)
  rw [a, b]

/-- `y = 4526+6561j` on `j = 4i`: the adjacent comparison moves to `3395+19683i`. -/
theorem y_class_zero {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    (P (4526+6561*(4*i)) ↔ P (4525+6561*(4*i))) ↔ (P (3395+19683*i) ↔ P (3394+19683*i)) := by
  have h := adj_two inv (1131+6561*i)
  rw [show 4*(1131+6561*i)+2 = 4526+6561*(4*i) by ring,
    show 4*(1131+6561*i)+1 = 4525+6561*(4*i) by ring,
    show 3*(1131+6561*i)+2 = 3395+19683*i by ring,
    show 3*(1131+6561*i)+1 = 3394+19683*i by ring] at h
  exact h

/-- `y = 4526+6561j` on `j = 4i+2`: the adjacent comparison is `Q P (4412+6561i)`. -/
theorem y_class_two {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ) :
    (P (4526+6561*(4*i+2)) ↔ P (4525+6561*(4*i+2))) ↔ Q P (4412+6561*i) := by
  have h := adj_four_iff_Q inv (4412+6561*i) (by omega)
  rw [show 4*(4412+6561*i) = 4526+6561*(4*i+2) by ring,
    show 4526+6561*(4*i+2)-1 = 4525+6561*(4*i+2) by omega] at h
  exact h

/-! ## The class `k = 4t` of (2;1,4) parents: gate `c = 10+432t = 10+144(3t)`

`T^5 (5+288t) = 2+81t = T^4 (10+432t)`: the lower arm of `B = 10+576t` joins the smaller parent `c`
(for `t ≥ 1`, `c < B`). So `Q P B ↔ (P c ↔ P (101+5832t))` (`zero_mod_four`), and once `c` is paid,
`Q P B` is the fixed comparison `P (152+6561t) ↔ P (38+2187t)`, i.e. `P (3z+38) ↔ P z` at
`z = 38+2187t` (`zero_mod_four_paid`). -/

theorem zero_mod_four_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(4*t)) ↔ P (10+432*t) := by
  have a1 : P (5+72*(4*t)) ↔ P (8+432*t) :=
    lab inv (by rw [show 5+72*(4*t) = 2*(2+144*t)+1 by ring, od]; ring)
  have a2 : P (8+432*t) ↔ P (4+216*t) := lab inv (by rw [show 8+432*t = 2*(4+216*t) by ring, ev])
  have a3 : P (4+216*t) ↔ P (2+108*t) := lab inv (by rw [show 4+216*t = 2*(2+108*t) by ring, ev])
  have a4 : P (2+108*t) ↔ P (1+54*t) := lab inv (by rw [show 2+108*t = 2*(1+54*t) by ring, ev])
  have a5 : P (1+54*t) ↔ P (2+81*t) :=
    lab inv (by rw [show 1+54*t = 2*(27*t)+1 by ring, od]; ring)
  have b1 : P (10+432*t) ↔ P (5+216*t) := lab inv (by rw [show 10+432*t = 2*(5+216*t) by ring, ev])
  have b2 : P (5+216*t) ↔ P (8+324*t) :=
    lab inv (by rw [show 5+216*t = 2*(2+108*t)+1 by ring, od]; ring)
  have b3 : P (8+324*t) ↔ P (4+162*t) := lab inv (by rw [show 8+324*t = 2*(4+162*t) by ring, ev])
  have b4 : P (4+162*t) ↔ P (2+81*t) := lab inv (by rw [show 4+162*t = 2*(2+81*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans a5)))).trans (b1.trans (b2.trans (b3.trans b4))).symm

theorem zero_mod_four_gate (t : ℕ) (ht : 0 < t) :
    (10+432*t)%144 = 10 ∧ 10+432*t < 10+144*(4*t) := by omega

/-- On the whole class `k = 4t`, with no hypothesis beyond shortcut invariance. -/
theorem zero_mod_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(4*t)) ↔ (P (10+432*t) ↔ P (101+1458*(4*t))) := by
  rw [TriplingProfile214.target_iff inv, zero_mod_four_lower inv]

/-- Once the smaller parent `c = 10+432t` is paid, `Q P B` is one fixed comparison. -/
theorem zero_mod_four_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (10+432*t)) :
    Q P (10+144*(4*t)) ↔ (P (152+6561*t) ↔ P (38+2187*t)) := by
  have g := (TriplingProfile214.target_iff inv (3*t)).mp
    (by rw [show 10+144*(3*t) = 10+432*t by ring]; exact paid)
  rw [show 5+72*(3*t) = 5+216*t by ring, show 101+1458*(3*t) = 101+4374*t by ring] at g
  have c1 : P (10+432*t) ↔ P (5+216*t) := lab inv (by rw [show 10+432*t = 2*(5+216*t) by ring, ev])
  have c2 : P (101+4374*t) ↔ P (152+6561*t) :=
    lab inv (by rw [show 101+4374*t = 2*(50+2187*t)+1 by ring, od]; ring)
  have v1 : P (101+1458*(4*t)) ↔ P (152+8748*t) :=
    lab inv (by rw [show 101+1458*(4*t) = 2*(50+2916*t)+1 by ring, od]; ring)
  have v2 : P (152+8748*t) ↔ P (76+4374*t) := lab inv (by rw [show 152+8748*t = 2*(76+4374*t) by ring, ev])
  have v3 : P (76+4374*t) ↔ P (38+2187*t) := lab inv (by rw [show 76+4374*t = 2*(38+2187*t) by ring, ev])
  rw [zero_mod_four inv, c1, g, c2, v1, v2, v3]

end CollatzConjecture.AdjacentPairChain
