import Collatz.Community.Ledger.AdjacentPairWalk

/-!
# One-gate identities for `Q P B`, `B = 10+144k`, on six dyadic classes of `k`

For each class `k = k0 + M t` there is a smaller (2;1,4) parent `c` (the gate) whose forward orbit
joins that of `u = 5+72k`. So `Q P B ↔ (P c ↔ P v)`, `v = 101+1458k`, with no hypothesis
(`<class>`), `c % 144 = 10` and `c < B` (`<class>_gate`), and once `Q P c` is paid, `Q P B` is one
fixed comparison `P X ↔ P Y` (`<class>_paid`) whose two points are in a relation `(e, b)` of
`AdjacentPairWalk` (`<class>_rel`).

| class of k | gate c | relation (e, b) | at x |
|---|---|---|---|
| 2 mod 16 | 154+1152t | (1, -256) | 2632+19683t |
| 6 mod 32 | 442+2304t | (1, 128) | 3734+19683t |
| 25 mod 32 | 1018+1296t | (1, -122) | 15461+19683t |
| 13 mod 32 | 1594+3888t | (1, -274) | 24209+59049t |
| 30 mod 64 | 2170+4608t | (1, 65) | 9248+19683t |
| 19 mod 64 | 1162+3888t | (2, -478) | 17648+59049t |
-/

namespace CollatzConjecture.AdjacentPairGates
open Function
open TriplingProfile214 (Q)
open AdjacentPairWalk (PairRel)

private theorem ev (n : ℕ) : shortcutStep (2*n) = n := by
  have e : Even (2*n) := ⟨n, by ring⟩
  rw [shortcutStep, if_pos e]; omega

private theorem od (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  have o : ¬Even (2*n+1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  rw [shortcutStep, if_neg o]; omega

private theorem lab {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {a b : ℕ}
    (h : shortcutStep a = b) : P a ↔ P b := by rw [← h]; exact inv a

/-! ## The class `k = 2+16t`: gate `c = 154+1152t = 10+144(1+8t)`

`T^7 (149+1152t) = 11+81t = T^7 (154+1152t)`. -/

theorem two_mod_sixteen_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(2+16*t)) ↔ P (154+1152*t) := by
  rw [show 5+72*(2+16*t) = 149+1152*t by ring]
  have a1 : P (149+1152*t) ↔ P (224+1728*t) :=
    lab inv (by rw [show 149+1152*t = 2*(74+576*t)+1 by ring, od]; ring)
  have a2 : P (224+1728*t) ↔ P (112+864*t) := lab inv (by rw [show 224+1728*t = 2*(112+864*t) by ring, ev])
  have a3 : P (112+864*t) ↔ P (56+432*t) := lab inv (by rw [show 112+864*t = 2*(56+432*t) by ring, ev])
  have a4 : P (56+432*t) ↔ P (28+216*t) := lab inv (by rw [show 56+432*t = 2*(28+216*t) by ring, ev])
  have a5 : P (28+216*t) ↔ P (14+108*t) := lab inv (by rw [show 28+216*t = 2*(14+108*t) by ring, ev])
  have a6 : P (14+108*t) ↔ P (7+54*t) := lab inv (by rw [show 14+108*t = 2*(7+54*t) by ring, ev])
  have a7 : P (7+54*t) ↔ P (11+81*t) :=
    lab inv (by rw [show 7+54*t = 2*(3+27*t)+1 by ring, od]; ring)
  have b1 : P (154+1152*t) ↔ P (77+576*t) := lab inv (by rw [show 154+1152*t = 2*(77+576*t) by ring, ev])
  have b2 : P (77+576*t) ↔ P (116+864*t) :=
    lab inv (by rw [show 77+576*t = 2*(38+288*t)+1 by ring, od]; ring)
  have b3 : P (116+864*t) ↔ P (58+432*t) := lab inv (by rw [show 116+864*t = 2*(58+432*t) by ring, ev])
  have b4 : P (58+432*t) ↔ P (29+216*t) := lab inv (by rw [show 58+432*t = 2*(29+216*t) by ring, ev])
  have b5 : P (29+216*t) ↔ P (44+324*t) :=
    lab inv (by rw [show 29+216*t = 2*(14+108*t)+1 by ring, od]; ring)
  have b6 : P (44+324*t) ↔ P (22+162*t) := lab inv (by rw [show 44+324*t = 2*(22+162*t) by ring, ev])
  have b7 : P (22+162*t) ↔ P (11+81*t) := lab inv (by rw [show 22+162*t = 2*(11+81*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7))))))).trans (b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7))))))).symm

theorem two_mod_sixteen_gate (t : ℕ) :
    (154+1152*t)%144 = 10 ∧ 154+1152*t < 10+144*(2+16*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem two_mod_sixteen {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(2+16*t)) ↔ (P (154+1152*t) ↔ P (101+1458*(2+16*t))) := by
  rw [TriplingProfile214.target_iff inv, two_mod_sixteen_lower inv]

/-- Once the smaller parent `c = 154+1152t` is paid, `Q P B` is one fixed comparison:
the relation `(1, -256)` at `x = 2632+19683t`. -/
theorem two_mod_sixteen_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (154+1152*t)) :
    Q P (10+144*(2+16*t)) ↔ (P (2632+19683*t) ↔ P (7640+59049*t)) := by
  have g := (TriplingProfile214.target_iff inv (1+8*t)).mp
    (by rw [show 10+144*(1+8*t) = 154+1152*t by ring]; exact paid)
  rw [show 5+72*(1+8*t) = 77+576*t by ring, show 101+1458*(1+8*t) = 1559+11664*t by ring] at g
  have c0 : P (154+1152*t) ↔ P (77+576*t) := lab inv (by rw [show 154+1152*t = 2*(77+576*t) by ring, ev])
  have c1 : P (1559+11664*t) ↔ P (2339+17496*t) :=
    lab inv (by rw [show 1559+11664*t = 2*(779+5832*t)+1 by ring, od]; ring)
  have c2 : P (2339+17496*t) ↔ P (3509+26244*t) :=
    lab inv (by rw [show 2339+17496*t = 2*(1169+8748*t)+1 by ring, od]; ring)
  have c3 : P (3509+26244*t) ↔ P (5264+39366*t) :=
    lab inv (by rw [show 3509+26244*t = 2*(1754+13122*t)+1 by ring, od]; ring)
  have c4 : P (5264+39366*t) ↔ P (2632+19683*t) := lab inv (by rw [show 5264+39366*t = 2*(2632+19683*t) by ring, ev])
  have v0 : P (101+1458*(2+16*t)) ↔ P (3017+23328*t) := by rw [show 101+1458*(2+16*t) = 3017+23328*t by ring]
  have v1 : P (3017+23328*t) ↔ P (4526+34992*t) :=
    lab inv (by rw [show 3017+23328*t = 2*(1508+11664*t)+1 by ring, od]; ring)
  have v2 : P (4526+34992*t) ↔ P (2263+17496*t) := lab inv (by rw [show 4526+34992*t = 2*(2263+17496*t) by ring, ev])
  have v3 : P (2263+17496*t) ↔ P (3395+26244*t) :=
    lab inv (by rw [show 2263+17496*t = 2*(1131+8748*t)+1 by ring, od]; ring)
  have v4 : P (3395+26244*t) ↔ P (5093+39366*t) :=
    lab inv (by rw [show 3395+26244*t = 2*(1697+13122*t)+1 by ring, od]; ring)
  have v5 : P (5093+39366*t) ↔ P (7640+59049*t) :=
    lab inv (by rw [show 5093+39366*t = 2*(2546+19683*t)+1 by ring, od]; ring)
  rw [two_mod_sixteen inv, c0, g, c1, c2, c3, c4, v0, v1, v2, v3, v4, v5]

theorem two_mod_sixteen_rel (t : ℕ) : PairRel 1 (-256) (2632+19683*t) (7640+59049*t) := by
  unfold PairRel; push_cast; ring

/-! ## The class `k = 6+32t`: gate `c = 442+2304t = 10+144(3+16t)`

`T^8 (437+2304t) = 47+243t = T^8 (442+2304t)`. -/

theorem six_mod_thirtytwo_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(6+32*t)) ↔ P (442+2304*t) := by
  rw [show 5+72*(6+32*t) = 437+2304*t by ring]
  have a1 : P (437+2304*t) ↔ P (656+3456*t) :=
    lab inv (by rw [show 437+2304*t = 2*(218+1152*t)+1 by ring, od]; ring)
  have a2 : P (656+3456*t) ↔ P (328+1728*t) := lab inv (by rw [show 656+3456*t = 2*(328+1728*t) by ring, ev])
  have a3 : P (328+1728*t) ↔ P (164+864*t) := lab inv (by rw [show 328+1728*t = 2*(164+864*t) by ring, ev])
  have a4 : P (164+864*t) ↔ P (82+432*t) := lab inv (by rw [show 164+864*t = 2*(82+432*t) by ring, ev])
  have a5 : P (82+432*t) ↔ P (41+216*t) := lab inv (by rw [show 82+432*t = 2*(41+216*t) by ring, ev])
  have a6 : P (41+216*t) ↔ P (62+324*t) :=
    lab inv (by rw [show 41+216*t = 2*(20+108*t)+1 by ring, od]; ring)
  have a7 : P (62+324*t) ↔ P (31+162*t) := lab inv (by rw [show 62+324*t = 2*(31+162*t) by ring, ev])
  have a8 : P (31+162*t) ↔ P (47+243*t) :=
    lab inv (by rw [show 31+162*t = 2*(15+81*t)+1 by ring, od]; ring)
  have b1 : P (442+2304*t) ↔ P (221+1152*t) := lab inv (by rw [show 442+2304*t = 2*(221+1152*t) by ring, ev])
  have b2 : P (221+1152*t) ↔ P (332+1728*t) :=
    lab inv (by rw [show 221+1152*t = 2*(110+576*t)+1 by ring, od]; ring)
  have b3 : P (332+1728*t) ↔ P (166+864*t) := lab inv (by rw [show 332+1728*t = 2*(166+864*t) by ring, ev])
  have b4 : P (166+864*t) ↔ P (83+432*t) := lab inv (by rw [show 166+864*t = 2*(83+432*t) by ring, ev])
  have b5 : P (83+432*t) ↔ P (125+648*t) :=
    lab inv (by rw [show 83+432*t = 2*(41+216*t)+1 by ring, od]; ring)
  have b6 : P (125+648*t) ↔ P (188+972*t) :=
    lab inv (by rw [show 125+648*t = 2*(62+324*t)+1 by ring, od]; ring)
  have b7 : P (188+972*t) ↔ P (94+486*t) := lab inv (by rw [show 188+972*t = 2*(94+486*t) by ring, ev])
  have b8 : P (94+486*t) ↔ P (47+243*t) := lab inv (by rw [show 94+486*t = 2*(47+243*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8)))))))).trans (b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans (b8)))))))).symm

theorem six_mod_thirtytwo_gate (t : ℕ) :
    (442+2304*t)%144 = 10 ∧ 442+2304*t < 10+144*(6+32*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem six_mod_thirtytwo {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(6+32*t)) ↔ (P (442+2304*t) ↔ P (101+1458*(6+32*t))) := by
  rw [TriplingProfile214.target_iff inv, six_mod_thirtytwo_lower inv]

/-- Once the smaller parent `c = 442+2304t` is paid, `Q P B` is one fixed comparison:
the relation `(1, 128)` at `x = 3734+19683t`. -/
theorem six_mod_thirtytwo_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (442+2304*t)) :
    Q P (10+144*(6+32*t)) ↔ (P (11330+59049*t) ↔ P (3734+19683*t)) := by
  have g := (TriplingProfile214.target_iff inv (3+16*t)).mp
    (by rw [show 10+144*(3+16*t) = 442+2304*t by ring]; exact paid)
  rw [show 5+72*(3+16*t) = 221+1152*t by ring, show 101+1458*(3+16*t) = 4475+23328*t by ring] at g
  have c0 : P (442+2304*t) ↔ P (221+1152*t) := lab inv (by rw [show 442+2304*t = 2*(221+1152*t) by ring, ev])
  have c1 : P (4475+23328*t) ↔ P (6713+34992*t) :=
    lab inv (by rw [show 4475+23328*t = 2*(2237+11664*t)+1 by ring, od]; ring)
  have c2 : P (6713+34992*t) ↔ P (10070+52488*t) :=
    lab inv (by rw [show 6713+34992*t = 2*(3356+17496*t)+1 by ring, od]; ring)
  have c3 : P (10070+52488*t) ↔ P (5035+26244*t) := lab inv (by rw [show 10070+52488*t = 2*(5035+26244*t) by ring, ev])
  have c4 : P (5035+26244*t) ↔ P (7553+39366*t) :=
    lab inv (by rw [show 5035+26244*t = 2*(2517+13122*t)+1 by ring, od]; ring)
  have c5 : P (7553+39366*t) ↔ P (11330+59049*t) :=
    lab inv (by rw [show 7553+39366*t = 2*(3776+19683*t)+1 by ring, od]; ring)
  have v0 : P (101+1458*(6+32*t)) ↔ P (8849+46656*t) := by rw [show 101+1458*(6+32*t) = 8849+46656*t by ring]
  have v1 : P (8849+46656*t) ↔ P (13274+69984*t) :=
    lab inv (by rw [show 8849+46656*t = 2*(4424+23328*t)+1 by ring, od]; ring)
  have v2 : P (13274+69984*t) ↔ P (6637+34992*t) := lab inv (by rw [show 13274+69984*t = 2*(6637+34992*t) by ring, ev])
  have v3 : P (6637+34992*t) ↔ P (9956+52488*t) :=
    lab inv (by rw [show 6637+34992*t = 2*(3318+17496*t)+1 by ring, od]; ring)
  have v4 : P (9956+52488*t) ↔ P (4978+26244*t) := lab inv (by rw [show 9956+52488*t = 2*(4978+26244*t) by ring, ev])
  have v5 : P (4978+26244*t) ↔ P (2489+13122*t) := lab inv (by rw [show 4978+26244*t = 2*(2489+13122*t) by ring, ev])
  have v6 : P (2489+13122*t) ↔ P (3734+19683*t) :=
    lab inv (by rw [show 2489+13122*t = 2*(1244+6561*t)+1 by ring, od]; ring)
  rw [six_mod_thirtytwo inv, c0, g, c1, c2, c3, c4, c5, v0, v1, v2, v3, v4, v5, v6]

theorem six_mod_thirtytwo_rel (t : ℕ) : PairRel 1 (128) (3734+19683*t) (11330+59049*t) := by
  unfold PairRel; push_cast; ring

/-! ## The class `k = 25+32t`: gate `c = 1018+1296t = 10+144(7+9t)`

`T^8 (1805+2304t) = 191+243t = T^4 (1018+1296t)`. -/

theorem twentyfive_mod_thirtytwo_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(25+32*t)) ↔ P (1018+1296*t) := by
  rw [show 5+72*(25+32*t) = 1805+2304*t by ring]
  have a1 : P (1805+2304*t) ↔ P (2708+3456*t) :=
    lab inv (by rw [show 1805+2304*t = 2*(902+1152*t)+1 by ring, od]; ring)
  have a2 : P (2708+3456*t) ↔ P (1354+1728*t) := lab inv (by rw [show 2708+3456*t = 2*(1354+1728*t) by ring, ev])
  have a3 : P (1354+1728*t) ↔ P (677+864*t) := lab inv (by rw [show 1354+1728*t = 2*(677+864*t) by ring, ev])
  have a4 : P (677+864*t) ↔ P (1016+1296*t) :=
    lab inv (by rw [show 677+864*t = 2*(338+432*t)+1 by ring, od]; ring)
  have a5 : P (1016+1296*t) ↔ P (508+648*t) := lab inv (by rw [show 1016+1296*t = 2*(508+648*t) by ring, ev])
  have a6 : P (508+648*t) ↔ P (254+324*t) := lab inv (by rw [show 508+648*t = 2*(254+324*t) by ring, ev])
  have a7 : P (254+324*t) ↔ P (127+162*t) := lab inv (by rw [show 254+324*t = 2*(127+162*t) by ring, ev])
  have a8 : P (127+162*t) ↔ P (191+243*t) :=
    lab inv (by rw [show 127+162*t = 2*(63+81*t)+1 by ring, od]; ring)
  have b1 : P (1018+1296*t) ↔ P (509+648*t) := lab inv (by rw [show 1018+1296*t = 2*(509+648*t) by ring, ev])
  have b2 : P (509+648*t) ↔ P (764+972*t) :=
    lab inv (by rw [show 509+648*t = 2*(254+324*t)+1 by ring, od]; ring)
  have b3 : P (764+972*t) ↔ P (382+486*t) := lab inv (by rw [show 764+972*t = 2*(382+486*t) by ring, ev])
  have b4 : P (382+486*t) ↔ P (191+243*t) := lab inv (by rw [show 382+486*t = 2*(191+243*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8)))))))).trans (b1.trans (b2.trans (b3.trans (b4)))).symm

theorem twentyfive_mod_thirtytwo_gate (t : ℕ) :
    (1018+1296*t)%144 = 10 ∧ 1018+1296*t < 10+144*(25+32*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem twentyfive_mod_thirtytwo {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(25+32*t)) ↔ (P (1018+1296*t) ↔ P (101+1458*(25+32*t))) := by
  rw [TriplingProfile214.target_iff inv, twentyfive_mod_thirtytwo_lower inv]

/-- Once the smaller parent `c = 1018+1296t` is paid, `Q P B` is one fixed comparison:
the relation `(1, -122)` at `x = 15461+19683t`. -/
theorem twentyfive_mod_thirtytwo_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (1018+1296*t)) :
    Q P (10+144*(25+32*t)) ↔ (P (15461+19683*t) ↔ P (46261+59049*t)) := by
  have g := (TriplingProfile214.target_iff inv (7+9*t)).mp
    (by rw [show 10+144*(7+9*t) = 1018+1296*t by ring]; exact paid)
  rw [show 5+72*(7+9*t) = 509+648*t by ring, show 101+1458*(7+9*t) = 10307+13122*t by ring] at g
  have c0 : P (1018+1296*t) ↔ P (509+648*t) := lab inv (by rw [show 1018+1296*t = 2*(509+648*t) by ring, ev])
  have c1 : P (10307+13122*t) ↔ P (15461+19683*t) :=
    lab inv (by rw [show 10307+13122*t = 2*(5153+6561*t)+1 by ring, od]; ring)
  have v0 : P (101+1458*(25+32*t)) ↔ P (36551+46656*t) := by rw [show 101+1458*(25+32*t) = 36551+46656*t by ring]
  have v1 : P (36551+46656*t) ↔ P (54827+69984*t) :=
    lab inv (by rw [show 36551+46656*t = 2*(18275+23328*t)+1 by ring, od]; ring)
  have v2 : P (54827+69984*t) ↔ P (82241+104976*t) :=
    lab inv (by rw [show 54827+69984*t = 2*(27413+34992*t)+1 by ring, od]; ring)
  have v3 : P (82241+104976*t) ↔ P (123362+157464*t) :=
    lab inv (by rw [show 82241+104976*t = 2*(41120+52488*t)+1 by ring, od]; ring)
  have v4 : P (123362+157464*t) ↔ P (61681+78732*t) := lab inv (by rw [show 123362+157464*t = 2*(61681+78732*t) by ring, ev])
  have v5 : P (61681+78732*t) ↔ P (92522+118098*t) :=
    lab inv (by rw [show 61681+78732*t = 2*(30840+39366*t)+1 by ring, od]; ring)
  have v6 : P (92522+118098*t) ↔ P (46261+59049*t) := lab inv (by rw [show 92522+118098*t = 2*(46261+59049*t) by ring, ev])
  rw [twentyfive_mod_thirtytwo inv, c0, g, c1, v0, v1, v2, v3, v4, v5, v6]

theorem twentyfive_mod_thirtytwo_rel (t : ℕ) : PairRel 1 (-122) (15461+19683*t) (46261+59049*t) := by
  unfold PairRel; push_cast; ring

/-! ## The class `k = 13+32t`: gate `c = 1594+3888t = 10+144(11+27t)`

`T^8 (941+2304t) = 299+729t = T^4 (1594+3888t)`. -/

theorem thirteen_mod_thirtytwo_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(13+32*t)) ↔ P (1594+3888*t) := by
  rw [show 5+72*(13+32*t) = 941+2304*t by ring]
  have a1 : P (941+2304*t) ↔ P (1412+3456*t) :=
    lab inv (by rw [show 941+2304*t = 2*(470+1152*t)+1 by ring, od]; ring)
  have a2 : P (1412+3456*t) ↔ P (706+1728*t) := lab inv (by rw [show 1412+3456*t = 2*(706+1728*t) by ring, ev])
  have a3 : P (706+1728*t) ↔ P (353+864*t) := lab inv (by rw [show 706+1728*t = 2*(353+864*t) by ring, ev])
  have a4 : P (353+864*t) ↔ P (530+1296*t) :=
    lab inv (by rw [show 353+864*t = 2*(176+432*t)+1 by ring, od]; ring)
  have a5 : P (530+1296*t) ↔ P (265+648*t) := lab inv (by rw [show 530+1296*t = 2*(265+648*t) by ring, ev])
  have a6 : P (265+648*t) ↔ P (398+972*t) :=
    lab inv (by rw [show 265+648*t = 2*(132+324*t)+1 by ring, od]; ring)
  have a7 : P (398+972*t) ↔ P (199+486*t) := lab inv (by rw [show 398+972*t = 2*(199+486*t) by ring, ev])
  have a8 : P (199+486*t) ↔ P (299+729*t) :=
    lab inv (by rw [show 199+486*t = 2*(99+243*t)+1 by ring, od]; ring)
  have b1 : P (1594+3888*t) ↔ P (797+1944*t) := lab inv (by rw [show 1594+3888*t = 2*(797+1944*t) by ring, ev])
  have b2 : P (797+1944*t) ↔ P (1196+2916*t) :=
    lab inv (by rw [show 797+1944*t = 2*(398+972*t)+1 by ring, od]; ring)
  have b3 : P (1196+2916*t) ↔ P (598+1458*t) := lab inv (by rw [show 1196+2916*t = 2*(598+1458*t) by ring, ev])
  have b4 : P (598+1458*t) ↔ P (299+729*t) := lab inv (by rw [show 598+1458*t = 2*(299+729*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8)))))))).trans (b1.trans (b2.trans (b3.trans (b4)))).symm

theorem thirteen_mod_thirtytwo_gate (t : ℕ) :
    (1594+3888*t)%144 = 10 ∧ 1594+3888*t < 10+144*(13+32*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem thirteen_mod_thirtytwo {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(13+32*t)) ↔ (P (1594+3888*t) ↔ P (101+1458*(13+32*t))) := by
  rw [TriplingProfile214.target_iff inv, thirteen_mod_thirtytwo_lower inv]

/-- Once the smaller parent `c = 1594+3888t` is paid, `Q P B` is one fixed comparison:
the relation `(1, -274)` at `x = 24209+59049t`. -/
theorem thirteen_mod_thirtytwo_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (1594+3888*t)) :
    Q P (10+144*(13+32*t)) ↔ (P (24209+59049*t) ↔ P (72353+177147*t)) := by
  have g := (TriplingProfile214.target_iff inv (11+27*t)).mp
    (by rw [show 10+144*(11+27*t) = 1594+3888*t by ring]; exact paid)
  rw [show 5+72*(11+27*t) = 797+1944*t by ring, show 101+1458*(11+27*t) = 16139+39366*t by ring] at g
  have c0 : P (1594+3888*t) ↔ P (797+1944*t) := lab inv (by rw [show 1594+3888*t = 2*(797+1944*t) by ring, ev])
  have c1 : P (16139+39366*t) ↔ P (24209+59049*t) :=
    lab inv (by rw [show 16139+39366*t = 2*(8069+19683*t)+1 by ring, od]; ring)
  have v0 : P (101+1458*(13+32*t)) ↔ P (19055+46656*t) := by rw [show 101+1458*(13+32*t) = 19055+46656*t by ring]
  have v1 : P (19055+46656*t) ↔ P (28583+69984*t) :=
    lab inv (by rw [show 19055+46656*t = 2*(9527+23328*t)+1 by ring, od]; ring)
  have v2 : P (28583+69984*t) ↔ P (42875+104976*t) :=
    lab inv (by rw [show 28583+69984*t = 2*(14291+34992*t)+1 by ring, od]; ring)
  have v3 : P (42875+104976*t) ↔ P (64313+157464*t) :=
    lab inv (by rw [show 42875+104976*t = 2*(21437+52488*t)+1 by ring, od]; ring)
  have v4 : P (64313+157464*t) ↔ P (96470+236196*t) :=
    lab inv (by rw [show 64313+157464*t = 2*(32156+78732*t)+1 by ring, od]; ring)
  have v5 : P (96470+236196*t) ↔ P (48235+118098*t) := lab inv (by rw [show 96470+236196*t = 2*(48235+118098*t) by ring, ev])
  have v6 : P (48235+118098*t) ↔ P (72353+177147*t) :=
    lab inv (by rw [show 48235+118098*t = 2*(24117+59049*t)+1 by ring, od]; ring)
  rw [thirteen_mod_thirtytwo inv, c0, g, c1, v0, v1, v2, v3, v4, v5, v6]

theorem thirteen_mod_thirtytwo_rel (t : ℕ) : PairRel 1 (-274) (24209+59049*t) (72353+177147*t) := by
  unfold PairRel; push_cast; ring

/-! ## The class `k = 30+64t`: gate `c = 2170+4608t = 10+144(15+32t)`

`T^9 (2165+4608t) = 344+729t = T^9 (2170+4608t)`. -/

theorem thirty_mod_sixtyfour_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(30+64*t)) ↔ P (2170+4608*t) := by
  rw [show 5+72*(30+64*t) = 2165+4608*t by ring]
  have a1 : P (2165+4608*t) ↔ P (3248+6912*t) :=
    lab inv (by rw [show 2165+4608*t = 2*(1082+2304*t)+1 by ring, od]; ring)
  have a2 : P (3248+6912*t) ↔ P (1624+3456*t) := lab inv (by rw [show 3248+6912*t = 2*(1624+3456*t) by ring, ev])
  have a3 : P (1624+3456*t) ↔ P (812+1728*t) := lab inv (by rw [show 1624+3456*t = 2*(812+1728*t) by ring, ev])
  have a4 : P (812+1728*t) ↔ P (406+864*t) := lab inv (by rw [show 812+1728*t = 2*(406+864*t) by ring, ev])
  have a5 : P (406+864*t) ↔ P (203+432*t) := lab inv (by rw [show 406+864*t = 2*(203+432*t) by ring, ev])
  have a6 : P (203+432*t) ↔ P (305+648*t) :=
    lab inv (by rw [show 203+432*t = 2*(101+216*t)+1 by ring, od]; ring)
  have a7 : P (305+648*t) ↔ P (458+972*t) :=
    lab inv (by rw [show 305+648*t = 2*(152+324*t)+1 by ring, od]; ring)
  have a8 : P (458+972*t) ↔ P (229+486*t) := lab inv (by rw [show 458+972*t = 2*(229+486*t) by ring, ev])
  have a9 : P (229+486*t) ↔ P (344+729*t) :=
    lab inv (by rw [show 229+486*t = 2*(114+243*t)+1 by ring, od]; ring)
  have b1 : P (2170+4608*t) ↔ P (1085+2304*t) := lab inv (by rw [show 2170+4608*t = 2*(1085+2304*t) by ring, ev])
  have b2 : P (1085+2304*t) ↔ P (1628+3456*t) :=
    lab inv (by rw [show 1085+2304*t = 2*(542+1152*t)+1 by ring, od]; ring)
  have b3 : P (1628+3456*t) ↔ P (814+1728*t) := lab inv (by rw [show 1628+3456*t = 2*(814+1728*t) by ring, ev])
  have b4 : P (814+1728*t) ↔ P (407+864*t) := lab inv (by rw [show 814+1728*t = 2*(407+864*t) by ring, ev])
  have b5 : P (407+864*t) ↔ P (611+1296*t) :=
    lab inv (by rw [show 407+864*t = 2*(203+432*t)+1 by ring, od]; ring)
  have b6 : P (611+1296*t) ↔ P (917+1944*t) :=
    lab inv (by rw [show 611+1296*t = 2*(305+648*t)+1 by ring, od]; ring)
  have b7 : P (917+1944*t) ↔ P (1376+2916*t) :=
    lab inv (by rw [show 917+1944*t = 2*(458+972*t)+1 by ring, od]; ring)
  have b8 : P (1376+2916*t) ↔ P (688+1458*t) := lab inv (by rw [show 1376+2916*t = 2*(688+1458*t) by ring, ev])
  have b9 : P (688+1458*t) ↔ P (344+729*t) := lab inv (by rw [show 688+1458*t = 2*(344+729*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8.trans (a9))))))))).trans (b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans (b8.trans (b9))))))))).symm

theorem thirty_mod_sixtyfour_gate (t : ℕ) :
    (2170+4608*t)%144 = 10 ∧ 2170+4608*t < 10+144*(30+64*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem thirty_mod_sixtyfour {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(30+64*t)) ↔ (P (2170+4608*t) ↔ P (101+1458*(30+64*t))) := by
  rw [TriplingProfile214.target_iff inv, thirty_mod_sixtyfour_lower inv]

/-- Once the smaller parent `c = 2170+4608t` is paid, `Q P B` is one fixed comparison:
the relation `(1, 65)` at `x = 9248+19683t`. -/
theorem thirty_mod_sixtyfour_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (2170+4608*t)) :
    Q P (10+144*(30+64*t)) ↔ (P (27809+59049*t) ↔ P (9248+19683*t)) := by
  have g := (TriplingProfile214.target_iff inv (15+32*t)).mp
    (by rw [show 10+144*(15+32*t) = 2170+4608*t by ring]; exact paid)
  rw [show 5+72*(15+32*t) = 1085+2304*t by ring, show 101+1458*(15+32*t) = 21971+46656*t by ring] at g
  have c0 : P (2170+4608*t) ↔ P (1085+2304*t) := lab inv (by rw [show 2170+4608*t = 2*(1085+2304*t) by ring, ev])
  have c1 : P (21971+46656*t) ↔ P (32957+69984*t) :=
    lab inv (by rw [show 21971+46656*t = 2*(10985+23328*t)+1 by ring, od]; ring)
  have c2 : P (32957+69984*t) ↔ P (49436+104976*t) :=
    lab inv (by rw [show 32957+69984*t = 2*(16478+34992*t)+1 by ring, od]; ring)
  have c3 : P (49436+104976*t) ↔ P (24718+52488*t) := lab inv (by rw [show 49436+104976*t = 2*(24718+52488*t) by ring, ev])
  have c4 : P (24718+52488*t) ↔ P (12359+26244*t) := lab inv (by rw [show 24718+52488*t = 2*(12359+26244*t) by ring, ev])
  have c5 : P (12359+26244*t) ↔ P (18539+39366*t) :=
    lab inv (by rw [show 12359+26244*t = 2*(6179+13122*t)+1 by ring, od]; ring)
  have c6 : P (18539+39366*t) ↔ P (27809+59049*t) :=
    lab inv (by rw [show 18539+39366*t = 2*(9269+19683*t)+1 by ring, od]; ring)
  have v0 : P (101+1458*(30+64*t)) ↔ P (43841+93312*t) := by rw [show 101+1458*(30+64*t) = 43841+93312*t by ring]
  have v1 : P (43841+93312*t) ↔ P (65762+139968*t) :=
    lab inv (by rw [show 43841+93312*t = 2*(21920+46656*t)+1 by ring, od]; ring)
  have v2 : P (65762+139968*t) ↔ P (32881+69984*t) := lab inv (by rw [show 65762+139968*t = 2*(32881+69984*t) by ring, ev])
  have v3 : P (32881+69984*t) ↔ P (49322+104976*t) :=
    lab inv (by rw [show 32881+69984*t = 2*(16440+34992*t)+1 by ring, od]; ring)
  have v4 : P (49322+104976*t) ↔ P (24661+52488*t) := lab inv (by rw [show 49322+104976*t = 2*(24661+52488*t) by ring, ev])
  have v5 : P (24661+52488*t) ↔ P (36992+78732*t) :=
    lab inv (by rw [show 24661+52488*t = 2*(12330+26244*t)+1 by ring, od]; ring)
  have v6 : P (36992+78732*t) ↔ P (18496+39366*t) := lab inv (by rw [show 36992+78732*t = 2*(18496+39366*t) by ring, ev])
  have v7 : P (18496+39366*t) ↔ P (9248+19683*t) := lab inv (by rw [show 18496+39366*t = 2*(9248+19683*t) by ring, ev])
  rw [thirty_mod_sixtyfour inv, c0, g, c1, c2, c3, c4, c5, c6, v0, v1, v2, v3, v4, v5, v6, v7]

theorem thirty_mod_sixtyfour_rel (t : ℕ) : PairRel 1 (65) (9248+19683*t) (27809+59049*t) := by
  unfold PairRel; push_cast; ring

/-! ## The class `k = 19+64t`: gate `c = 1162+3888t = 10+144(8+27t)`

`T^9 (1373+4608t) = 218+729t = T^4 (1162+3888t)`. -/

theorem nineteen_mod_sixtyfour_lower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (5+72*(19+64*t)) ↔ P (1162+3888*t) := by
  rw [show 5+72*(19+64*t) = 1373+4608*t by ring]
  have a1 : P (1373+4608*t) ↔ P (2060+6912*t) :=
    lab inv (by rw [show 1373+4608*t = 2*(686+2304*t)+1 by ring, od]; ring)
  have a2 : P (2060+6912*t) ↔ P (1030+3456*t) := lab inv (by rw [show 2060+6912*t = 2*(1030+3456*t) by ring, ev])
  have a3 : P (1030+3456*t) ↔ P (515+1728*t) := lab inv (by rw [show 1030+3456*t = 2*(515+1728*t) by ring, ev])
  have a4 : P (515+1728*t) ↔ P (773+2592*t) :=
    lab inv (by rw [show 515+1728*t = 2*(257+864*t)+1 by ring, od]; ring)
  have a5 : P (773+2592*t) ↔ P (1160+3888*t) :=
    lab inv (by rw [show 773+2592*t = 2*(386+1296*t)+1 by ring, od]; ring)
  have a6 : P (1160+3888*t) ↔ P (580+1944*t) := lab inv (by rw [show 1160+3888*t = 2*(580+1944*t) by ring, ev])
  have a7 : P (580+1944*t) ↔ P (290+972*t) := lab inv (by rw [show 580+1944*t = 2*(290+972*t) by ring, ev])
  have a8 : P (290+972*t) ↔ P (145+486*t) := lab inv (by rw [show 290+972*t = 2*(145+486*t) by ring, ev])
  have a9 : P (145+486*t) ↔ P (218+729*t) :=
    lab inv (by rw [show 145+486*t = 2*(72+243*t)+1 by ring, od]; ring)
  have b1 : P (1162+3888*t) ↔ P (581+1944*t) := lab inv (by rw [show 1162+3888*t = 2*(581+1944*t) by ring, ev])
  have b2 : P (581+1944*t) ↔ P (872+2916*t) :=
    lab inv (by rw [show 581+1944*t = 2*(290+972*t)+1 by ring, od]; ring)
  have b3 : P (872+2916*t) ↔ P (436+1458*t) := lab inv (by rw [show 872+2916*t = 2*(436+1458*t) by ring, ev])
  have b4 : P (436+1458*t) ↔ P (218+729*t) := lab inv (by rw [show 436+1458*t = 2*(218+729*t) by ring, ev])
  exact (a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8.trans (a9))))))))).trans (b1.trans (b2.trans (b3.trans (b4)))).symm

theorem nineteen_mod_sixtyfour_gate (t : ℕ) :
    (1162+3888*t)%144 = 10 ∧ 1162+3888*t < 10+144*(19+64*t) := by omega

/-- On the whole class, with no hypothesis beyond shortcut invariance. -/
theorem nineteen_mod_sixtyfour {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (10+144*(19+64*t)) ↔ (P (1162+3888*t) ↔ P (101+1458*(19+64*t))) := by
  rw [TriplingProfile214.target_iff inv, nineteen_mod_sixtyfour_lower inv]

/-- Once the smaller parent `c = 1162+3888t` is paid, `Q P B` is one fixed comparison:
the relation `(2, -478)` at `x = 17648+59049t`. -/
theorem nineteen_mod_sixtyfour_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (paid : Q P (1162+3888*t)) :
    Q P (10+144*(19+64*t)) ↔ (P (17648+59049*t) ↔ P (158354+531441*t)) := by
  have g := (TriplingProfile214.target_iff inv (8+27*t)).mp
    (by rw [show 10+144*(8+27*t) = 1162+3888*t by ring]; exact paid)
  rw [show 5+72*(8+27*t) = 581+1944*t by ring, show 101+1458*(8+27*t) = 11765+39366*t by ring] at g
  have c0 : P (1162+3888*t) ↔ P (581+1944*t) := lab inv (by rw [show 1162+3888*t = 2*(581+1944*t) by ring, ev])
  have c1 : P (11765+39366*t) ↔ P (17648+59049*t) :=
    lab inv (by rw [show 11765+39366*t = 2*(5882+19683*t)+1 by ring, od]; ring)
  have v0 : P (101+1458*(19+64*t)) ↔ P (27803+93312*t) := by rw [show 101+1458*(19+64*t) = 27803+93312*t by ring]
  have v1 : P (27803+93312*t) ↔ P (41705+139968*t) :=
    lab inv (by rw [show 27803+93312*t = 2*(13901+46656*t)+1 by ring, od]; ring)
  have v2 : P (41705+139968*t) ↔ P (62558+209952*t) :=
    lab inv (by rw [show 41705+139968*t = 2*(20852+69984*t)+1 by ring, od]; ring)
  have v3 : P (62558+209952*t) ↔ P (31279+104976*t) := lab inv (by rw [show 62558+209952*t = 2*(31279+104976*t) by ring, ev])
  have v4 : P (31279+104976*t) ↔ P (46919+157464*t) :=
    lab inv (by rw [show 31279+104976*t = 2*(15639+52488*t)+1 by ring, od]; ring)
  have v5 : P (46919+157464*t) ↔ P (70379+236196*t) :=
    lab inv (by rw [show 46919+157464*t = 2*(23459+78732*t)+1 by ring, od]; ring)
  have v6 : P (70379+236196*t) ↔ P (105569+354294*t) :=
    lab inv (by rw [show 70379+236196*t = 2*(35189+118098*t)+1 by ring, od]; ring)
  have v7 : P (105569+354294*t) ↔ P (158354+531441*t) :=
    lab inv (by rw [show 105569+354294*t = 2*(52784+177147*t)+1 by ring, od]; ring)
  rw [nineteen_mod_sixtyfour inv, c0, g, c1, v0, v1, v2, v3, v4, v5, v6, v7]

theorem nineteen_mod_sixtyfour_rel (t : ℕ) : PairRel 2 (-478) (17648+59049*t) (158354+531441*t) := by
  unfold PairRel; push_cast; ring

end CollatzConjecture.AdjacentPairGates
