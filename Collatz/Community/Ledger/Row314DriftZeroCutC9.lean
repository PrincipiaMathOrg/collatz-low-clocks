import Collatz.Community.Ledger.Row314DriftZeroCutC6

/-! # The c=9 sibling drift-zero families (m = L mod 11 in {1,5,10}) and the cut CutC9

For odd `w` and `3h+2 = 2^L w`, `B = 82+288h = 96*2^L*w-110`. Write `L = L0+11j`
(L0 = 23, 16, 21 for m = 1, 5, 10). Then
`shortcutStep^[L+14] B = shortcutStep^[L+14] (9B-1)` whenever `2187^j*w` lies in one fixed
class mod 512 (423, 287, 323 respectively). One generic theorem per m replaces the
128 cells `(L mod 1408, w mod 512)` per m of n-582d507a5d: the B-arm is one halving,
`laps55` and a fixed tail, the Y-arm is `yhead`, `laps37` and a fixed tail, and both tails
are affine in `R` with `2187^j*w = 512R+V`. The classes agree with the note's
representatives (L,w) = (111,7), (115,93), (120,201) mod 512 (`3^oB w ≡ 415, 303, 259`).
Each fused caller self-meets, so it is paid at every rank. -/

namespace CollatzConjecture.Row314DriftZeroCutC9
open Function
open Row314TariffBottom (parent Goal Tight)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314CommonRank (Paid)

/-! Family m = 1 (L ≡ 1 mod 11), L = 23+11j: fusion at clock L+14 when 2187^j*w ≡ 423 mod 512. -/
namespace M1

private theorem xtail (R : ℕ) :
    shortcutStep^[14] (235092492288*R+194226805097) = 10460353203*R+8642049617 := by
  have h1 : shortcutStep (235092492288*R+194226805097) = 352638738432*R+291340207646 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (352638738432*R+291340207646) = 176319369216*R+145670103823 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (176319369216*R+145670103823) = 264479053824*R+218505155735 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (264479053824*R+218505155735) = 396718580736*R+327757733603 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (396718580736*R+327757733603) = 595077871104*R+491636600405 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (595077871104*R+491636600405) = 892616806656*R+737454900608 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (892616806656*R+737454900608) = 446308403328*R+368727450304 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (446308403328*R+368727450304) = 223154201664*R+184363725152 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (223154201664*R+184363725152) = 111577100832*R+92181862576 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (111577100832*R+92181862576) = 55788550416*R+46090931288 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (55788550416*R+46090931288) = 27894275208*R+23045465644 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (27894275208*R+23045465644) = 13947137604*R+11522732822 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (13947137604*R+11522732822) = 6973568802*R+5761366411 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (6973568802*R+5761366411) = 10460353203*R+8642049617 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[18] (139314069504*R+115097365979) = 10460353203*R+8642049617 := by
  have h1 : shortcutStep (139314069504*R+115097365979) = 208971104256*R+172646048969 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (208971104256*R+172646048969) = 313456656384*R+258969073454 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (313456656384*R+258969073454) = 156728328192*R+129484536727 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (156728328192*R+129484536727) = 235092492288*R+194226805091 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (235092492288*R+194226805091) = 352638738432*R+291340207637 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (352638738432*R+291340207637) = 528958107648*R+437010311456 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (528958107648*R+437010311456) = 264479053824*R+218505155728 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (264479053824*R+218505155728) = 132239526912*R+109252577864 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (132239526912*R+109252577864) = 66119763456*R+54626288932 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (66119763456*R+54626288932) = 33059881728*R+27313144466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (33059881728*R+27313144466) = 16529940864*R+13656572233 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (16529940864*R+13656572233) = 24794911296*R+20484858350 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (24794911296*R+20484858350) = 12397455648*R+10242429175 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (12397455648*R+10242429175) = 18596183472*R+15363643763 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (18596183472*R+15363643763) = 27894275208*R+23045465645 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (27894275208*R+23045465645) = 41841412812*R+34568198468 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (41841412812*R+34568198468) = 20920706406*R+17284099234 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (20920706406*R+17284099234) = 10460353203*R+8642049617 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

/-- The caller `96*2^L*w-110` with `L = 23+11j`. -/
def caller (j w : ℕ) : ℕ := 805306368*2048^j*w-110

theorem fusion (j w : ℕ) (hw : (2187^j*w) % 512 = 423) :
    shortcutStep^[37+11*j] (caller j w) = shortcutStep^[37+11*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | pos
    · simp at hw
    · exact pos
  obtain ⟨R, hR⟩ : ∃ R, 2187^j*w = 512*R+423 := ⟨(2187^j*w)/512, by omega⟩
  have p : 1 ≤ 2048^j*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(j+2)*(96*w)-55 := by
    unfold caller
    rw [show 805306368*2048^j*w = 805306368*(2048^j*w) by ring,
      show 2048^(j+2)*(96*w) = 402653184*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[37+11*j] (caller j w) = 10460353203*R+8642049617 := by
    rw [show 37+11*j = 14+(11*(j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(j+2)*(96*w) = 459165024*(2187^j*w) by ring, hR,
      show 459165024*(512*R+423)-55 = 235092492288*R+194226805097 by omega]
    exact xtail R
  have y0 : 9*caller j w-1 = 524288*(13824*(2048^j*w))-991 := by
    unfold caller
    rw [show 805306368*2048^j*w = 805306368*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    omega
  have yside : shortcutStep^[37+11*j] (9*caller j w-1) = 10460353203*R+8642049617 := by
    have pm : 1 ≤ 13824*(2048^j*w) := by omega
    rw [show 37+11*j = 18+(11*(j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(13824*(2048^j*w)) = 2048^(j+0)*(272097792*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(j+0)*(272097792*w) = 272097792*(2187^j*w) by ring, hR,
      show 272097792*(512*R+423)-37 = 139314069504*R+115097365979 by omega]
    exact ytail R
  rw [bside, yside]

/-- The family written on `h`: `3h+2 = 2^L w` with `L = 23+11j` and `2187^j w ≡ 423 mod 512`. -/
def Cell (h : ℕ) : Prop := ∃ j w, (2187^j*w) % 512 = 423 ∧ 3*h+2 = 2^(23+11*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  have e : caller j w = 82+288*h := by
    have pw : 2^(23+11*j) = 8388608*2048^j := by
      rw [pow_add, pow_mul]; norm_num
    rw [pw] at eq
    unfold caller
    rw [show 805306368*2048^j*w = 96*(8388608*2048^j*w) by ring, ← eq]
    omega
  rw [← e, Row314DriftZeroLaps.labels inv (37+11*j) (caller j w),
    Row314DriftZeroLaps.labels inv (37+11*j) (9*caller j w-1), fusion j w hw]

#print axioms fusion
#print axioms goal
end M1

/-! Family m = 5 (L ≡ 5 mod 11), L = 16+11j: fusion at clock L+14 when 2187^j*w ≡ 287 mod 512. -/
namespace M5

private theorem xtail (R : ℕ) :
    shortcutStep^[18] (1719926784*R+964099529) = 43046721*R+24129704 := by
  have h1 : shortcutStep (1719926784*R+964099529) = 2579890176*R+1446149294 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2579890176*R+1446149294) = 1289945088*R+723074647 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1289945088*R+723074647) = 1934917632*R+1084611971 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1934917632*R+1084611971) = 2902376448*R+1626917957 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (2902376448*R+1626917957) = 4353564672*R+2440376936 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4353564672*R+2440376936) = 2176782336*R+1220188468 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2176782336*R+1220188468) = 1088391168*R+610094234 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1088391168*R+610094234) = 544195584*R+305047117 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (544195584*R+305047117) = 816293376*R+457570676 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (816293376*R+457570676) = 408146688*R+228785338 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (408146688*R+228785338) = 204073344*R+114392669 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (204073344*R+114392669) = 306110016*R+171589004 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (306110016*R+171589004) = 153055008*R+85794502 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (153055008*R+85794502) = 76527504*R+42897251 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (76527504*R+42897251) = 114791256*R+64345877 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (114791256*R+64345877) = 172186884*R+96518816 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (172186884*R+96518816) = 86093442*R+48259408 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (86093442*R+48259408) = 43046721*R+24129704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (1088391168*R+610094231) = 43046721*R+24129704 := by
  have h1 : shortcutStep (1088391168*R+610094231) = 1632586752*R+915141347 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1632586752*R+915141347) = 2448880128*R+1372712021 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2448880128*R+1372712021) = 3673320192*R+2059068032 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3673320192*R+2059068032) = 1836660096*R+1029534016 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1836660096*R+1029534016) = 918330048*R+514767008 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (918330048*R+514767008) = 459165024*R+257383504 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (459165024*R+257383504) = 229582512*R+128691752 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (229582512*R+128691752) = 114791256*R+64345876 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (114791256*R+64345876) = 57395628*R+32172938 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (57395628*R+32172938) = 28697814*R+16086469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (28697814*R+16086469) = 43046721*R+24129704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller `96*2^L*w-110` with `L = 16+11j`. -/
def caller (j w : ℕ) : ℕ := 6291456*2048^j*w-110

theorem fusion (j w : ℕ) (hw : (2187^j*w) % 512 = 287) :
    shortcutStep^[30+11*j] (caller j w) = shortcutStep^[30+11*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | pos
    · simp at hw
    · exact pos
  obtain ⟨R, hR⟩ : ∃ R, 2187^j*w = 512*R+287 := ⟨(2187^j*w)/512, by omega⟩
  have p : 1 ≤ 2048^j*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(j+1)*(1536*w)-55 := by
    unfold caller
    rw [show 6291456*2048^j*w = 6291456*(2048^j*w) by ring,
      show 2048^(j+1)*(1536*w) = 3145728*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[30+11*j] (caller j w) = 43046721*R+24129704 := by
    rw [show 30+11*j = 18+(11*(j+1)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(j+1)*(1536*w) = 3359232*(2187^j*w) by ring, hR,
      show 3359232*(512*R+287)-55 = 1719926784*R+964099529 by omega]
    exact xtail R
  have y0 : 9*caller j w-1 = 524288*(108*(2048^j*w))-991 := by
    unfold caller
    rw [show 6291456*2048^j*w = 6291456*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    omega
  have yside : shortcutStep^[30+11*j] (9*caller j w-1) = 43046721*R+24129704 := by
    have pm : 1 ≤ 108*(2048^j*w) := by omega
    rw [show 30+11*j = 11+(11*(j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(108*(2048^j*w)) = 2048^(j+0)*(2125764*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(j+0)*(2125764*w) = 2125764*(2187^j*w) by ring, hR,
      show 2125764*(512*R+287)-37 = 1088391168*R+610094231 by omega]
    exact ytail R
  rw [bside, yside]

/-- The family written on `h`: `3h+2 = 2^L w` with `L = 16+11j` and `2187^j w ≡ 287 mod 512`. -/
def Cell (h : ℕ) : Prop := ∃ j w, (2187^j*w) % 512 = 287 ∧ 3*h+2 = 2^(16+11*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  have e : caller j w = 82+288*h := by
    have pw : 2^(16+11*j) = 65536*2048^j := by
      rw [pow_add, pow_mul]; norm_num
    rw [pw] at eq
    unfold caller
    rw [show 6291456*2048^j*w = 96*(65536*2048^j*w) by ring, ← eq]
    omega
  rw [← e, Row314DriftZeroLaps.labels inv (30+11*j) (caller j w),
    Row314DriftZeroLaps.labels inv (30+11*j) (9*caller j w-1), fusion j w hw]

#print axioms fusion
#print axioms goal
end M5

/-! Family m = 10 (L ≡ 10 mod 11), L = 21+11j: fusion at clock L+14 when 2187^j*w ≡ 323 mod 512. -/
namespace M10

private theorem xtail (R : ℕ) :
    shortcutStep^[23] (55037657088*R+34721021897) = 3486784401*R+2199670625 := by
  have h1 : shortcutStep (55037657088*R+34721021897) = 82556485632*R+52081532846 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (82556485632*R+52081532846) = 41278242816*R+26040766423 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (41278242816*R+26040766423) = 61917364224*R+39061149635 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (61917364224*R+39061149635) = 92876046336*R+58591724453 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (92876046336*R+58591724453) = 139314069504*R+87887586680 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (139314069504*R+87887586680) = 69657034752*R+43943793340 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (69657034752*R+43943793340) = 34828517376*R+21971896670 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (34828517376*R+21971896670) = 17414258688*R+10985948335 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (17414258688*R+10985948335) = 26121388032*R+16478922503 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (26121388032*R+16478922503) = 39182082048*R+24718383755 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (39182082048*R+24718383755) = 58773123072*R+37077575633 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (58773123072*R+37077575633) = 88159684608*R+55616363450 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (88159684608*R+55616363450) = 44079842304*R+27808181725 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (44079842304*R+27808181725) = 66119763456*R+41712272588 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (66119763456*R+41712272588) = 33059881728*R+20856136294 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (33059881728*R+20856136294) = 16529940864*R+10428068147 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h17 : shortcutStep (16529940864*R+10428068147) = 24794911296*R+15642102221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h18 : shortcutStep (24794911296*R+15642102221) = 37192366944*R+23463153332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h19 : shortcutStep (37192366944*R+23463153332) = 18596183472*R+11731576666 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h20 : shortcutStep (18596183472*R+11731576666) = 9298091736*R+5865788333 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h21 : shortcutStep (9298091736*R+5865788333) = 13947137604*R+8798682500 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h22 : shortcutStep (13947137604*R+8798682500) = 6973568802*R+4399341250 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h23 : shortcutStep (6973568802*R+4399341250) = 3486784401*R+2199670625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

private theorem ytail (R : ℕ) :
    shortcutStep^[16] (34828517376*R+21971896667) = 3486784401*R+2199670625 := by
  have h1 : shortcutStep (34828517376*R+21971896667) = 52242776064*R+32957845001 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (52242776064*R+32957845001) = 78364164096*R+49436767502 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (78364164096*R+49436767502) = 39182082048*R+24718383751 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (39182082048*R+24718383751) = 58773123072*R+37077575627 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (58773123072*R+37077575627) = 88159684608*R+55616363441 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (88159684608*R+55616363441) = 132239526912*R+83424545162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (132239526912*R+83424545162) = 66119763456*R+41712272581 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (66119763456*R+41712272581) = 99179645184*R+62568408872 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (99179645184*R+62568408872) = 49589822592*R+31284204436 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (49589822592*R+31284204436) = 24794911296*R+15642102218 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (24794911296*R+15642102218) = 12397455648*R+7821051109 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (12397455648*R+7821051109) = 18596183472*R+11731576664 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (18596183472*R+11731576664) = 9298091736*R+5865788332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (9298091736*R+5865788332) = 4649045868*R+2932894166 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (4649045868*R+2932894166) = 2324522934*R+1466447083 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h16 : shortcutStep (2324522934*R+1466447083) = 3486784401*R+2199670625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-- The caller `96*2^L*w-110` with `L = 21+11j`. -/
def caller (j w : ℕ) : ℕ := 201326592*2048^j*w-110

theorem fusion (j w : ℕ) (hw : (2187^j*w) % 512 = 323) :
    shortcutStep^[35+11*j] (caller j w) = shortcutStep^[35+11*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | pos
    · simp at hw
    · exact pos
  obtain ⟨R, hR⟩ : ∃ R, 2187^j*w = 512*R+323 := ⟨(2187^j*w)/512, by omega⟩
  have p : 1 ≤ 2048^j*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(j+1)*(49152*w)-55 := by
    unfold caller
    rw [show 201326592*2048^j*w = 201326592*(2048^j*w) by ring,
      show 2048^(j+1)*(49152*w) = 100663296*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[35+11*j] (caller j w) = 3486784401*R+2199670625 := by
    rw [show 35+11*j = 23+(11*(j+1)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(j+1)*(49152*w) = 107495424*(2187^j*w) by ring, hR,
      show 107495424*(512*R+323)-55 = 55037657088*R+34721021897 by omega]
    exact xtail R
  have y0 : 9*caller j w-1 = 524288*(3456*(2048^j*w))-991 := by
    unfold caller
    rw [show 201326592*2048^j*w = 201326592*(2048^j*w) by ring]
    generalize 2048^j*w = X at p
    omega
  have yside : shortcutStep^[35+11*j] (9*caller j w-1) = 3486784401*R+2199670625 := by
    have pm : 1 ≤ 3456*(2048^j*w) := by omega
    rw [show 35+11*j = 16+(11*(j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(3456*(2048^j*w)) = 2048^(j+0)*(68024448*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(j+0)*(68024448*w) = 68024448*(2187^j*w) by ring, hR,
      show 68024448*(512*R+323)-37 = 34828517376*R+21971896667 by omega]
    exact ytail R
  rw [bside, yside]

/-- The family written on `h`: `3h+2 = 2^L w` with `L = 21+11j` and `2187^j w ≡ 323 mod 512`. -/
def Cell (h : ℕ) : Prop := ∃ j w, (2187^j*w) % 512 = 323 ∧ 3*h+2 = 2^(21+11*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  have e : caller j w = 82+288*h := by
    have pw : 2^(21+11*j) = 2097152*2048^j := by
      rw [pow_add, pow_mul]; norm_num
    rw [pw] at eq
    unfold caller
    rw [show 201326592*2048^j*w = 96*(2097152*2048^j*w) by ring, ← eq]
    omega
  rw [← e, Row314DriftZeroLaps.labels inv (35+11*j) (caller j w),
    Row314DriftZeroLaps.labels inv (35+11*j) (9*caller j w-1), fusion j w hw]

#print axioms fusion
#print axioms goal
end M10

/-- The union of the three c=9 families. -/
def FusedC9 (h : ℕ) : Prop := M1.Cell h ∨ M5.Cell h ∨ M10.Cell h

theorem fusedC9_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedC9 h) : Goal W P h := by
  rcases hit with hit | hit | hit
  · intro _; exact M1.goal inv hit
  · intro _; exact M5.goal inv hit
  · intro _; exact M10.goal inv hit

/-- Clock-5, c=6 and c=9 fused cells. -/
def FusedAllC9 (h : ℕ) : Prop :=
  Row314DriftZeroCutC6.FusedAllC6 h ∨ FusedC9 h

theorem fusedAllC9_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} {h : ℕ}
    (hit : FusedAllC9 h) : Goal W P h := by
  rcases hit with hit | hit
  · exact Row314DriftZeroCutC6.fusedAllC6_goal inv hit
  · exact fusedC9_goal inv hit

/-- The Middle-footprint obligation with clock-5, c=6 and c=9 fused cells removed. -/
def CutC9 (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬FusedAllC9 h → Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Paid (Row314MiddleFootprints.weight L) h → ¬Checked h →
    Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff_cutC9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ CutC9 L P := by
  constructor
  · intro rem h _ t s x p c
    exact rem h t s x p c
  · intro cut h t s x p c
    by_cases hit : FusedAllC9 h
    · exact fusedAllC9_goal inv hit
    · exact cut h hit t s x p c

theorem cutC6_iff_cutC9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314DriftZeroCutC6.CutC6 L P ↔ CutC9 L P :=
  (Row314DriftZeroCutC6.remaining_iff_cutC6 inv L).symm.trans (remaining_iff_cutC9 inv L)

theorem open_steps_iff_cutC9 {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CutC9 L ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff_cutC9 inv L)

#print axioms fusedC9_goal
#print axioms remaining_iff_cutC9
#print axioms cutC6_iff_cutC9
#print axioms open_steps_iff_cutC9
end CollatzConjecture.Row314DriftZeroCutC9
