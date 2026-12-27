import Collatz.Community.Ledger.Row314DriftZeroLaps

set_option exponentiation.threshold 1024

/-! c=7 sibling drift-zero fusion cells (L mod 352, w mod 128), part 9/16: [(19, 3), (30, 105), (41, 91), (52, 113)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+12] B = shortcutStep^[L+12] (9B-1)`.
Template: Row314DriftZeroC6Cells1..12. -/

namespace CollatzConjecture.Row314DriftZeroC7Cells9
open Function


namespace C19_3

private theorem btail (R : ℕ) :
    shortcutStep^[8] (3673320192*R+86093387) = 387420489*R+9080162 := by
  have h1 : shortcutStep (3673320192*R+86093387) = 5509980288*R+129140081 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (5509980288*R+129140081) = 8264970432*R+193710122 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (8264970432*R+193710122) = 4132485216*R+96855061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (4132485216*R+96855061) = 6198727824*R+145282592 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (6198727824*R+145282592) = 3099363912*R+72641296 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3099363912*R+72641296) = 1549681956*R+36320648 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1549681956*R+36320648) = 774840978*R+18160324 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (774840978*R+18160324) = 387420489*R+9080162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (2176782336*R+51018299) = 387420489*R+9080162 := by
  have h1 : shortcutStep (2176782336*R+51018299) = 3265173504*R+76527449 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3265173504*R+76527449) = 4897760256*R+114791174 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4897760256*R+114791174) = 2448880128*R+57395587 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2448880128*R+57395587) = 3673320192*R+86093381 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3673320192*R+86093381) = 5509980288*R+129140072 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5509980288*R+129140072) = 2754990144*R+64570036 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2754990144*R+64570036) = 1377495072*R+32285018 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1377495072*R+32285018) = 688747536*R+16142509 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (688747536*R+16142509) = 1033121304*R+24213764 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1033121304*R+24213764) = 516560652*R+12106882 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (516560652*R+12106882) = 258280326*R+6053441 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (258280326*R+6053441) = 387420489*R+9080162 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 19 mod 352, w ≡ 3 mod 128). -/
def caller (j w : ℕ) : ℕ := 50331648*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(19+352*j)*w := by
  have pw : 2^(19+352*j) = 524288*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 50331648*P*w = 50331648*(P*w) := by ring
  have e2 : 524288*P*w = 524288*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(524288*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 3) :
    shortcutStep^[31+352*j] (caller j w) = shortcutStep^[31+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+3 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 3 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+2)*(6*w)-55 := by
    unfold caller
    rw [show 50331648*2048^(32*j)*w = 50331648*(2048^(32*j)*w) by ring,
      show 2048^(32*j+2)*(6*w) = 25165824*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[31+352*j] (caller j w) = 387420489*R+9080162 := by
    rw [show 31+352*j = 8+(11*(32*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+2)*(6*w) = 28697814*(2187^(32*j)*w) by ring, hR,
      show 28697814*(128*R+3)-55 = 3673320192*R+86093387 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(864*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 50331648*2048^(32*j)*w = 50331648*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[31+352*j] (9*caller j w-1) = 387420489*R+9080162 := by
    have pm : 1 ≤ 864*(2048^(32*j)*w) := by omega
    rw [show 31+352*j = 12+(11*(32*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(864*(2048^(32*j)*w)) = 2048^(32*j+0)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+0)*(17006112*w) = 17006112*(2187^(32*j)*w) by ring, hR,
      show 17006112*(128*R+3)-37 = 2176782336*R+51018299 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 259 ∧ 3*h+2 = 2^(19+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (31+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (31+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C19_3


namespace C30_105

private theorem btail (R : ℕ) :
    shortcutStep^[8] (8033551259904*R+6590022517835) = 847288609443*R+695041437428 := by
  have h1 : shortcutStep (8033551259904*R+6590022517835) = 12050326889856*R+9885033776753 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (12050326889856*R+9885033776753) = 18075490334784*R+14827550665130 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (18075490334784*R+14827550665130) = 9037745167392*R+7413775332565 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (9037745167392*R+7413775332565) = 13556617751088*R+11120662998848 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (13556617751088*R+11120662998848) = 6778308875544*R+5560331499424 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6778308875544*R+5560331499424) = 3389154437772*R+2780165749712 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3389154437772*R+2780165749712) = 1694577218886*R+1390082874856 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1694577218886*R+1390082874856) = 847288609443*R+695041437428 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (4760622968832*R+3905198529083) = 847288609443*R+695041437428 := by
  have h1 : shortcutStep (4760622968832*R+3905198529083) = 7140934453248*R+5857797793625 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (7140934453248*R+5857797793625) = 10711401679872*R+8786696690438 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (10711401679872*R+8786696690438) = 5355700839936*R+4393348345219 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (5355700839936*R+4393348345219) = 8033551259904*R+6590022517829 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (8033551259904*R+6590022517829) = 12050326889856*R+9885033776744 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (12050326889856*R+9885033776744) = 6025163444928*R+4942516888372 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (6025163444928*R+4942516888372) = 3012581722464*R+2471258444186 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3012581722464*R+2471258444186) = 1506290861232*R+1235629222093 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1506290861232*R+1235629222093) = 2259436291848*R+1853443833140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2259436291848*R+1853443833140) = 1129718145924*R+926721916570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1129718145924*R+926721916570) = 564859072962*R+463360958285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (564859072962*R+463360958285) = 847288609443*R+695041437428 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 30 mod 352, w ≡ 105 mod 128). -/
def caller (j w : ℕ) : ℕ := 103079215104*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(30+352*j)*w := by
  have pw : 2^(30+352*j) = 1073741824*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 103079215104*P*w = 103079215104*(P*w) := by ring
  have e2 : 1073741824*P*w = 1073741824*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1073741824*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 105) :
    shortcutStep^[42+352*j] (caller j w) = shortcutStep^[42+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+105 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 105 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+3)*(6*w)-55 := by
    unfold caller
    rw [show 103079215104*2048^(32*j)*w = 103079215104*(2048^(32*j)*w) by ring,
      show 2048^(32*j+3)*(6*w) = 51539607552*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[42+352*j] (caller j w) = 847288609443*R+695041437428 := by
    rw [show 42+352*j = 8+(11*(32*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+3)*(6*w) = 62762119218*(2187^(32*j)*w) by ring, hR,
      show 62762119218*(128*R+105)-55 = 8033551259904*R+6590022517835 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1769472*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 103079215104*2048^(32*j)*w = 103079215104*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[42+352*j] (9*caller j w-1) = 847288609443*R+695041437428 := by
    have pm : 1 ≤ 1769472*(2048^(32*j)*w) := by omega
    rw [show 42+352*j = 12+(11*(32*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1769472*(2048^(32*j)*w)) = 2048^(32*j+1)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+1)*(17006112*w) = 37192366944*(2187^(32*j)*w) by ring, hR,
      show 37192366944*(128*R+105)-37 = 4760622968832*R+3905198529083 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 233 ∧ 3*h+2 = 2^(30+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (42+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (42+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C30_105


namespace C41_91

private theorem btail (R : ℕ) :
    shortcutStep^[8] (17569376605410048*R+12490728680408651) = 1853020188851841*R+1317381540511850 := by
  have h1 : shortcutStep (17569376605410048*R+12490728680408651) = 26354064908115072*R+18736093020612977 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (26354064908115072*R+18736093020612977) = 39531097362172608*R+28104139530919466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (39531097362172608*R+28104139530919466) = 19765548681086304*R+14052069765459733 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (19765548681086304*R+14052069765459733) = 29648323021629456*R+21078104648189600 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (29648323021629456*R+21078104648189600) = 14824161510814728*R+10539052324094800 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (14824161510814728*R+10539052324094800) = 7412080755407364*R+5269526162047400 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7412080755407364*R+5269526162047400) = 3706040377703682*R+2634763081023700 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3706040377703682*R+2634763081023700) = 1853020188851841*R+1317381540511850 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (10411482432835584*R+7401913292094011) = 1853020188851841*R+1317381540511850 := by
  have h1 : shortcutStep (10411482432835584*R+7401913292094011) = 15617223649253376*R+11102869938141017 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (15617223649253376*R+11102869938141017) = 23425835473880064*R+16654304907211526 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (23425835473880064*R+16654304907211526) = 11712917736940032*R+8327152453605763 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (11712917736940032*R+8327152453605763) = 17569376605410048*R+12490728680408645 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (17569376605410048*R+12490728680408645) = 26354064908115072*R+18736093020612968 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (26354064908115072*R+18736093020612968) = 13177032454057536*R+9368046510306484 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (13177032454057536*R+9368046510306484) = 6588516227028768*R+4684023255153242 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (6588516227028768*R+4684023255153242) = 3294258113514384*R+2342011627576621 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3294258113514384*R+2342011627576621) = 4941387170271576*R+3513017441364932 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (4941387170271576*R+3513017441364932) = 2470693585135788*R+1756508720682466 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (2470693585135788*R+1756508720682466) = 1235346792567894*R+878254360341233 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (1235346792567894*R+878254360341233) = 1853020188851841*R+1317381540511850 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 41 mod 352, w ≡ 91 mod 128). -/
def caller (j w : ℕ) : ℕ := 211106232532992*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(41+352*j)*w := by
  have pw : 2^(41+352*j) = 2199023255552*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 211106232532992*P*w = 211106232532992*(P*w) := by ring
  have e2 : 2199023255552*P*w = 2199023255552*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2199023255552*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 91) :
    shortcutStep^[53+352*j] (caller j w) = shortcutStep^[53+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+91 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 91 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+4)*(6*w)-55 := by
    unfold caller
    rw [show 211106232532992*2048^(32*j)*w = 211106232532992*(2048^(32*j)*w) by ring,
      show 2048^(32*j+4)*(6*w) = 105553116266496*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[53+352*j] (caller j w) = 1853020188851841*R+1317381540511850 := by
    rw [show 53+352*j = 8+(11*(32*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+4)*(6*w) = 137260754729766*(2187^(32*j)*w) by ring, hR,
      show 137260754729766*(128*R+91)-55 = 17569376605410048*R+12490728680408651 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(3623878656*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 211106232532992*2048^(32*j)*w = 211106232532992*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[53+352*j] (9*caller j w-1) = 1853020188851841*R+1317381540511850 := by
    have pm : 1 ≤ 3623878656*(2048^(32*j)*w) := by omega
    rw [show 53+352*j = 12+(11*(32*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(3623878656*(2048^(32*j)*w)) = 2048^(32*j+2)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+2)*(17006112*w) = 81339706506528*(2187^(32*j)*w) by ring, hR,
      show 81339706506528*(128*R+91)-37 = 10411482432835584*R+7401913292094011 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 91 ∧ 3*h+2 = 2^(41+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (53+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (53+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C41_91


namespace C52_113

private theorem btail (R : ℕ) :
    shortcutStep^[8] (38424226636031774976*R+33921387577121801291) = 4052555153018976267*R+3577646346024564980 := by
  have h1 : shortcutStep (38424226636031774976*R+33921387577121801291) = 57636339954047662464*R+50882081365682701937 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (57636339954047662464*R+50882081365682701937) = 86454509931071493696*R+76323122048524052906 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (86454509931071493696*R+76323122048524052906) = 43227254965535746848*R+38161561024262026453 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (43227254965535746848*R+38161561024262026453) = 64840882448303620272*R+57242341536393039680 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (64840882448303620272*R+57242341536393039680) = 32420441224151810136*R+28621170768196519840 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (32420441224151810136*R+28621170768196519840) = 16210220612075905068*R+14310585384098259920 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (16210220612075905068*R+14310585384098259920) = 8105110306037952534*R+7155292692049129960 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (8105110306037952534*R+7155292692049129960) = 4052555153018976267*R+3577646346024564980 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (22769912080611422208*R+20101563008664771131) = 4052555153018976267*R+3577646346024564980 := by
  have h1 : shortcutStep (22769912080611422208*R+20101563008664771131) = 34154868120917133312*R+30152344512997156697 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (34154868120917133312*R+30152344512997156697) = 51232302181375699968*R+45228516769495735046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (51232302181375699968*R+45228516769495735046) = 25616151090687849984*R+22614258384747867523 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (25616151090687849984*R+22614258384747867523) = 38424226636031774976*R+33921387577121801285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (38424226636031774976*R+33921387577121801285) = 57636339954047662464*R+50882081365682701928 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (57636339954047662464*R+50882081365682701928) = 28818169977023831232*R+25441040682841350964 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (28818169977023831232*R+25441040682841350964) = 14409084988511915616*R+12720520341420675482 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (14409084988511915616*R+12720520341420675482) = 7204542494255957808*R+6360260170710337741 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (7204542494255957808*R+6360260170710337741) = 10806813741383936712*R+9540390256065506612 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (10806813741383936712*R+9540390256065506612) = 5403406870691968356*R+4770195128032753306 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (5403406870691968356*R+4770195128032753306) = 2701703435345984178*R+2385097564016376653 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (2701703435345984178*R+2385097564016376653) = 4052555153018976267*R+3577646346024564980 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 52 mod 352, w ≡ 113 mod 128). -/
def caller (j w : ℕ) : ℕ := 432345564227567616*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(52+352*j)*w := by
  have pw : 2^(52+352*j) = 4503599627370496*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 432345564227567616*P*w = 432345564227567616*(P*w) := by ring
  have e2 : 4503599627370496*P*w = 4503599627370496*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(4503599627370496*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 113) :
    shortcutStep^[64+352*j] (caller j w) = shortcutStep^[64+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+113 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 113 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+5)*(6*w)-55 := by
    unfold caller
    rw [show 432345564227567616*2048^(32*j)*w = 432345564227567616*(2048^(32*j)*w) by ring,
      show 2048^(32*j+5)*(6*w) = 216172782113783808*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[64+352*j] (caller j w) = 4052555153018976267*R+3577646346024564980 := by
    rw [show 64+352*j = 8+(11*(32*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+5)*(6*w) = 300189270593998242*(2187^(32*j)*w) by ring, hR,
      show 300189270593998242*(128*R+113)-55 = 38424226636031774976*R+33921387577121801291 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(7421703487488*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 432345564227567616*2048^(32*j)*w = 432345564227567616*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[64+352*j] (9*caller j w-1) = 4052555153018976267*R+3577646346024564980 := by
    have pm : 1 ≤ 7421703487488*(2048^(32*j)*w) := by omega
    rw [show 64+352*j = 12+(11*(32*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(7421703487488*(2048^(32*j)*w)) = 2048^(32*j+3)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+3)*(17006112*w) = 177889938129776736*(2187^(32*j)*w) by ring, hR,
      show 177889938129776736*(128*R+113)-37 = 22769912080611422208*R+20101563008664771131 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 113 ∧ 3*h+2 = 2^(52+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (64+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (64+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C52_113


end CollatzConjecture.Row314DriftZeroC7Cells9
