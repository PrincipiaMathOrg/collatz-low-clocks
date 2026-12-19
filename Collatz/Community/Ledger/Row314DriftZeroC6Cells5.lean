import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 5/12: [(14, 31), (25, 61), (36, 23), (47, 37)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells5
open Function


namespace C14_31

private theorem btail (R : ℕ) :
    shortcutStep^[13] (53747712*R+26033993) = 4782969*R+2316746 := by
  have h1 : shortcutStep (53747712*R+26033993) = 80621568*R+39050990 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (80621568*R+39050990) = 40310784*R+19525495 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (40310784*R+19525495) = 60466176*R+29288243 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (60466176*R+29288243) = 90699264*R+43932365 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (90699264*R+43932365) = 136048896*R+65898548 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (136048896*R+65898548) = 68024448*R+32949274 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (68024448*R+32949274) = 34012224*R+16474637 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (34012224*R+16474637) = 51018336*R+24711956 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (51018336*R+24711956) = 25509168*R+12355978 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (25509168*R+12355978) = 12754584*R+6177989 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (12754584*R+6177989) = 19131876*R+9266984 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (19131876*R+9266984) = 9565938*R+4633492 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (9565938*R+4633492) = 4782969*R+2316746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (34012224*R+16474634) = 4782969*R+2316746 := by
  have h1 : shortcutStep (34012224*R+16474634) = 17006112*R+8237317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (17006112*R+8237317) = 25509168*R+12355976 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (25509168*R+12355976) = 12754584*R+6177988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (12754584*R+6177988) = 6377292*R+3088994 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (6377292*R+3088994) = 3188646*R+1544497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3188646*R+1544497) = 4782969*R+2316746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 14 mod 176, w ≡ 31 mod 64). -/
def caller (j w : ℕ) : ℕ := 1572864*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(14+176*j)*w := by
  have pw : 2^(14+176*j) = 16384*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1572864*P*w = 1572864*(P*w) := by ring
  have e2 : 16384*P*w = 16384*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(16384*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 31) :
    shortcutStep^[25+176*j] (caller j w) = shortcutStep^[25+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+31 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 31 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+1)*(384*w)-55 := by
    unfold caller
    rw [show 1572864*2048^(16*j)*w = 1572864*(2048^(16*j)*w) by ring,
      show 2048^(16*j+1)*(384*w) = 786432*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[25+176*j] (caller j w) = 4782969*R+2316746 := by
    rw [show 25+176*j = 13+(11*(16*j+1)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+1)*(384*w) = 839808*(2187^(16*j)*w) by ring, hR,
      show 839808*(64*R+31)-55 = 53747712*R+26033993 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(27*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 1572864*2048^(16*j)*w = 1572864*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[25+176*j] (9*caller j w-1) = 4782969*R+2316746 := by
    have pm : 1 ≤ 27*(2048^(16*j)*w) := by omega
    rw [show 25+176*j = 6+(11*(16*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(27*(2048^(16*j)*w)) = 2048^(16*j+0)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+0)*(531441*w) = 531441*(2187^(16*j)*w) by ring, hR,
      show 531441*(64*R+31)-37 = 34012224*R+16474634 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 95 ∧ 3*h+2 = 2^(14+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (25+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (25+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C14_31


namespace C25_61

private theorem btail (R : ℕ) :
    shortcutStep^[13] (117546246144*R+112036265801) = 10460353203*R+9970024142 := by
  have h1 : shortcutStep (117546246144*R+112036265801) = 176319369216*R+168054398702 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (176319369216*R+168054398702) = 88159684608*R+84027199351 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (88159684608*R+84027199351) = 132239526912*R+126040799027 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (132239526912*R+126040799027) = 198359290368*R+189061198541 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (198359290368*R+189061198541) = 297538935552*R+283591797812 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (297538935552*R+283591797812) = 148769467776*R+141795898906 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (148769467776*R+141795898906) = 74384733888*R+70897949453 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (74384733888*R+70897949453) = 111577100832*R+106346924180 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (111577100832*R+106346924180) = 55788550416*R+53173462090 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (55788550416*R+53173462090) = 27894275208*R+26586731045 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (27894275208*R+26586731045) = 41841412812*R+39880096568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (41841412812*R+39880096568) = 20920706406*R+19940048284 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (20920706406*R+19940048284) = 10460353203*R+9970024142 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (74384733888*R+70897949450) = 10460353203*R+9970024142 := by
  have h1 : shortcutStep (74384733888*R+70897949450) = 37192366944*R+35448974725 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (37192366944*R+35448974725) = 55788550416*R+53173462088 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (55788550416*R+53173462088) = 27894275208*R+26586731044 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (27894275208*R+26586731044) = 13947137604*R+13293365522 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (13947137604*R+13293365522) = 6973568802*R+6646682761 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6973568802*R+6646682761) = 10460353203*R+9970024142 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 25 mod 176, w ≡ 61 mod 64). -/
def caller (j w : ℕ) : ℕ := 3221225472*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(25+176*j)*w := by
  have pw : 2^(25+176*j) = 33554432*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3221225472*P*w = 3221225472*(P*w) := by ring
  have e2 : 33554432*P*w = 33554432*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(33554432*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 61) :
    shortcutStep^[36+176*j] (caller j w) = shortcutStep^[36+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+61 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 61 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+2)*(384*w)-55 := by
    unfold caller
    rw [show 3221225472*2048^(16*j)*w = 3221225472*(2048^(16*j)*w) by ring,
      show 2048^(16*j+2)*(384*w) = 1610612736*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[36+176*j] (caller j w) = 10460353203*R+9970024142 := by
    rw [show 36+176*j = 13+(11*(16*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+2)*(384*w) = 1836660096*(2187^(16*j)*w) by ring, hR,
      show 1836660096*(64*R+61)-55 = 117546246144*R+112036265801 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(55296*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 3221225472*2048^(16*j)*w = 3221225472*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[36+176*j] (9*caller j w-1) = 10460353203*R+9970024142 := by
    have pm : 1 ≤ 55296*(2048^(16*j)*w) := by omega
    rw [show 36+176*j = 6+(11*(16*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(55296*(2048^(16*j)*w)) = 2048^(16*j+1)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+1)*(531441*w) = 1162261467*(2187^(16*j)*w) by ring, hR,
      show 1162261467*(64*R+61)-37 = 74384733888*R+70897949450 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 61 ∧ 3*h+2 = 2^(25+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (36+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (36+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C25_61


namespace C36_23

private theorem btail (R : ℕ) :
    shortcutStep^[13] (257073640316928*R+92385839488841) = 22876792454961*R+8221347288497 := by
  have h1 : shortcutStep (257073640316928*R+92385839488841) = 385610460475392*R+138578759233262 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (385610460475392*R+138578759233262) = 192805230237696*R+69289379616631 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (192805230237696*R+69289379616631) = 289207845356544*R+103934069424947 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (289207845356544*R+103934069424947) = 433811768034816*R+155901104137421 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (433811768034816*R+155901104137421) = 650717652052224*R+233851656206132 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (650717652052224*R+233851656206132) = 325358826026112*R+116925828103066 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (325358826026112*R+116925828103066) = 162679413013056*R+58462914051533 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (162679413013056*R+58462914051533) = 244019119519584*R+87694371077300 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (244019119519584*R+87694371077300) = 122009559759792*R+43847185538650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (122009559759792*R+43847185538650) = 61004779879896*R+21923592769325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (61004779879896*R+21923592769325) = 91507169819844*R+32885389153988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (91507169819844*R+32885389153988) = 45753584909922*R+16442694576994 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (45753584909922*R+16442694576994) = 22876792454961*R+8221347288497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (162679413013056*R+58462914051530) = 22876792454961*R+8221347288497 := by
  have h1 : shortcutStep (162679413013056*R+58462914051530) = 81339706506528*R+29231457025765 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (81339706506528*R+29231457025765) = 122009559759792*R+43847185538648 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (122009559759792*R+43847185538648) = 61004779879896*R+21923592769324 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (61004779879896*R+21923592769324) = 30502389939948*R+10961796384662 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (30502389939948*R+10961796384662) = 15251194969974*R+5480898192331 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (15251194969974*R+5480898192331) = 22876792454961*R+8221347288497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 36 mod 176, w ≡ 23 mod 64). -/
def caller (j w : ℕ) : ℕ := 6597069766656*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(36+176*j)*w := by
  have pw : 2^(36+176*j) = 68719476736*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 6597069766656*P*w = 6597069766656*(P*w) := by ring
  have e2 : 68719476736*P*w = 68719476736*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(68719476736*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 23) :
    shortcutStep^[47+176*j] (caller j w) = shortcutStep^[47+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+23 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 23 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+3)*(384*w)-55 := by
    unfold caller
    rw [show 6597069766656*2048^(16*j)*w = 6597069766656*(2048^(16*j)*w) by ring,
      show 2048^(16*j+3)*(384*w) = 3298534883328*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[47+176*j] (caller j w) = 22876792454961*R+8221347288497 := by
    rw [show 47+176*j = 13+(11*(16*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+3)*(384*w) = 4016775629952*(2187^(16*j)*w) by ring, hR,
      show 4016775629952*(64*R+23)-55 = 257073640316928*R+92385839488841 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(113246208*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 6597069766656*2048^(16*j)*w = 6597069766656*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[47+176*j] (9*caller j w-1) = 22876792454961*R+8221347288497 := by
    have pm : 1 ≤ 113246208*(2048^(16*j)*w) := by omega
    rw [show 47+176*j = 6+(11*(16*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(113246208*(2048^(16*j)*w)) = 2048^(16*j+2)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+2)*(531441*w) = 2541865828329*(2187^(16*j)*w) by ring, hR,
      show 2541865828329*(64*R+23)-37 = 162679413013056*R+58462914051530 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 23 ∧ 3*h+2 = 2^(36+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (47+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (47+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C36_23


namespace C47_37

private theorem btail (R : ℕ) :
    shortcutStep^[13] (562220051373121536*R+325033467200085833) = 50031545098999707*R+28924487010359201 := by
  have h1 : shortcutStep (562220051373121536*R+325033467200085833) = 843330077059682304*R+487550200800128750 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (843330077059682304*R+487550200800128750) = 421665038529841152*R+243775100400064375 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (421665038529841152*R+243775100400064375) = 632497557794761728*R+365662650600096563 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (632497557794761728*R+365662650600096563) = 948746336692142592*R+548493975900144845 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (948746336692142592*R+548493975900144845) = 1423119505038213888*R+822740963850217268 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1423119505038213888*R+822740963850217268) = 711559752519106944*R+411370481925108634 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (711559752519106944*R+411370481925108634) = 355779876259553472*R+205685240962554317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (355779876259553472*R+205685240962554317) = 533669814389330208*R+308527861443831476 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (533669814389330208*R+308527861443831476) = 266834907194665104*R+154263930721915738 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (266834907194665104*R+154263930721915738) = 133417453597332552*R+77131965360957869 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (133417453597332552*R+77131965360957869) = 200126180395998828*R+115697948041436804 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (200126180395998828*R+115697948041436804) = 100063090197999414*R+57848974020718402 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (100063090197999414*R+57848974020718402) = 50031545098999707*R+28924487010359201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (355779876259553472*R+205685240962554314) = 50031545098999707*R+28924487010359201 := by
  have h1 : shortcutStep (355779876259553472*R+205685240962554314) = 177889938129776736*R+102842620481277157 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (177889938129776736*R+102842620481277157) = 266834907194665104*R+154263930721915736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (266834907194665104*R+154263930721915736) = 133417453597332552*R+77131965360957868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (133417453597332552*R+77131965360957868) = 66708726798666276*R+38565982680478934 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (66708726798666276*R+38565982680478934) = 33354363399333138*R+19282991340239467 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (33354363399333138*R+19282991340239467) = 50031545098999707*R+28924487010359201 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 47 mod 176, w ≡ 37 mod 64). -/
def caller (j w : ℕ) : ℕ := 13510798882111488*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(47+176*j)*w := by
  have pw : 2^(47+176*j) = 140737488355328*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 13510798882111488*P*w = 13510798882111488*(P*w) := by ring
  have e2 : 140737488355328*P*w = 140737488355328*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(140737488355328*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 37) :
    shortcutStep^[58+176*j] (caller j w) = shortcutStep^[58+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+37 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 37 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+4)*(384*w)-55 := by
    unfold caller
    rw [show 13510798882111488*2048^(16*j)*w = 13510798882111488*(2048^(16*j)*w) by ring,
      show 2048^(16*j+4)*(384*w) = 6755399441055744*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[58+176*j] (caller j w) = 50031545098999707*R+28924487010359201 := by
    rw [show 58+176*j = 13+(11*(16*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+4)*(384*w) = 8784688302705024*(2187^(16*j)*w) by ring, hR,
      show 8784688302705024*(64*R+37)-55 = 562220051373121536*R+325033467200085833 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(231928233984*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 13510798882111488*2048^(16*j)*w = 13510798882111488*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[58+176*j] (9*caller j w-1) = 50031545098999707*R+28924487010359201 := by
    have pm : 1 ≤ 231928233984*(2048^(16*j)*w) := by omega
    rw [show 58+176*j = 6+(11*(16*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(231928233984*(2048^(16*j)*w)) = 2048^(16*j+3)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+3)*(531441*w) = 5559060566555523*(2187^(16*j)*w) by ring, hR,
      show 5559060566555523*(64*R+37)-37 = 355779876259553472*R+205685240962554314 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 37 ∧ 3*h+2 = 2^(47+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (58+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (58+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C47_37


end CollatzConjecture.Row314DriftZeroC6Cells5
