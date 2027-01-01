import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! Clock-5 drift-zero fusion cells (L mod 88, w mod 32): (35,17), (39,9), (46,19),
(50,27), (57,25), (61,17), (68,11), (72,19), (79,1), (83,25).
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+10] B = shortcutStep^[L+10] (9B-1)`.
Template: Row314DriftZeroFusion (cell (17,1)) and Row314DriftZeroCellsA. -/

namespace CollatzConjecture.Row314DriftZeroCellsB1
open Function


namespace C35_17

private theorem btail (R : ℕ) :
    shortcutStep^[11] (64268410079232*R+34142592854537) = 7625597484987*R+4051098663893 := by
  have h1 : shortcutStep (64268410079232*R+34142592854537) = 96402615118848*R+51213889281806 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (96402615118848*R+51213889281806) = 48201307559424*R+25606944640903 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (48201307559424*R+25606944640903) = 72301961339136*R+38410416961355 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (72301961339136*R+38410416961355) = 108452942008704*R+57615625442033 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (108452942008704*R+57615625442033) = 162679413013056*R+86423438163050 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (162679413013056*R+86423438163050) = 81339706506528*R+43211719081525 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (81339706506528*R+43211719081525) = 122009559759792*R+64817578622288 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (122009559759792*R+64817578622288) = 61004779879896*R+32408789311144 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (61004779879896*R+32408789311144) = 30502389939948*R+16204394655572 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (30502389939948*R+16204394655572) = 15251194969974*R+8102197327786 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (15251194969974*R+8102197327786) = 7625597484987*R+4051098663893 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (38084983750656*R+20232647617499) = 7625597484987*R+4051098663893 := by
  have h1 : shortcutStep (38084983750656*R+20232647617499) = 57127475625984*R+30348971426249 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (57127475625984*R+30348971426249) = 85691213438976*R+45523457139374 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (85691213438976*R+45523457139374) = 42845606719488*R+22761728569687 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (42845606719488*R+22761728569687) = 64268410079232*R+34142592854531 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (64268410079232*R+34142592854531) = 96402615118848*R+51213889281797 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (96402615118848*R+51213889281797) = 144603922678272*R+76820833922696 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (144603922678272*R+76820833922696) = 72301961339136*R+38410416961348 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (72301961339136*R+38410416961348) = 36150980669568*R+19205208480674 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (36150980669568*R+19205208480674) = 18075490334784*R+9602604240337 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (18075490334784*R+9602604240337) = 27113235502176*R+14403906360506 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (27113235502176*R+14403906360506) = 13556617751088*R+7201953180253 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (13556617751088*R+7201953180253) = 20334926626632*R+10802929770380 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (20334926626632*R+10802929770380) = 10167463313316*R+5401464885190 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (10167463313316*R+5401464885190) = 5083731656658*R+2700732442595 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (5083731656658*R+2700732442595) = 7625597484987*R+4051098663893 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 35 mod 88, w ≡ 17 mod 32): `B = 3*2^(35+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 3298534883328*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(35+88*j)*w := by
  have pw : 2^(35+88*j) = 34359738368*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3298534883328*P*w = 3298534883328*(P*w) := by ring
  have e2 : 34359738368*P*w = 34359738368*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(34359738368*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 17) :
    shortcutStep^[45+88*j] (caller j w) = shortcutStep^[45+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+17 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 17 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+3)*(192*w)-55 := by
    unfold caller
    rw [show 3298534883328*2048^(8*j)*w = 3298534883328*(2048^(8*j)*w) by ring,
      show 2048^(8*j+3)*(192*w) = 1649267441664*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[45+88*j] (caller j w) = 7625597484987*R+4051098663893 := by
    rw [show 45+88*j = 11+(11*(8*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+3)*(192*w) = 2008387814976*(2187^(8*j)*w) by ring, hR,
      show 2008387814976*(32*R+17)-55 = 64268410079232*R+34142592854537 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(56623104*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 3298534883328*2048^(8*j)*w = 3298534883328*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[45+88*j] (9*caller j w-1) = 7625597484987*R+4051098663893 := by
    have pm : 1 ≤ 56623104*(2048^(8*j)*w) := by omega
    rw [show 45+88*j = 15+(11*(8*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(56623104*(2048^(8*j)*w)) = 2048^(8*j+1)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+1)*(544195584*w) = 1190155742208*(2187^(8*j)*w) by ring, hR,
      show 1190155742208*(32*R+17)-37 = 38084983750656*R+20232647617499 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 49 ∧ 3*h+2 = 2^(35+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (45+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (45+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C35_17


namespace C39_9

private theorem btail (R : ℕ) :
    shortcutStep^[15] (1028294561267712*R+289207845356489) = 68630377364883*R+19302293633870 := by
  have h1 : shortcutStep (1028294561267712*R+289207845356489) = 1542441841901568*R+433811768034734 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1542441841901568*R+433811768034734) = 771220920950784*R+216905884017367 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (771220920950784*R+216905884017367) = 1156831381426176*R+325358826026051 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1156831381426176*R+325358826026051) = 1735247072139264*R+488038239039077 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1735247072139264*R+488038239039077) = 2602870608208896*R+732057358558616 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2602870608208896*R+732057358558616) = 1301435304104448*R+366028679279308 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1301435304104448*R+366028679279308) = 650717652052224*R+183014339639654 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (650717652052224*R+183014339639654) = 325358826026112*R+91507169819827 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (325358826026112*R+91507169819827) = 488038239039168*R+137260754729741 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (488038239039168*R+137260754729741) = 732057358558752*R+205891132094612 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (732057358558752*R+205891132094612) = 366028679279376*R+102945566047306 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (366028679279376*R+102945566047306) = 183014339639688*R+51472783023653 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (183014339639688*R+51472783023653) = 274521509459532*R+77209174535480 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (274521509459532*R+77209174535480) = 137260754729766*R+38604587267740 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (137260754729766*R+38604587267740) = 68630377364883*R+19302293633870 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (650717652052224*R+183014339639651) = 68630377364883*R+19302293633870 := by
  have h1 : shortcutStep (650717652052224*R+183014339639651) = 976076478078336*R+274521509459477 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (976076478078336*R+274521509459477) = 1464114717117504*R+411782264189216 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1464114717117504*R+411782264189216) = 732057358558752*R+205891132094608 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (732057358558752*R+205891132094608) = 366028679279376*R+102945566047304 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (366028679279376*R+102945566047304) = 183014339639688*R+51472783023652 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (183014339639688*R+51472783023652) = 91507169819844*R+25736391511826 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (91507169819844*R+25736391511826) = 45753584909922*R+12868195755913 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (45753584909922*R+12868195755913) = 68630377364883*R+19302293633870 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 39 mod 88, w ≡ 9 mod 32): `B = 3*2^(39+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 52776558133248*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(39+88*j)*w := by
  have pw : 2^(39+88*j) = 549755813888*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 52776558133248*P*w = 52776558133248*(P*w) := by ring
  have e2 : 549755813888*P*w = 549755813888*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(549755813888*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 9) :
    shortcutStep^[49+88*j] (caller j w) = shortcutStep^[49+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+9 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 9 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+3)*(3072*w)-55 := by
    unfold caller
    rw [show 52776558133248*2048^(8*j)*w = 52776558133248*(2048^(8*j)*w) by ring,
      show 2048^(8*j+3)*(3072*w) = 26388279066624*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[49+88*j] (caller j w) = 68630377364883*R+19302293633870 := by
    rw [show 49+88*j = 15+(11*(8*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+3)*(3072*w) = 32134205039616*(2187^(8*j)*w) by ring, hR,
      show 32134205039616*(32*R+9)-55 = 1028294561267712*R+289207845356489 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(905969664*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 52776558133248*2048^(8*j)*w = 52776558133248*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[49+88*j] (9*caller j w-1) = 68630377364883*R+19302293633870 := by
    have pm : 1 ≤ 905969664*(2048^(8*j)*w) := by omega
    rw [show 49+88*j = 8+(11*(8*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(905969664*(2048^(8*j)*w)) = 2048^(8*j+2)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+2)*(4251528*w) = 20334926626632*(2187^(8*j)*w) by ring, hR,
      show 20334926626632*(32*R+9)-37 = 650717652052224*R+183014339639651 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 73 ∧ 3*h+2 = 2^(39+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (49+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (49+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C39_9


namespace C46_19

private theorem btail (R : ℕ) :
    shortcutStep^[11] (140555012843280384*R+83454538875697673) = 16677181699666569*R+9902076634177019 := by
  have h1 : shortcutStep (140555012843280384*R+83454538875697673) = 210832519264920576*R+125181808313546510 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (210832519264920576*R+125181808313546510) = 105416259632460288*R+62590904156773255 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (105416259632460288*R+62590904156773255) = 158124389448690432*R+93886356235159883 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (158124389448690432*R+93886356235159883) = 237186584173035648*R+140829534352739825 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (237186584173035648*R+140829534352739825) = 355779876259553472*R+211244301529109738 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (355779876259553472*R+211244301529109738) = 177889938129776736*R+105622150764554869 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (177889938129776736*R+105622150764554869) = 266834907194665104*R+158433226146832304 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (266834907194665104*R+158433226146832304) = 133417453597332552*R+79216613073416152 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (133417453597332552*R+79216613073416152) = 66708726798666276*R+39608306536708076 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (66708726798666276*R+39608306536708076) = 33354363399333138*R+19804153268354038 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (33354363399333138*R+19804153268354038) = 16677181699666569*R+9902076634177019 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (83291859462684672*R+49454541555968987) = 16677181699666569*R+9902076634177019 := by
  have h1 : shortcutStep (83291859462684672*R+49454541555968987) = 124937789194027008*R+74181812333953481 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (124937789194027008*R+74181812333953481) = 187406683791040512*R+111272718500930222 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (187406683791040512*R+111272718500930222) = 93703341895520256*R+55636359250465111 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (93703341895520256*R+55636359250465111) = 140555012843280384*R+83454538875697667 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (140555012843280384*R+83454538875697667) = 210832519264920576*R+125181808313546501 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (210832519264920576*R+125181808313546501) = 316248778897380864*R+187772712470319752 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (316248778897380864*R+187772712470319752) = 158124389448690432*R+93886356235159876 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (158124389448690432*R+93886356235159876) = 79062194724345216*R+46943178117579938 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (79062194724345216*R+46943178117579938) = 39531097362172608*R+23471589058789969 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (39531097362172608*R+23471589058789969) = 59296646043258912*R+35207383588184954 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (59296646043258912*R+35207383588184954) = 29648323021629456*R+17603691794092477 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (29648323021629456*R+17603691794092477) = 44472484532444184*R+26405537691138716 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (44472484532444184*R+26405537691138716) = 22236242266222092*R+13202768845569358 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (22236242266222092*R+13202768845569358) = 11118121133111046*R+6601384422784679 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (11118121133111046*R+6601384422784679) = 16677181699666569*R+9902076634177019 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 46 mod 88, w ≡ 19 mod 32): `B = 3*2^(46+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 6755399441055744*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(46+88*j)*w := by
  have pw : 2^(46+88*j) = 70368744177664*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 6755399441055744*P*w = 6755399441055744*(P*w) := by ring
  have e2 : 70368744177664*P*w = 70368744177664*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(70368744177664*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 19) :
    shortcutStep^[56+88*j] (caller j w) = shortcutStep^[56+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+19 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 19 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+4)*(192*w)-55 := by
    unfold caller
    rw [show 6755399441055744*2048^(8*j)*w = 6755399441055744*(2048^(8*j)*w) by ring,
      show 2048^(8*j+4)*(192*w) = 3377699720527872*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[56+88*j] (caller j w) = 16677181699666569*R+9902076634177019 := by
    rw [show 56+88*j = 11+(11*(8*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+4)*(192*w) = 4392344151352512*(2187^(8*j)*w) by ring, hR,
      show 4392344151352512*(32*R+19)-55 = 140555012843280384*R+83454538875697673 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(115964116992*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 6755399441055744*2048^(8*j)*w = 6755399441055744*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[56+88*j] (9*caller j w-1) = 16677181699666569*R+9902076634177019 := by
    have pm : 1 ≤ 115964116992*(2048^(8*j)*w) := by omega
    rw [show 56+88*j = 15+(11*(8*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(115964116992*(2048^(8*j)*w)) = 2048^(8*j+2)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+2)*(544195584*w) = 2602870608208896*(2187^(8*j)*w) by ring, hR,
      show 2602870608208896*(32*R+19)-37 = 83291859462684672*R+49454541555968987 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 83 ∧ 3*h+2 = 2^(46+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (56+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (56+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C46_19


namespace C50_27

private theorem btail (R : ℕ) :
    shortcutStep^[15] (2248880205492486144*R+1897492673384285129) = 150094635296999121*R+126642348531843005 := by
  have h1 : shortcutStep (2248880205492486144*R+1897492673384285129) = 3373320308238729216*R+2846239010076427694 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3373320308238729216*R+2846239010076427694) = 1686660154119364608*R+1423119505038213847 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1686660154119364608*R+1423119505038213847) = 2529990231179046912*R+2134679257557320771 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2529990231179046912*R+2134679257557320771) = 3794985346768570368*R+3202018886335981157 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3794985346768570368*R+3202018886335981157) = 5692478020152855552*R+4803028329503971736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5692478020152855552*R+4803028329503971736) = 2846239010076427776*R+2401514164751985868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2846239010076427776*R+2401514164751985868) = 1423119505038213888*R+1200757082375992934 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1423119505038213888*R+1200757082375992934) = 711559752519106944*R+600378541187996467 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (711559752519106944*R+600378541187996467) = 1067339628778660416*R+900567811781994701 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1067339628778660416*R+900567811781994701) = 1601009443167990624*R+1350851717672992052 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1601009443167990624*R+1350851717672992052) = 800504721583995312*R+675425858836496026 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (800504721583995312*R+675425858836496026) = 400252360791997656*R+337712929418248013 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (400252360791997656*R+337712929418248013) = 600378541187996484*R+506569394127372020 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (600378541187996484*R+506569394127372020) = 300189270593998242*R+253284697063686010 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (300189270593998242*R+253284697063686010) = 150094635296999121*R+126642348531843005 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (1423119505038213888*R+1200757082375992931) = 150094635296999121*R+126642348531843005 := by
  have h1 : shortcutStep (1423119505038213888*R+1200757082375992931) = 2134679257557320832*R+1801135623563989397 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2134679257557320832*R+1801135623563989397) = 3202018886335981248*R+2701703435345984096 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (3202018886335981248*R+2701703435345984096) = 1601009443167990624*R+1350851717672992048 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1601009443167990624*R+1350851717672992048) = 800504721583995312*R+675425858836496024 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (800504721583995312*R+675425858836496024) = 400252360791997656*R+337712929418248012 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (400252360791997656*R+337712929418248012) = 200126180395998828*R+168856464709124006 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (200126180395998828*R+168856464709124006) = 100063090197999414*R+84428232354562003 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (100063090197999414*R+84428232354562003) = 150094635296999121*R+126642348531843005 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 50 mod 88, w ≡ 27 mod 32): `B = 3*2^(50+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 108086391056891904*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(50+88*j)*w := by
  have pw : 2^(50+88*j) = 1125899906842624*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 108086391056891904*P*w = 108086391056891904*(P*w) := by ring
  have e2 : 1125899906842624*P*w = 1125899906842624*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1125899906842624*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 27) :
    shortcutStep^[60+88*j] (caller j w) = shortcutStep^[60+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+27 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 27 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+4)*(3072*w)-55 := by
    unfold caller
    rw [show 108086391056891904*2048^(8*j)*w = 108086391056891904*(2048^(8*j)*w) by ring,
      show 2048^(8*j+4)*(3072*w) = 54043195528445952*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[60+88*j] (caller j w) = 150094635296999121*R+126642348531843005 := by
    rw [show 60+88*j = 15+(11*(8*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+4)*(3072*w) = 70277506421640192*(2187^(8*j)*w) by ring, hR,
      show 70277506421640192*(32*R+27)-55 = 2248880205492486144*R+1897492673384285129 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1855425871872*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 108086391056891904*2048^(8*j)*w = 108086391056891904*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[60+88*j] (9*caller j w-1) = 150094635296999121*R+126642348531843005 := by
    have pm : 1 ≤ 1855425871872*(2048^(8*j)*w) := by omega
    rw [show 60+88*j = 8+(11*(8*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1855425871872*(2048^(8*j)*w)) = 2048^(8*j+3)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+3)*(4251528*w) = 44472484532444184*(2187^(8*j)*w) by ring, hR,
      show 44472484532444184*(32*R+27)-37 = 1423119505038213888*R+1200757082375992931 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 59 ∧ 3*h+2 = 2^(50+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (60+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (60+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C50_27


namespace C57_25

private theorem btail (R : ℕ) :
    shortcutStep^[11] (307393813088254199808*R+240151416475198593545) = 36472996377170786403*R+28494528419664676871 := by
  have h1 : shortcutStep (307393813088254199808*R+240151416475198593545) = 461090719632381299712*R+360227124712797890318 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (461090719632381299712*R+360227124712797890318) = 230545359816190649856*R+180113562356398945159 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (230545359816190649856*R+180113562356398945159) = 345818039724285974784*R+270170343534598417739 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (345818039724285974784*R+270170343534598417739) = 518727059586428962176*R+405255515301897626609 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (518727059586428962176*R+405255515301897626609) = 778090589379643443264*R+607883272952846439914 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (778090589379643443264*R+607883272952846439914) = 389045294689821721632*R+303941636476423219957 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (389045294689821721632*R+303941636476423219957) = 583567942034732582448*R+455912454714634829936 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (583567942034732582448*R+455912454714634829936) = 291783971017366291224*R+227956227357317414968 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (291783971017366291224*R+227956227357317414968) = 145891985508683145612*R+113978113678658707484 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (145891985508683145612*R+113978113678658707484) = 72945992754341572806*R+56989056839329353742 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (72945992754341572806*R+56989056839329353742) = 36472996377170786403*R+28494528419664676871 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (182159296644891377664*R+142311950503821388763) = 36472996377170786403*R+28494528419664676871 := by
  have h1 : shortcutStep (182159296644891377664*R+142311950503821388763) = 273238944967337066496*R+213467925755732083145 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (273238944967337066496*R+213467925755732083145) = 409858417451005599744*R+320201888633598124718 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (409858417451005599744*R+320201888633598124718) = 204929208725502799872*R+160100944316799062359 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (204929208725502799872*R+160100944316799062359) = 307393813088254199808*R+240151416475198593539 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (307393813088254199808*R+240151416475198593539) = 461090719632381299712*R+360227124712797890309 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (461090719632381299712*R+360227124712797890309) = 691636079448571949568*R+540340687069196835464 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (691636079448571949568*R+540340687069196835464) = 345818039724285974784*R+270170343534598417732 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (345818039724285974784*R+270170343534598417732) = 172909019862142987392*R+135085171767299208866 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (172909019862142987392*R+135085171767299208866) = 86454509931071493696*R+67542585883649604433 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (86454509931071493696*R+67542585883649604433) = 129681764896607240544*R+101313878825474406650 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (129681764896607240544*R+101313878825474406650) = 64840882448303620272*R+50656939412737203325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (64840882448303620272*R+50656939412737203325) = 97261323672455430408*R+75985409119105804988 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (97261323672455430408*R+75985409119105804988) = 48630661836227715204*R+37992704559552902494 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (48630661836227715204*R+37992704559552902494) = 24315330918113857602*R+18996352279776451247 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (24315330918113857602*R+18996352279776451247) = 36472996377170786403*R+28494528419664676871 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 57 mod 88, w ≡ 25 mod 32): `B = 3*2^(57+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 13835058055282163712*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(57+88*j)*w := by
  have pw : 2^(57+88*j) = 144115188075855872*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 13835058055282163712*P*w = 13835058055282163712*(P*w) := by ring
  have e2 : 144115188075855872*P*w = 144115188075855872*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(144115188075855872*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 25) :
    shortcutStep^[67+88*j] (caller j w) = shortcutStep^[67+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+25 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 25 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+5)*(192*w)-55 := by
    unfold caller
    rw [show 13835058055282163712*2048^(8*j)*w = 13835058055282163712*(2048^(8*j)*w) by ring,
      show 2048^(8*j+5)*(192*w) = 6917529027641081856*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[67+88*j] (caller j w) = 36472996377170786403*R+28494528419664676871 := by
    rw [show 67+88*j = 11+(11*(8*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+5)*(192*w) = 9606056659007943744*(2187^(8*j)*w) by ring, hR,
      show 9606056659007943744*(32*R+25)-55 = 307393813088254199808*R+240151416475198593545 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(237494511599616*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 13835058055282163712*2048^(8*j)*w = 13835058055282163712*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[67+88*j] (9*caller j w-1) = 36472996377170786403*R+28494528419664676871 := by
    have pm : 1 ≤ 237494511599616*(2048^(8*j)*w) := by omega
    rw [show 67+88*j = 15+(11*(8*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(237494511599616*(2048^(8*j)*w)) = 2048^(8*j+3)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+3)*(544195584*w) = 5692478020152855552*(2187^(8*j)*w) by ring, hR,
      show 5692478020152855552*(32*R+25)-37 = 182159296644891377664*R+142311950503821388763 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 25 ∧ 3*h+2 = 2^(57+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (67+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (67+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C57_25


end CollatzConjecture.Row314DriftZeroCellsB1
