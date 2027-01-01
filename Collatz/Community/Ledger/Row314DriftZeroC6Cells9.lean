import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 9/12: [(15, 45), (26, 39), (37, 21), (48, 31)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells9
open Function


namespace C15_45

private theorem btail (R : ℕ) :
    shortcutStep^[14] (107495424*R+75582665) = 4782969*R+3363023 := by
  have h1 : shortcutStep (107495424*R+75582665) = 161243136*R+113373998 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (161243136*R+113373998) = 80621568*R+56686999 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (80621568*R+56686999) = 120932352*R+85030499 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (120932352*R+85030499) = 181398528*R+127545749 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (181398528*R+127545749) = 272097792*R+191318624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (272097792*R+191318624) = 136048896*R+95659312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (136048896*R+95659312) = 68024448*R+47829656 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (68024448*R+47829656) = 34012224*R+23914828 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (34012224*R+23914828) = 17006112*R+11957414 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (17006112*R+11957414) = 8503056*R+5978707 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (8503056*R+5978707) = 12754584*R+8968061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (12754584*R+8968061) = 19131876*R+13452092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (19131876*R+13452092) = 9565938*R+6726046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (9565938*R+6726046) = 4782969*R+3363023 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (68024448*R+47829653) = 4782969*R+3363023 := by
  have h1 : shortcutStep (68024448*R+47829653) = 102036672*R+71744480 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (102036672*R+71744480) = 51018336*R+35872240 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (51018336*R+35872240) = 25509168*R+17936120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (25509168*R+17936120) = 12754584*R+8968060 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (12754584*R+8968060) = 6377292*R+4484030 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6377292*R+4484030) = 3188646*R+2242015 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3188646*R+2242015) = 4782969*R+3363023 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 15 mod 176, w ≡ 45 mod 64). -/
def caller (j w : ℕ) : ℕ := 3145728*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(15+176*j)*w := by
  have pw : 2^(15+176*j) = 32768*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3145728*P*w = 3145728*(P*w) := by ring
  have e2 : 32768*P*w = 32768*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(32768*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 45) :
    shortcutStep^[26+176*j] (caller j w) = shortcutStep^[26+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+45 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 45 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+1)*(768*w)-55 := by
    unfold caller
    rw [show 3145728*2048^(16*j)*w = 3145728*(2048^(16*j)*w) by ring,
      show 2048^(16*j+1)*(768*w) = 1572864*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[26+176*j] (caller j w) = 4782969*R+3363023 := by
    rw [show 26+176*j = 14+(11*(16*j+1)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+1)*(768*w) = 1679616*(2187^(16*j)*w) by ring, hR,
      show 1679616*(64*R+45)-55 = 107495424*R+75582665 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(54*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 3145728*2048^(16*j)*w = 3145728*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[26+176*j] (9*caller j w-1) = 4782969*R+3363023 := by
    have pm : 1 ≤ 54*(2048^(16*j)*w) := by omega
    rw [show 26+176*j = 7+(11*(16*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(54*(2048^(16*j)*w)) = 2048^(16*j+0)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+0)*(1062882*w) = 1062882*(2187^(16*j)*w) by ring, hR,
      show 1062882*(64*R+45)-37 = 68024448*R+47829653 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 109 ∧ 3*h+2 = 2^(15+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (26+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (26+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C15_45


namespace C26_39

private theorem btail (R : ℕ) :
    shortcutStep^[14] (235092492288*R+143259487433) = 10460353203*R+6374277731 := by
  have h1 : shortcutStep (235092492288*R+143259487433) = 352638738432*R+214889231150 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (352638738432*R+214889231150) = 176319369216*R+107444615575 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (176319369216*R+107444615575) = 264479053824*R+161166923363 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (264479053824*R+161166923363) = 396718580736*R+241750385045 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (396718580736*R+241750385045) = 595077871104*R+362625577568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (595077871104*R+362625577568) = 297538935552*R+181312788784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (297538935552*R+181312788784) = 148769467776*R+90656394392 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (148769467776*R+90656394392) = 74384733888*R+45328197196 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (74384733888*R+45328197196) = 37192366944*R+22664098598 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (37192366944*R+22664098598) = 18596183472*R+11332049299 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (18596183472*R+11332049299) = 27894275208*R+16998073949 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (27894275208*R+16998073949) = 41841412812*R+25497110924 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (41841412812*R+25497110924) = 20920706406*R+12748555462 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (20920706406*R+12748555462) = 10460353203*R+6374277731 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (148769467776*R+90656394389) = 10460353203*R+6374277731 := by
  have h1 : shortcutStep (148769467776*R+90656394389) = 223154201664*R+135984591584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (223154201664*R+135984591584) = 111577100832*R+67992295792 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (111577100832*R+67992295792) = 55788550416*R+33996147896 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (55788550416*R+33996147896) = 27894275208*R+16998073948 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (27894275208*R+16998073948) = 13947137604*R+8499036974 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (13947137604*R+8499036974) = 6973568802*R+4249518487 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (6973568802*R+4249518487) = 10460353203*R+6374277731 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 26 mod 176, w ≡ 39 mod 64). -/
def caller (j w : ℕ) : ℕ := 6442450944*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(26+176*j)*w := by
  have pw : 2^(26+176*j) = 67108864*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 6442450944*P*w = 6442450944*(P*w) := by ring
  have e2 : 67108864*P*w = 67108864*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(67108864*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 39) :
    shortcutStep^[37+176*j] (caller j w) = shortcutStep^[37+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+39 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 39 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+2)*(768*w)-55 := by
    unfold caller
    rw [show 6442450944*2048^(16*j)*w = 6442450944*(2048^(16*j)*w) by ring,
      show 2048^(16*j+2)*(768*w) = 3221225472*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[37+176*j] (caller j w) = 10460353203*R+6374277731 := by
    rw [show 37+176*j = 14+(11*(16*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+2)*(768*w) = 3673320192*(2187^(16*j)*w) by ring, hR,
      show 3673320192*(64*R+39)-55 = 235092492288*R+143259487433 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(110592*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 6442450944*2048^(16*j)*w = 6442450944*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[37+176*j] (9*caller j w-1) = 10460353203*R+6374277731 := by
    have pm : 1 ≤ 110592*(2048^(16*j)*w) := by omega
    rw [show 37+176*j = 7+(11*(16*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(110592*(2048^(16*j)*w)) = 2048^(16*j+1)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+1)*(1062882*w) = 2324522934*(2187^(16*j)*w) by ring, hR,
      show 2324522934*(64*R+39)-37 = 148769467776*R+90656394389 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 167 ∧ 3*h+2 = 2^(26+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (37+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (37+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C26_39


namespace C37_21

private theorem btail (R : ℕ) :
    shortcutStep^[14] (514147280633856*R+168704576457929) = 22876792454961*R+7506447524282 := by
  have h1 : shortcutStep (514147280633856*R+168704576457929) = 771220920950784*R+253056864686894 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (771220920950784*R+253056864686894) = 385610460475392*R+126528432343447 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (385610460475392*R+126528432343447) = 578415690713088*R+189792648515171 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (578415690713088*R+189792648515171) = 867623536069632*R+284688972772757 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (867623536069632*R+284688972772757) = 1301435304104448*R+427033459159136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1301435304104448*R+427033459159136) = 650717652052224*R+213516729579568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (650717652052224*R+213516729579568) = 325358826026112*R+106758364789784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (325358826026112*R+106758364789784) = 162679413013056*R+53379182394892 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (162679413013056*R+53379182394892) = 81339706506528*R+26689591197446 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (81339706506528*R+26689591197446) = 40669853253264*R+13344795598723 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (40669853253264*R+13344795598723) = 61004779879896*R+20017193398085 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (61004779879896*R+20017193398085) = 91507169819844*R+30025790097128 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (91507169819844*R+30025790097128) = 45753584909922*R+15012895048564 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (45753584909922*R+15012895048564) = 22876792454961*R+7506447524282 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (325358826026112*R+106758364789781) = 22876792454961*R+7506447524282 := by
  have h1 : shortcutStep (325358826026112*R+106758364789781) = 488038239039168*R+160137547184672 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (488038239039168*R+160137547184672) = 244019119519584*R+80068773592336 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (244019119519584*R+80068773592336) = 122009559759792*R+40034386796168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (122009559759792*R+40034386796168) = 61004779879896*R+20017193398084 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (61004779879896*R+20017193398084) = 30502389939948*R+10008596699042 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (30502389939948*R+10008596699042) = 15251194969974*R+5004298349521 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (15251194969974*R+5004298349521) = 22876792454961*R+7506447524282 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 37 mod 176, w ≡ 21 mod 64). -/
def caller (j w : ℕ) : ℕ := 13194139533312*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(37+176*j)*w := by
  have pw : 2^(37+176*j) = 137438953472*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 13194139533312*P*w = 13194139533312*(P*w) := by ring
  have e2 : 137438953472*P*w = 137438953472*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(137438953472*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 21) :
    shortcutStep^[48+176*j] (caller j w) = shortcutStep^[48+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+21 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 21 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+3)*(768*w)-55 := by
    unfold caller
    rw [show 13194139533312*2048^(16*j)*w = 13194139533312*(2048^(16*j)*w) by ring,
      show 2048^(16*j+3)*(768*w) = 6597069766656*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[48+176*j] (caller j w) = 22876792454961*R+7506447524282 := by
    rw [show 48+176*j = 14+(11*(16*j+3)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+3)*(768*w) = 8033551259904*(2187^(16*j)*w) by ring, hR,
      show 8033551259904*(64*R+21)-55 = 514147280633856*R+168704576457929 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(226492416*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 13194139533312*2048^(16*j)*w = 13194139533312*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[48+176*j] (9*caller j w-1) = 22876792454961*R+7506447524282 := by
    have pm : 1 ≤ 226492416*(2048^(16*j)*w) := by omega
    rw [show 48+176*j = 7+(11*(16*j+2)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(226492416*(2048^(16*j)*w)) = 2048^(16*j+2)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+2)*(1062882*w) = 5083731656658*(2187^(16*j)*w) by ring, hR,
      show 5083731656658*(64*R+21)-37 = 325358826026112*R+106758364789781 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 85 ∧ 3*h+2 = 2^(37+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (48+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (48+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C37_21


namespace C48_31

private theorem btail (R : ℕ) :
    shortcutStep^[14] (1124440102746243072*R+544650674767711433) = 50031545098999707*R+24234029657327981 := by
  have h1 : shortcutStep (1124440102746243072*R+544650674767711433) = 1686660154119364608*R+816976012151567150 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1686660154119364608*R+816976012151567150) = 843330077059682304*R+408488006075783575 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (843330077059682304*R+408488006075783575) = 1264995115589523456*R+612732009113675363 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1264995115589523456*R+612732009113675363) = 1897492673384285184*R+919098013670513045 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1897492673384285184*R+919098013670513045) = 2846239010076427776*R+1378647020505769568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2846239010076427776*R+1378647020505769568) = 1423119505038213888*R+689323510252884784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1423119505038213888*R+689323510252884784) = 711559752519106944*R+344661755126442392 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (711559752519106944*R+344661755126442392) = 355779876259553472*R+172330877563221196 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (355779876259553472*R+172330877563221196) = 177889938129776736*R+86165438781610598 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (177889938129776736*R+86165438781610598) = 88944969064888368*R+43082719390805299 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (88944969064888368*R+43082719390805299) = 133417453597332552*R+64624079086207949 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (133417453597332552*R+64624079086207949) = 200126180395998828*R+96936118629311924 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (200126180395998828*R+96936118629311924) = 100063090197999414*R+48468059314655962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (100063090197999414*R+48468059314655962) = 50031545098999707*R+24234029657327981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (711559752519106944*R+344661755126442389) = 50031545098999707*R+24234029657327981 := by
  have h1 : shortcutStep (711559752519106944*R+344661755126442389) = 1067339628778660416*R+516992632689663584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1067339628778660416*R+516992632689663584) = 533669814389330208*R+258496316344831792 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (533669814389330208*R+258496316344831792) = 266834907194665104*R+129248158172415896 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (266834907194665104*R+129248158172415896) = 133417453597332552*R+64624079086207948 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (133417453597332552*R+64624079086207948) = 66708726798666276*R+32312039543103974 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (66708726798666276*R+32312039543103974) = 33354363399333138*R+16156019771551987 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (33354363399333138*R+16156019771551987) = 50031545098999707*R+24234029657327981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 48 mod 176, w ≡ 31 mod 64). -/
def caller (j w : ℕ) : ℕ := 27021597764222976*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(48+176*j)*w := by
  have pw : 2^(48+176*j) = 281474976710656*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 27021597764222976*P*w = 27021597764222976*(P*w) := by ring
  have e2 : 281474976710656*P*w = 281474976710656*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(281474976710656*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 31) :
    shortcutStep^[59+176*j] (caller j w) = shortcutStep^[59+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+31 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 31 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+4)*(768*w)-55 := by
    unfold caller
    rw [show 27021597764222976*2048^(16*j)*w = 27021597764222976*(2048^(16*j)*w) by ring,
      show 2048^(16*j+4)*(768*w) = 13510798882111488*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[59+176*j] (caller j w) = 50031545098999707*R+24234029657327981 := by
    rw [show 59+176*j = 14+(11*(16*j+4)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+4)*(768*w) = 17569376605410048*(2187^(16*j)*w) by ring, hR,
      show 17569376605410048*(64*R+31)-55 = 1124440102746243072*R+544650674767711433 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(463856467968*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 27021597764222976*2048^(16*j)*w = 27021597764222976*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[59+176*j] (9*caller j w-1) = 50031545098999707*R+24234029657327981 := by
    have pm : 1 ≤ 463856467968*(2048^(16*j)*w) := by omega
    rw [show 59+176*j = 7+(11*(16*j+3)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(463856467968*(2048^(16*j)*w)) = 2048^(16*j+3)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+3)*(1062882*w) = 11118121133111046*(2187^(16*j)*w) by ring, hR,
      show 11118121133111046*(64*R+31)-37 = 711559752519106944*R+344661755126442389 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 95 ∧ 3*h+2 = 2^(48+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (59+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (59+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C48_31


end CollatzConjecture.Row314DriftZeroC6Cells9
