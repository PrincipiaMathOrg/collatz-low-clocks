import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 10/12: [(59, 61), (70, 23), (81, 37), (92, 15)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells10
open Function


namespace C59_61

private theorem btail (R : ℕ) :
    shortcutStep^[14] (2459150504706033598464*R+2343877824797938273481) = 109418989131512359209*R+104289974015972717369 := by
  have h1 : shortcutStep (2459150504706033598464*R+2343877824797938273481) = 3688725757059050397696*R+3515816737196907410222 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3688725757059050397696*R+3515816737196907410222) = 1844362878529525198848*R+1757908368598453705111 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1844362878529525198848*R+1757908368598453705111) = 2766544317794287798272*R+2636862552897680557667 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2766544317794287798272*R+2636862552897680557667) = 4149816476691431697408*R+3955293829346520836501 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (4149816476691431697408*R+3955293829346520836501) = 6224724715037147546112*R+5932940744019781254752 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6224724715037147546112*R+5932940744019781254752) = 3112362357518573773056*R+2966470372009890627376 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3112362357518573773056*R+2966470372009890627376) = 1556181178759286886528*R+1483235186004945313688 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1556181178759286886528*R+1483235186004945313688) = 778090589379643443264*R+741617593002472656844 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (778090589379643443264*R+741617593002472656844) = 389045294689821721632*R+370808796501236328422 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (389045294689821721632*R+370808796501236328422) = 194522647344910860816*R+185404398250618164211 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (194522647344910860816*R+185404398250618164211) = 291783971017366291224*R+278106597375927246317 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (291783971017366291224*R+278106597375927246317) = 437675956526049436836*R+417159896063890869476 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (437675956526049436836*R+417159896063890869476) = 218837978263024718418*R+208579948031945434738 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (218837978263024718418*R+208579948031945434738) = 109418989131512359209*R+104289974015972717369 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (1556181178759286886528*R+1483235186004945313685) = 109418989131512359209*R+104289974015972717369 := by
  have h1 : shortcutStep (1556181178759286886528*R+1483235186004945313685) = 2334271768138930329792*R+2224852779007417970528 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2334271768138930329792*R+2224852779007417970528) = 1167135884069465164896*R+1112426389503708985264 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1167135884069465164896*R+1112426389503708985264) = 583567942034732582448*R+556213194751854492632 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (583567942034732582448*R+556213194751854492632) = 291783971017366291224*R+278106597375927246316 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (291783971017366291224*R+278106597375927246316) = 145891985508683145612*R+139053298687963623158 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (145891985508683145612*R+139053298687963623158) = 72945992754341572806*R+69526649343981811579 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (72945992754341572806*R+69526649343981811579) = 109418989131512359209*R+104289974015972717369 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 59 mod 176, w ≡ 61 mod 64). -/
def caller (j w : ℕ) : ℕ := 55340232221128654848*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(59+176*j)*w := by
  have pw : 2^(59+176*j) = 576460752303423488*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 55340232221128654848*P*w = 55340232221128654848*(P*w) := by ring
  have e2 : 576460752303423488*P*w = 576460752303423488*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(576460752303423488*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 61) :
    shortcutStep^[70+176*j] (caller j w) = shortcutStep^[70+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+61 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 61 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+5)*(768*w)-55 := by
    unfold caller
    rw [show 55340232221128654848*2048^(16*j)*w = 55340232221128654848*(2048^(16*j)*w) by ring,
      show 2048^(16*j+5)*(768*w) = 27670116110564327424*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[70+176*j] (caller j w) = 109418989131512359209*R+104289974015972717369 := by
    rw [show 70+176*j = 14+(11*(16*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+5)*(768*w) = 38424226636031774976*(2187^(16*j)*w) by ring, hR,
      show 38424226636031774976*(64*R+61)-55 = 2459150504706033598464*R+2343877824797938273481 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(949978046398464*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 55340232221128654848*2048^(16*j)*w = 55340232221128654848*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[70+176*j] (9*caller j w-1) = 109418989131512359209*R+104289974015972717369 := by
    have pm : 1 ≤ 949978046398464*(2048^(16*j)*w) := by omega
    rw [show 70+176*j = 7+(11*(16*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(949978046398464*(2048^(16*j)*w)) = 2048^(16*j+4)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+4)*(1062882*w) = 24315330918113857602*(2187^(16*j)*w) by ring, hR,
      show 24315330918113857602*(64*R+61)-37 = 1556181178759286886528*R+1483235186004945313685 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 61 ∧ 3*h+2 = 2^(59+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (70+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (70+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C59_61


namespace C70_23

private theorem btail (R : ℕ) :
    shortcutStep^[14] (5378162153792095479840768*R+1932777024019034313067721) = 239299329230617529590083*R+85998196442253174696434 := by
  have h1 : shortcutStep (5378162153792095479840768*R+1932777024019034313067721) = 8067243230688143219761152*R+2899165536028551469601582 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (8067243230688143219761152*R+2899165536028551469601582) = 4033621615344071609880576*R+1449582768014275734800791 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4033621615344071609880576*R+1449582768014275734800791) = 6050432423016107414820864*R+2174374152021413602201187 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6050432423016107414820864*R+2174374152021413602201187) = 9075648634524161122231296*R+3261561228032120403301781 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (9075648634524161122231296*R+3261561228032120403301781) = 13613472951786241683346944*R+4892341842048180604952672 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (13613472951786241683346944*R+4892341842048180604952672) = 6806736475893120841673472*R+2446170921024090302476336 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (6806736475893120841673472*R+2446170921024090302476336) = 3403368237946560420836736*R+1223085460512045151238168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3403368237946560420836736*R+1223085460512045151238168) = 1701684118973280210418368*R+611542730256022575619084 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1701684118973280210418368*R+611542730256022575619084) = 850842059486640105209184*R+305771365128011287809542 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (850842059486640105209184*R+305771365128011287809542) = 425421029743320052604592*R+152885682564005643904771 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (425421029743320052604592*R+152885682564005643904771) = 638131544614980078906888*R+229328523846008465857157 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (638131544614980078906888*R+229328523846008465857157) = 957197316922470118360332*R+343992785769012698785736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (957197316922470118360332*R+343992785769012698785736) = 478598658461235059180166*R+171996392884506349392868 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (478598658461235059180166*R+171996392884506349392868) = 239299329230617529590083*R+85998196442253174696434 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (3403368237946560420836736*R+1223085460512045151238165) = 239299329230617529590083*R+85998196442253174696434 := by
  have h1 : shortcutStep (3403368237946560420836736*R+1223085460512045151238165) = 5105052356919840631255104*R+1834628190768067726857248 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (5105052356919840631255104*R+1834628190768067726857248) = 2552526178459920315627552*R+917314095384033863428624 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2552526178459920315627552*R+917314095384033863428624) = 1276263089229960157813776*R+458657047692016931714312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1276263089229960157813776*R+458657047692016931714312) = 638131544614980078906888*R+229328523846008465857156 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (638131544614980078906888*R+229328523846008465857156) = 319065772307490039453444*R+114664261923004232928578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (319065772307490039453444*R+114664261923004232928578) = 159532886153745019726722*R+57332130961502116464289 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (159532886153745019726722*R+57332130961502116464289) = 239299329230617529590083*R+85998196442253174696434 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 70 mod 176, w ≡ 23 mod 64). -/
def caller (j w : ℕ) : ℕ := 113336795588871485128704*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(70+176*j)*w := by
  have pw : 2^(70+176*j) = 1180591620717411303424*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 113336795588871485128704*P*w = 113336795588871485128704*(P*w) := by ring
  have e2 : 1180591620717411303424*P*w = 1180591620717411303424*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1180591620717411303424*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 23) :
    shortcutStep^[81+176*j] (caller j w) = shortcutStep^[81+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+23 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 23 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+6)*(768*w)-55 := by
    unfold caller
    rw [show 113336795588871485128704*2048^(16*j)*w = 113336795588871485128704*(2048^(16*j)*w) by ring,
      show 2048^(16*j+6)*(768*w) = 56668397794435742564352*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[81+176*j] (caller j w) = 239299329230617529590083*R+85998196442253174696434 := by
    rw [show 81+176*j = 14+(11*(16*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+6)*(768*w) = 84033783653001491872512*(2187^(16*j)*w) by ring, hR,
      show 84033783653001491872512*(64*R+23)-55 = 5378162153792095479840768*R+1932777024019034313067721 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1945555039024054272*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 113336795588871485128704*2048^(16*j)*w = 113336795588871485128704*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[81+176*j] (9*caller j w-1) = 239299329230617529590083*R+85998196442253174696434 := by
    have pm : 1 ≤ 1945555039024054272*(2048^(16*j)*w) := by omega
    rw [show 81+176*j = 7+(11*(16*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1945555039024054272*(2048^(16*j)*w)) = 2048^(16*j+5)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+5)*(1062882*w) = 53177628717915006575574*(2187^(16*j)*w) by ring, hR,
      show 53177628717915006575574*(64*R+23)-37 = 3403368237946560420836736*R+1223085460512045151238165 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 23 ∧ 3*h+2 = 2^(70+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (81+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (81+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C70_23


namespace C81_37

private theorem btail (R : ℕ) :
    shortcutStep^[14] (11762040630343312814411759616*R+6799929739417227720831798473) = 523347633027360537213511521*R+302560350343942810576561346 := by
  have h1 : shortcutStep (11762040630343312814411759616*R+6799929739417227720831798473) = 17643060945514969221617639424*R+10199894609125841581247697710 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (17643060945514969221617639424*R+10199894609125841581247697710) = 8821530472757484610808819712*R+5099947304562920790623848855 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (8821530472757484610808819712*R+5099947304562920790623848855) = 13232295709136226916213229568*R+7649920956844381185935773283 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (13232295709136226916213229568*R+7649920956844381185935773283) = 19848443563704340374319844352*R+11474881435266571778903659925 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (19848443563704340374319844352*R+11474881435266571778903659925) = 29772665345556510561479766528*R+17212322152899857668355489888 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (29772665345556510561479766528*R+17212322152899857668355489888) = 14886332672778255280739883264*R+8606161076449928834177744944 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (14886332672778255280739883264*R+8606161076449928834177744944) = 7443166336389127640369941632*R+4303080538224964417088872472 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (7443166336389127640369941632*R+4303080538224964417088872472) = 3721583168194563820184970816*R+2151540269112482208544436236 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3721583168194563820184970816*R+2151540269112482208544436236) = 1860791584097281910092485408*R+1075770134556241104272218118 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1860791584097281910092485408*R+1075770134556241104272218118) = 930395792048640955046242704*R+537885067278120552136109059 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (930395792048640955046242704*R+537885067278120552136109059) = 1395593688072961432569364056*R+806827600917180828204163589 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (1395593688072961432569364056*R+806827600917180828204163589) = 2093390532109442148854046084*R+1210241401375771242306245384 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (2093390532109442148854046084*R+1210241401375771242306245384) = 1046695266054721074427023042*R+605120700687885621153122692 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (1046695266054721074427023042*R+605120700687885621153122692) = 523347633027360537213511521*R+302560350343942810576561346 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (7443166336389127640369941632*R+4303080538224964417088872469) = 523347633027360537213511521*R+302560350343942810576561346 := by
  have h1 : shortcutStep (7443166336389127640369941632*R+4303080538224964417088872469) = 11164749504583691460554912448*R+6454620807337446625633308704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (11164749504583691460554912448*R+6454620807337446625633308704) = 5582374752291845730277456224*R+3227310403668723312816654352 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (5582374752291845730277456224*R+3227310403668723312816654352) = 2791187376145922865138728112*R+1613655201834361656408327176 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2791187376145922865138728112*R+1613655201834361656408327176) = 1395593688072961432569364056*R+806827600917180828204163588 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1395593688072961432569364056*R+806827600917180828204163588) = 697796844036480716284682028*R+403413800458590414102081794 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (697796844036480716284682028*R+403413800458590414102081794) = 348898422018240358142341014*R+201706900229295207051040897 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (348898422018240358142341014*R+201706900229295207051040897) = 523347633027360537213511521*R+302560350343942810576561346 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 81 mod 176, w ≡ 37 mod 64). -/
def caller (j w : ℕ) : ℕ := 232113757366008801543585792*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(81+176*j)*w := by
  have pw : 2^(81+176*j) = 2417851639229258349412352*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 232113757366008801543585792*P*w = 232113757366008801543585792*(P*w) := by ring
  have e2 : 2417851639229258349412352*P*w = 2417851639229258349412352*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2417851639229258349412352*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 37) :
    shortcutStep^[92+176*j] (caller j w) = shortcutStep^[92+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+37 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 37 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+7)*(768*w)-55 := by
    unfold caller
    rw [show 232113757366008801543585792*2048^(16*j)*w = 232113757366008801543585792*(2048^(16*j)*w) by ring,
      show 2048^(16*j+7)*(768*w) = 116056878683004400771792896*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[92+176*j] (caller j w) = 523347633027360537213511521*R+302560350343942810576561346 := by
    rw [show 92+176*j = 14+(11*(16*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+7)*(768*w) = 183781884849114262725183744*(2187^(16*j)*w) by ring, hR,
      show 183781884849114262725183744*(64*R+37)-55 = 11762040630343312814411759616*R+6799929739417227720831798473 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(3984496719921263149056*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 232113757366008801543585792*2048^(16*j)*w = 232113757366008801543585792*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[92+176*j] (9*caller j w-1) = 523347633027360537213511521*R+302560350343942810576561346 := by
    have pm : 1 ≤ 3984496719921263149056*(2048^(16*j)*w) := by omega
    rw [show 92+176*j = 7+(11*(16*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(3984496719921263149056*(2048^(16*j)*w)) = 2048^(16*j+6)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+6)*(1062882*w) = 116299474006080119380780338*(2187^(16*j)*w) by ring, hR,
      show 116299474006080119380780338*(64*R+37)-37 = 7443166336389127640369941632*R+4303080538224964417088872469 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 37 ∧ 3*h+2 = 2^(81+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (92+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (92+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C81_37


namespace C92_15

private theorem btail (R : ℕ) :
    shortcutStep^[14] (25723582858560825125118518280192*R+6028964732475193388699652721865) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
  have h1 : shortcutStep (25723582858560825125118518280192*R+6028964732475193388699652721865) = 38585374287841237687677777420288*R+9043447098712790083049479082798 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (38585374287841237687677777420288*R+9043447098712790083049479082798) = 19292687143920618843838888710144*R+4521723549356395041524739541399 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (19292687143920618843838888710144*R+4521723549356395041524739541399) = 28939030715880928265758333065216*R+6782585324034592562287109312099 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (28939030715880928265758333065216*R+6782585324034592562287109312099) = 43408546073821392398637499597824*R+10173877986051888843430663968149 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (43408546073821392398637499597824*R+10173877986051888843430663968149) = 65112819110732088597956249396736*R+15260816979077833265145995952224 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (65112819110732088597956249396736*R+15260816979077833265145995952224) = 32556409555366044298978124698368*R+7630408489538916632572997976112 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (32556409555366044298978124698368*R+7630408489538916632572997976112) = 16278204777683022149489062349184*R+3815204244769458316286498988056 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (16278204777683022149489062349184*R+3815204244769458316286498988056) = 8139102388841511074744531174592*R+1907602122384729158143249494028 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (8139102388841511074744531174592*R+1907602122384729158143249494028) = 4069551194420755537372265587296*R+953801061192364579071624747014 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (4069551194420755537372265587296*R+953801061192364579071624747014) = 2034775597210377768686132793648*R+476900530596182289535812373507 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (2034775597210377768686132793648*R+476900530596182289535812373507) = 3052163395815566653029199190472*R+715350795894273434303718560261 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (3052163395815566653029199190472*R+715350795894273434303718560261) = 4578245093723349979543798785708*R+1073026193841410151455577840392 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (4578245093723349979543798785708*R+1073026193841410151455577840392) = 2289122546861674989771899392854*R+536513096920705075727788920196 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (2289122546861674989771899392854*R+536513096920705075727788920196) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem ytail (R : ℕ) :
    shortcutStep^[7] (16278204777683022149489062349184*R+3815204244769458316286498988053) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
  have h1 : shortcutStep (16278204777683022149489062349184*R+3815204244769458316286498988053) = 24417307166524533224233593523776*R+5722806367154187474429748482080 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (24417307166524533224233593523776*R+5722806367154187474429748482080) = 12208653583262266612116796761888*R+2861403183577093737214874241040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (12208653583262266612116796761888*R+2861403183577093737214874241040) = 6104326791631133306058398380944*R+1430701591788546868607437120520 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6104326791631133306058398380944*R+1430701591788546868607437120520) = 3052163395815566653029199190472*R+715350795894273434303718560260 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3052163395815566653029199190472*R+715350795894273434303718560260) = 1526081697907783326514599595236*R+357675397947136717151859280130 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1526081697907783326514599595236*R+357675397947136717151859280130) = 763040848953891663257299797618*R+178837698973568358575929640065 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (763040848953891663257299797618*R+178837698973568358575929640065) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

/-- The caller on cell (L ≡ 92 mod 176, w ≡ 15 mod 64). -/
def caller (j w : ℕ) : ℕ := 475368975085586025561263702016*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(92+176*j)*w := by
  have pw : 2^(92+176*j) = 4951760157141521099596496896*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 475368975085586025561263702016*P*w = 475368975085586025561263702016*(P*w) := by ring
  have e2 : 4951760157141521099596496896*P*w = 4951760157141521099596496896*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(4951760157141521099596496896*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 15) :
    shortcutStep^[103+176*j] (caller j w) = shortcutStep^[103+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+15 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 15 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+8)*(768*w)-55 := by
    unfold caller
    rw [show 475368975085586025561263702016*2048^(16*j)*w = 475368975085586025561263702016*(2048^(16*j)*w) by ring,
      show 2048^(16*j+8)*(768*w) = 237684487542793012780631851008*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[103+176*j] (caller j w) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
    rw [show 103+176*j = 14+(11*(16*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+8)*(768*w) = 401930982165012892579976848128*(2187^(16*j)*w) by ring, hR,
      show 401930982165012892579976848128*(64*R+15)-55 = 25723582858560825125118518280192*R+6028964732475193388699652721865 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(8160249282398746929266688*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 475368975085586025561263702016*2048^(16*j)*w = 475368975085586025561263702016*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[103+176*j] (9*caller j w-1) = 1144561273430837494885949696427*R+268256548460352537863894460098 := by
    have pm : 1 ≤ 8160249282398746929266688*(2048^(16*j)*w) := by omega
    rw [show 103+176*j = 7+(11*(16*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(8160249282398746929266688*(2048^(16*j)*w)) = 2048^(16*j+7)*(1062882*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+7)*(1062882*w) = 254346949651297221085766599206*(2187^(16*j)*w) by ring, hR,
      show 254346949651297221085766599206*(64*R+15)-37 = 16278204777683022149489062349184*R+3815204244769458316286498988053 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 143 ∧ 3*h+2 = 2^(92+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (103+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (103+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C92_15


end CollatzConjecture.Row314DriftZeroC6Cells10
