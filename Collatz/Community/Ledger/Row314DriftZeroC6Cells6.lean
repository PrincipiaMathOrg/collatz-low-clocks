import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 6/12: [(58, 15), (69, 13), (80, 7), (91, 53)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells6
open Function


namespace C58_15

private theorem btail (R : ℕ) :
    shortcutStep^[13] (1229575252353016799232*R+288181699770238312265) = 109418989131512359209*R+25645075577698209185 := by
  have h1 : shortcutStep (1229575252353016799232*R+288181699770238312265) = 1844362878529525198848*R+432272549655357468398 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1844362878529525198848*R+432272549655357468398) = 922181439264762599424*R+216136274827678734199 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (922181439264762599424*R+216136274827678734199) = 1383272158897143899136*R+324204412241518101299 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1383272158897143899136*R+324204412241518101299) = 2074908238345715848704*R+486306618362277151949 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (2074908238345715848704*R+486306618362277151949) = 3112362357518573773056*R+729459927543415727924 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (3112362357518573773056*R+729459927543415727924) = 1556181178759286886528*R+364729963771707863962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1556181178759286886528*R+364729963771707863962) = 778090589379643443264*R+182364981885853931981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (778090589379643443264*R+182364981885853931981) = 1167135884069465164896*R+273547472828780897972 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1167135884069465164896*R+273547472828780897972) = 583567942034732582448*R+136773736414390448986 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (583567942034732582448*R+136773736414390448986) = 291783971017366291224*R+68386868207195224493 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (291783971017366291224*R+68386868207195224493) = 437675956526049436836*R+102580302310792836740 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (437675956526049436836*R+102580302310792836740) = 218837978263024718418*R+51290151155396418370 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (218837978263024718418*R+51290151155396418370) = 109418989131512359209*R+25645075577698209185 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (778090589379643443264*R+182364981885853931978) = 109418989131512359209*R+25645075577698209185 := by
  have h1 : shortcutStep (778090589379643443264*R+182364981885853931978) = 389045294689821721632*R+91182490942926965989 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (389045294689821721632*R+91182490942926965989) = 583567942034732582448*R+136773736414390448984 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (583567942034732582448*R+136773736414390448984) = 291783971017366291224*R+68386868207195224492 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (291783971017366291224*R+68386868207195224492) = 145891985508683145612*R+34193434103597612246 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (145891985508683145612*R+34193434103597612246) = 72945992754341572806*R+17096717051798806123 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (72945992754341572806*R+17096717051798806123) = 109418989131512359209*R+25645075577698209185 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 58 mod 176, w ≡ 15 mod 64). -/
def caller (j w : ℕ) : ℕ := 27670116110564327424*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(58+176*j)*w := by
  have pw : 2^(58+176*j) = 288230376151711744*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 27670116110564327424*P*w = 27670116110564327424*(P*w) := by ring
  have e2 : 288230376151711744*P*w = 288230376151711744*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(288230376151711744*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 15) :
    shortcutStep^[69+176*j] (caller j w) = shortcutStep^[69+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+15 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 15 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+5)*(384*w)-55 := by
    unfold caller
    rw [show 27670116110564327424*2048^(16*j)*w = 27670116110564327424*(2048^(16*j)*w) by ring,
      show 2048^(16*j+5)*(384*w) = 13835058055282163712*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[69+176*j] (caller j w) = 109418989131512359209*R+25645075577698209185 := by
    rw [show 69+176*j = 13+(11*(16*j+5)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+5)*(384*w) = 19212113318015887488*(2187^(16*j)*w) by ring, hR,
      show 19212113318015887488*(64*R+15)-55 = 1229575252353016799232*R+288181699770238312265 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(474989023199232*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 27670116110564327424*2048^(16*j)*w = 27670116110564327424*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[69+176*j] (9*caller j w-1) = 109418989131512359209*R+25645075577698209185 := by
    have pm : 1 ≤ 474989023199232*(2048^(16*j)*w) := by omega
    rw [show 69+176*j = 6+(11*(16*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(474989023199232*(2048^(16*j)*w)) = 2048^(16*j+4)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+4)*(531441*w) = 12157665459056928801*(2187^(16*j)*w) by ring, hR,
      show 12157665459056928801*(64*R+15)-37 = 778090589379643443264*R+182364981885853931978 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 143 ∧ 3*h+2 = 2^(58+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (69+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (69+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C58_15


namespace C69_13

private theorem btail (R : ℕ) :
    shortcutStep^[13] (2689081076896047739920384*R+546219593744509697171273) = 239299329230617529590083*R+48607676249969185697981 := by
  have h1 : shortcutStep (2689081076896047739920384*R+546219593744509697171273) = 4033621615344071609880576*R+819329390616764545756910 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (4033621615344071609880576*R+819329390616764545756910) = 2016810807672035804940288*R+409664695308382272878455 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2016810807672035804940288*R+409664695308382272878455) = 3025216211508053707410432*R+614497042962573409317683 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3025216211508053707410432*R+614497042962573409317683) = 4537824317262080561115648*R+921745564443860113976525 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (4537824317262080561115648*R+921745564443860113976525) = 6806736475893120841673472*R+1382618346665790170964788 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (6806736475893120841673472*R+1382618346665790170964788) = 3403368237946560420836736*R+691309173332895085482394 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3403368237946560420836736*R+691309173332895085482394) = 1701684118973280210418368*R+345654586666447542741197 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1701684118973280210418368*R+345654586666447542741197) = 2552526178459920315627552*R+518481879999671314111796 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (2552526178459920315627552*R+518481879999671314111796) = 1276263089229960157813776*R+259240939999835657055898 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1276263089229960157813776*R+259240939999835657055898) = 638131544614980078906888*R+129620469999917828527949 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (638131544614980078906888*R+129620469999917828527949) = 957197316922470118360332*R+194430704999876742791924 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (957197316922470118360332*R+194430704999876742791924) = 478598658461235059180166*R+97215352499938371395962 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (478598658461235059180166*R+97215352499938371395962) = 239299329230617529590083*R+48607676249969185697981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (1701684118973280210418368*R+345654586666447542741194) = 239299329230617529590083*R+48607676249969185697981 := by
  have h1 : shortcutStep (1701684118973280210418368*R+345654586666447542741194) = 850842059486640105209184*R+172827293333223771370597 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (850842059486640105209184*R+172827293333223771370597) = 1276263089229960157813776*R+259240939999835657055896 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1276263089229960157813776*R+259240939999835657055896) = 638131544614980078906888*R+129620469999917828527948 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (638131544614980078906888*R+129620469999917828527948) = 319065772307490039453444*R+64810234999958914263974 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (319065772307490039453444*R+64810234999958914263974) = 159532886153745019726722*R+32405117499979457131987 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (159532886153745019726722*R+32405117499979457131987) = 239299329230617529590083*R+48607676249969185697981 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 69 mod 176, w ≡ 13 mod 64). -/
def caller (j w : ℕ) : ℕ := 56668397794435742564352*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(69+176*j)*w := by
  have pw : 2^(69+176*j) = 590295810358705651712*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 56668397794435742564352*P*w = 56668397794435742564352*(P*w) := by ring
  have e2 : 590295810358705651712*P*w = 590295810358705651712*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(590295810358705651712*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 13) :
    shortcutStep^[80+176*j] (caller j w) = shortcutStep^[80+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+13 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 13 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+6)*(384*w)-55 := by
    unfold caller
    rw [show 56668397794435742564352*2048^(16*j)*w = 56668397794435742564352*(2048^(16*j)*w) by ring,
      show 2048^(16*j+6)*(384*w) = 28334198897217871282176*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[80+176*j] (caller j w) = 239299329230617529590083*R+48607676249969185697981 := by
    rw [show 80+176*j = 13+(11*(16*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+6)*(384*w) = 42016891826500745936256*(2187^(16*j)*w) by ring, hR,
      show 42016891826500745936256*(64*R+13)-55 = 2689081076896047739920384*R+546219593744509697171273 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(972777519512027136*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 56668397794435742564352*2048^(16*j)*w = 56668397794435742564352*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[80+176*j] (9*caller j w-1) = 239299329230617529590083*R+48607676249969185697981 := by
    have pm : 1 ≤ 972777519512027136*(2048^(16*j)*w) := by omega
    rw [show 80+176*j = 6+(11*(16*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(972777519512027136*(2048^(16*j)*w)) = 2048^(16*j+5)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+5)*(531441*w) = 26588814358957503287787*(2187^(16*j)*w) by ring, hR,
      show 26588814358957503287787*(64*R+13)-37 = 1701684118973280210418368*R+345654586666447542741194 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 13 ∧ 3*h+2 = 2^(69+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (80+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (80+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C69_13


namespace C80_7

private theorem btail (R : ℕ) :
    shortcutStep^[13] (5881020315171656407205879808*R+643236596971899919538143049) = 523347633027360537213511521*R+57241147362367558757727818 := by
  have h1 : shortcutStep (5881020315171656407205879808*R+643236596971899919538143049) = 8821530472757484610808819712*R+964854895457849879307214574 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (8821530472757484610808819712*R+964854895457849879307214574) = 4410765236378742305404409856*R+482427447728924939653607287 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4410765236378742305404409856*R+482427447728924939653607287) = 6616147854568113458106614784*R+723641171593387409480410931 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (6616147854568113458106614784*R+723641171593387409480410931) = 9924221781852170187159922176*R+1085461757390081114220616397 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (9924221781852170187159922176*R+1085461757390081114220616397) = 14886332672778255280739883264*R+1628192636085121671330924596 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (14886332672778255280739883264*R+1628192636085121671330924596) = 7443166336389127640369941632*R+814096318042560835665462298 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7443166336389127640369941632*R+814096318042560835665462298) = 3721583168194563820184970816*R+407048159021280417832731149 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3721583168194563820184970816*R+407048159021280417832731149) = 5582374752291845730277456224*R+610572238531920626749096724 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (5582374752291845730277456224*R+610572238531920626749096724) = 2791187376145922865138728112*R+305286119265960313374548362 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2791187376145922865138728112*R+305286119265960313374548362) = 1395593688072961432569364056*R+152643059632980156687274181 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1395593688072961432569364056*R+152643059632980156687274181) = 2093390532109442148854046084*R+228964589449470235030911272 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (2093390532109442148854046084*R+228964589449470235030911272) = 1046695266054721074427023042*R+114482294724735117515455636 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (1046695266054721074427023042*R+114482294724735117515455636) = 523347633027360537213511521*R+57241147362367558757727818 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (3721583168194563820184970816*R+407048159021280417832731146) = 523347633027360537213511521*R+57241147362367558757727818 := by
  have h1 : shortcutStep (3721583168194563820184970816*R+407048159021280417832731146) = 1860791584097281910092485408*R+203524079510640208916365573 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1860791584097281910092485408*R+203524079510640208916365573) = 2791187376145922865138728112*R+305286119265960313374548360 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2791187376145922865138728112*R+305286119265960313374548360) = 1395593688072961432569364056*R+152643059632980156687274180 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1395593688072961432569364056*R+152643059632980156687274180) = 697796844036480716284682028*R+76321529816490078343637090 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (697796844036480716284682028*R+76321529816490078343637090) = 348898422018240358142341014*R+38160764908245039171818545 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (348898422018240358142341014*R+38160764908245039171818545) = 523347633027360537213511521*R+57241147362367558757727818 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 80 mod 176, w ≡ 7 mod 64). -/
def caller (j w : ℕ) : ℕ := 116056878683004400771792896*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(80+176*j)*w := by
  have pw : 2^(80+176*j) = 1208925819614629174706176*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 116056878683004400771792896*P*w = 116056878683004400771792896*(P*w) := by ring
  have e2 : 1208925819614629174706176*P*w = 1208925819614629174706176*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1208925819614629174706176*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 7) :
    shortcutStep^[91+176*j] (caller j w) = shortcutStep^[91+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+7 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 7 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+7)*(384*w)-55 := by
    unfold caller
    rw [show 116056878683004400771792896*2048^(16*j)*w = 116056878683004400771792896*(2048^(16*j)*w) by ring,
      show 2048^(16*j+7)*(384*w) = 58028439341502200385896448*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[91+176*j] (caller j w) = 523347633027360537213511521*R+57241147362367558757727818 := by
    rw [show 91+176*j = 13+(11*(16*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+7)*(384*w) = 91890942424557131362591872*(2187^(16*j)*w) by ring, hR,
      show 91890942424557131362591872*(64*R+7)-55 = 5881020315171656407205879808*R+643236596971899919538143049 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1992248359960631574528*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 116056878683004400771792896*2048^(16*j)*w = 116056878683004400771792896*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[91+176*j] (9*caller j w-1) = 523347633027360537213511521*R+57241147362367558757727818 := by
    have pm : 1 ≤ 1992248359960631574528*(2048^(16*j)*w) := by omega
    rw [show 91+176*j = 6+(11*(16*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1992248359960631574528*(2048^(16*j)*w)) = 2048^(16*j+6)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+6)*(531441*w) = 58149737003040059690390169*(2187^(16*j)*w) by ring, hR,
      show 58149737003040059690390169*(64*R+7)-37 = 3721583168194563820184970816*R+407048159021280417832731146 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 71 ∧ 3*h+2 = 2^(80+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (91+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (91+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C80_7


namespace C91_53

private theorem btail (R : ℕ) :
    shortcutStep^[13] (12861791429280412562559259140096*R+10651171027372841653369386475337) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
  have h1 : shortcutStep (12861791429280412562559259140096*R+10651171027372841653369386475337) = 19292687143920618843838888710144*R+15976756541059262480054079713006 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (19292687143920618843838888710144*R+15976756541059262480054079713006) = 9646343571960309421919444355072*R+7988378270529631240027039856503 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (9646343571960309421919444355072*R+7988378270529631240027039856503) = 14469515357940464132879166532608*R+11982567405794446860040559784755 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (14469515357940464132879166532608*R+11982567405794446860040559784755) = 21704273036910696199318749798912*R+17973851108691670290060839677133 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (21704273036910696199318749798912*R+17973851108691670290060839677133) = 32556409555366044298978124698368*R+26960776663037505435091259515700 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (32556409555366044298978124698368*R+26960776663037505435091259515700) = 16278204777683022149489062349184*R+13480388331518752717545629757850 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (16278204777683022149489062349184*R+13480388331518752717545629757850) = 8139102388841511074744531174592*R+6740194165759376358772814878925 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (8139102388841511074744531174592*R+6740194165759376358772814878925) = 12208653583262266612116796761888*R+10110291248639064538159222318388 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (12208653583262266612116796761888*R+10110291248639064538159222318388) = 6104326791631133306058398380944*R+5055145624319532269079611159194 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (6104326791631133306058398380944*R+5055145624319532269079611159194) = 3052163395815566653029199190472*R+2527572812159766134539805579597 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (3052163395815566653029199190472*R+2527572812159766134539805579597) = 4578245093723349979543798785708*R+3791359218239649201809708369396 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (4578245093723349979543798785708*R+3791359218239649201809708369396) = 2289122546861674989771899392854*R+1895679609119824600904854184698 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (2289122546861674989771899392854*R+1895679609119824600904854184698) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem ytail (R : ℕ) :
    shortcutStep^[6] (8139102388841511074744531174592*R+6740194165759376358772814878922) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
  have h1 : shortcutStep (8139102388841511074744531174592*R+6740194165759376358772814878922) = 4069551194420755537372265587296*R+3370097082879688179386407439461 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (4069551194420755537372265587296*R+3370097082879688179386407439461) = 6104326791631133306058398380944*R+5055145624319532269079611159192 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (6104326791631133306058398380944*R+5055145624319532269079611159192) = 3052163395815566653029199190472*R+2527572812159766134539805579596 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3052163395815566653029199190472*R+2527572812159766134539805579596) = 1526081697907783326514599595236*R+1263786406079883067269902789798 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1526081697907783326514599595236*R+1263786406079883067269902789798) = 763040848953891663257299797618*R+631893203039941533634951394899 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (763040848953891663257299797618*R+631893203039941533634951394899) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6]

/-- The caller on cell (L ≡ 91 mod 176, w ≡ 53 mod 64). -/
def caller (j w : ℕ) : ℕ := 237684487542793012780631851008*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(91+176*j)*w := by
  have pw : 2^(91+176*j) = 2475880078570760549798248448*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 237684487542793012780631851008*P*w = 237684487542793012780631851008*(P*w) := by ring
  have e2 : 2475880078570760549798248448*P*w = 2475880078570760549798248448*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2475880078570760549798248448*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 53) :
    shortcutStep^[102+176*j] (caller j w) = shortcutStep^[102+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+53 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 53 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+8)*(384*w)-55 := by
    unfold caller
    rw [show 237684487542793012780631851008*2048^(16*j)*w = 237684487542793012780631851008*(2048^(16*j)*w) by ring,
      show 2048^(16*j+8)*(384*w) = 118842243771396506390315925504*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[102+176*j] (caller j w) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
    rw [show 102+176*j = 13+(11*(16*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+8)*(384*w) = 200965491082506446289988424064*(2187^(16*j)*w) by ring, hR,
      show 200965491082506446289988424064*(64*R+53)-55 = 12861791429280412562559259140096*R+10651171027372841653369386475337 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(4080124641199373464633344*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 237684487542793012780631851008*2048^(16*j)*w = 237684487542793012780631851008*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[102+176*j] (9*caller j w-1) = 1144561273430837494885949696427*R+947839804559912300452427092349 := by
    have pm : 1 ≤ 4080124641199373464633344*(2048^(16*j)*w) := by omega
    rw [show 102+176*j = 6+(11*(16*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(4080124641199373464633344*(2048^(16*j)*w)) = 2048^(16*j+7)*(531441*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+7)*(531441*w) = 127173474825648610542883299603*(2187^(16*j)*w) by ring, hR,
      show 127173474825648610542883299603*(64*R+53)-37 = 8139102388841511074744531174592*R+6740194165759376358772814878922 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 181 ∧ 3*h+2 = 2^(91+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (102+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (102+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C91_53


end CollatzConjecture.Row314DriftZeroC6Cells6
