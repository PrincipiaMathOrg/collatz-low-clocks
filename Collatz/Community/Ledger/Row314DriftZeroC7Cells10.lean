import Collatz.Community.Ledger.Row314DriftZeroLaps

set_option exponentiation.threshold 1024

/-! c=7 sibling drift-zero fusion cells (L mod 352, w mod 128), part 10/16: [(63, 115), (74, 57), (85, 75), (96, 65)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+12] B = shortcutStep^[L+12] (9B-1)`.
Template: Row314DriftZeroC6Cells1..12. -/

namespace CollatzConjecture.Row314DriftZeroC7Cells10
open Function


namespace C63_115

private theorem btail (R : ℕ) :
    shortcutStep^[8] (84033783653001491872512*R+75499102500743527854155) = 8862938119652501095929*R+7962795966875293953368 := by
  have h1 : shortcutStep (84033783653001491872512*R+75499102500743527854155) = 126050675479502237808768*R+113248653751115291781233 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (126050675479502237808768*R+113248653751115291781233) = 189076013219253356713152*R+169872980626672937671850 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (189076013219253356713152*R+169872980626672937671850) = 94538006609626678356576*R+84936490313336468835925 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (94538006609626678356576*R+84936490313336468835925) = 141807009914440017534864*R+127404735470004703253888 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (141807009914440017534864*R+127404735470004703253888) = 70903504957220008767432*R+63702367735002351626944 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (70903504957220008767432*R+63702367735002351626944) = 35451752478610004383716*R+31851183867501175813472 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (35451752478610004383716*R+31851183867501175813472) = 17725876239305002191858*R+15925591933750587906736 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (17725876239305002191858*R+15925591933750587906736) = 8862938119652501095929*R+7962795966875293953368 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (49797797720297180368896*R+44740208889329497987643) = 8862938119652501095929*R+7962795966875293953368 := by
  have h1 : shortcutStep (49797797720297180368896*R+44740208889329497987643) = 74696696580445770553344*R+67110313333994246981465 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (74696696580445770553344*R+67110313333994246981465) = 112045044870668655830016*R+100665470000991370472198 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (112045044870668655830016*R+100665470000991370472198) = 56022522435334327915008*R+50332735000495685236099 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (56022522435334327915008*R+50332735000495685236099) = 84033783653001491872512*R+75499102500743527854149 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (84033783653001491872512*R+75499102500743527854149) = 126050675479502237808768*R+113248653751115291781224 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (126050675479502237808768*R+113248653751115291781224) = 63025337739751118904384*R+56624326875557645890612 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (63025337739751118904384*R+56624326875557645890612) = 31512668869875559452192*R+28312163437778822945306 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (31512668869875559452192*R+28312163437778822945306) = 15756334434937779726096*R+14156081718889411472653 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (15756334434937779726096*R+14156081718889411472653) = 23634501652406669589144*R+21234122578334117208980 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (23634501652406669589144*R+21234122578334117208980) = 11817250826203334794572*R+10617061289167058604490 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (11817250826203334794572*R+10617061289167058604490) = 5908625413101667397286*R+5308530644583529302245 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (5908625413101667397286*R+5308530644583529302245) = 8862938119652501095929*R+7962795966875293953368 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 63 mod 352, w ≡ 115 mod 128). -/
def caller (j w : ℕ) : ℕ := 885443715538058477568*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(63+352*j)*w := by
  have pw : 2^(63+352*j) = 9223372036854775808*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 885443715538058477568*P*w = 885443715538058477568*(P*w) := by ring
  have e2 : 9223372036854775808*P*w = 9223372036854775808*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(9223372036854775808*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 115) :
    shortcutStep^[75+352*j] (caller j w) = shortcutStep^[75+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+115 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 115 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+6)*(6*w)-55 := by
    unfold caller
    rw [show 885443715538058477568*2048^(32*j)*w = 885443715538058477568*(2048^(32*j)*w) by ring,
      show 2048^(32*j+6)*(6*w) = 442721857769029238784*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[75+352*j] (caller j w) = 8862938119652501095929*R+7962795966875293953368 := by
    rw [show 75+352*j = 8+(11*(32*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+6)*(6*w) = 656513934789074155254*(2187^(32*j)*w) by ring, hR,
      show 656513934789074155254*(128*R+115)-55 = 84033783653001491872512*R+75499102500743527854155 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(15199648742375424*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 885443715538058477568*2048^(32*j)*w = 885443715538058477568*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[75+352*j] (9*caller j w-1) = 8862938119652501095929*R+7962795966875293953368 := by
    have pm : 1 ≤ 15199648742375424*(2048^(32*j)*w) := by omega
    rw [show 75+352*j = 12+(11*(32*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(15199648742375424*(2048^(32*j)*w)) = 2048^(32*j+4)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+4)*(17006112*w) = 389045294689821721632*(2187^(32*j)*w) by ring, hR,
      show 389045294689821721632*(128*R+115)-37 = 49797797720297180368896*R+44740208889329497987643 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 115 ∧ 3*h+2 = 2^(63+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (75+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (75+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C63_115


namespace C74_57

private theorem btail (R : ℕ) :
    shortcutStep^[8] (183781884849114262725183744*R+81840370596871195119808331) = 19383245667680019896796723*R+8631601586388758860292285 := by
  have h1 : shortcutStep (183781884849114262725183744*R+81840370596871195119808331) = 275672827273671394087775616*R+122760555895306792679712497 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (275672827273671394087775616*R+122760555895306792679712497) = 413509240910507091131663424*R+184140833842960189019568746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (413509240910507091131663424*R+184140833842960189019568746) = 206754620455253545565831712*R+92070416921480094509784373 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (206754620455253545565831712*R+92070416921480094509784373) = 310131930682880318348747568*R+138105625382220141764676560 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (310131930682880318348747568*R+138105625382220141764676560) = 155065965341440159174373784*R+69052812691110070882338280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (155065965341440159174373784*R+69052812691110070882338280) = 77532982670720079587186892*R+34526406345555035441169140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (77532982670720079587186892*R+34526406345555035441169140) = 38766491335360039793593446*R+17263203172777517720584570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (38766491335360039793593446*R+17263203172777517720584570) = 19383245667680019896796723*R+8631601586388758860292285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (108907783614289933466775552*R+48497997390738485996923451) = 19383245667680019896796723*R+8631601586388758860292285 := by
  have h1 : shortcutStep (108907783614289933466775552*R+48497997390738485996923451) = 163361675421434900200163328*R+72746996086107728995385177 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (163361675421434900200163328*R+72746996086107728995385177) = 245042513132152350300244992*R+109120494129161593493077766 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (245042513132152350300244992*R+109120494129161593493077766) = 122521256566076175150122496*R+54560247064580796746538883 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (122521256566076175150122496*R+54560247064580796746538883) = 183781884849114262725183744*R+81840370596871195119808325 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (183781884849114262725183744*R+81840370596871195119808325) = 275672827273671394087775616*R+122760555895306792679712488 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (275672827273671394087775616*R+122760555895306792679712488) = 137836413636835697043887808*R+61380277947653396339856244 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (137836413636835697043887808*R+61380277947653396339856244) = 68918206818417848521943904*R+30690138973826698169928122 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (68918206818417848521943904*R+30690138973826698169928122) = 34459103409208924260971952*R+15345069486913349084964061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (34459103409208924260971952*R+15345069486913349084964061) = 51688655113813386391457928*R+23017604230370023627446092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (51688655113813386391457928*R+23017604230370023627446092) = 25844327556906693195728964*R+11508802115185011813723046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (25844327556906693195728964*R+11508802115185011813723046) = 12922163778453346597864482*R+5754401057592505906861523 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (12922163778453346597864482*R+5754401057592505906861523) = 19383245667680019896796723*R+8631601586388758860292285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 74 mod 352, w ≡ 57 mod 128). -/
def caller (j w : ℕ) : ℕ := 1813388729421943762059264*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(74+352*j)*w := by
  have pw : 2^(74+352*j) = 18889465931478580854784*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1813388729421943762059264*P*w = 1813388729421943762059264*(P*w) := by ring
  have e2 : 18889465931478580854784*P*w = 18889465931478580854784*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(18889465931478580854784*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 57) :
    shortcutStep^[86+352*j] (caller j w) = shortcutStep^[86+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+57 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 57 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+7)*(6*w)-55 := by
    unfold caller
    rw [show 1813388729421943762059264*2048^(32*j)*w = 1813388729421943762059264*(2048^(32*j)*w) by ring,
      show 2048^(32*j+7)*(6*w) = 906694364710971881029632*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[86+352*j] (caller j w) = 19383245667680019896796723*R+8631601586388758860292285 := by
    rw [show 86+352*j = 8+(11*(32*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+7)*(6*w) = 1435795975383705177540498*(2187^(32*j)*w) by ring, hR,
      show 1435795975383705177540498*(128*R+57)-55 = 183781884849114262725183744*R+81840370596871195119808331 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(31128880624384868352*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 1813388729421943762059264*2048^(32*j)*w = 1813388729421943762059264*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[86+352*j] (9*caller j w-1) = 19383245667680019896796723*R+8631601586388758860292285 := by
    have pm : 1 ≤ 31128880624384868352*(2048^(32*j)*w) := by omega
    rw [show 86+352*j = 12+(11*(32*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(31128880624384868352*(2048^(32*j)*w)) = 2048^(32*j+5)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+5)*(17006112*w) = 850842059486640105209184*(2187^(32*j)*w) by ring, hR,
      show 850842059486640105209184*(128*R+57)-37 = 108907783614289933466775552*R+48497997390738485996923451 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 185 ∧ 3*h+2 = 2^(74+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (86+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (86+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C74_57


namespace C85_75

private theorem btail (R : ℕ) :
    shortcutStep^[8] (401930982165012892579976848128*R+235506434862312241746080184395) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
  have h1 : shortcutStep (401930982165012892579976848128*R+235506434862312241746080184395) = 602896473247519338869965272192*R+353259652293468362619120276593 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (602896473247519338869965272192*R+353259652293468362619120276593) = 904344709871279008304947908288*R+529889478440202543928680414890 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (904344709871279008304947908288*R+529889478440202543928680414890) = 452172354935639504152473954144*R+264944739220101271964340207445 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (452172354935639504152473954144*R+264944739220101271964340207445) = 678258532403459256228710931216*R+397417108830151907946510311168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (678258532403459256228710931216*R+397417108830151907946510311168) = 339129266201729628114355465608*R+198708554415075953973255155584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (339129266201729628114355465608*R+198708554415075953973255155584) = 169564633100864814057177732804*R+99354277207537976986627577792 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (169564633100864814057177732804*R+99354277207537976986627577792) = 84782316550432407028588866402*R+49677138603768988493313788896 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (84782316550432407028588866402*R+49677138603768988493313788896) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (238181322764452084491838132224*R+139559368807296143256936405563) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
  have h1 : shortcutStep (238181322764452084491838132224*R+139559368807296143256936405563) = 357271984146678126737757198336*R+209339053210944214885404608345 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (357271984146678126737757198336*R+209339053210944214885404608345) = 535907976220017190106635797504*R+314008579816416322328106912518 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (535907976220017190106635797504*R+314008579816416322328106912518) = 267953988110008595053317898752*R+157004289908208161164053456259 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (267953988110008595053317898752*R+157004289908208161164053456259) = 401930982165012892579976848128*R+235506434862312241746080184389 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (401930982165012892579976848128*R+235506434862312241746080184389) = 602896473247519338869965272192*R+353259652293468362619120276584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (602896473247519338869965272192*R+353259652293468362619120276584) = 301448236623759669434982636096*R+176629826146734181309560138292 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (301448236623759669434982636096*R+176629826146734181309560138292) = 150724118311879834717491318048*R+88314913073367090654780069146 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (150724118311879834717491318048*R+88314913073367090654780069146) = 75362059155939917358745659024*R+44157456536683545327390034573 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (75362059155939917358745659024*R+44157456536683545327390034573) = 113043088733909876038118488536*R+66236184805025317991085051860 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (113043088733909876038118488536*R+66236184805025317991085051860) = 56521544366954938019059244268*R+33118092402512658995542525930 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (56521544366954938019059244268*R+33118092402512658995542525930) = 28260772183477469009529622134*R+16559046201256329497771262965 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (28260772183477469009529622134*R+16559046201256329497771262965) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 85 mod 352, w ≡ 75 mod 128). -/
def caller (j w : ℕ) : ℕ := 3713820117856140824697372672*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(85+352*j)*w := by
  have pw : 2^(85+352*j) = 38685626227668133590597632*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3713820117856140824697372672*P*w = 3713820117856140824697372672*(P*w) := by ring
  have e2 : 38685626227668133590597632*P*w = 38685626227668133590597632*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(38685626227668133590597632*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 75) :
    shortcutStep^[97+352*j] (caller j w) = shortcutStep^[97+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+75 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 75 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+8)*(6*w)-55 := by
    unfold caller
    rw [show 3713820117856140824697372672*2048^(32*j)*w = 3713820117856140824697372672*(2048^(32*j)*w) by ring,
      show 2048^(32*j+8)*(6*w) = 1856910058928070412348686336*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[97+352*j] (caller j w) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
    rw [show 97+352*j = 8+(11*(32*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+8)*(6*w) = 3140085798164163223281069126*(2187^(32*j)*w) by ring, hR,
      show 3140085798164163223281069126*(128*R+75)-55 = 401930982165012892579976848128*R+235506434862312241746080184395 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(63751947518740210384896*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 3713820117856140824697372672*2048^(32*j)*w = 3713820117856140824697372672*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[97+352*j] (9*caller j w-1) = 42391158275216203514294433201*R+24838569301884494246656894448 := by
    have pm : 1 ≤ 63751947518740210384896*(2048^(32*j)*w) := by omega
    rw [show 97+352*j = 12+(11*(32*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(63751947518740210384896*(2048^(32*j)*w)) = 2048^(32*j+6)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+6)*(17006112*w) = 1860791584097281910092485408*(2187^(32*j)*w) by ring, hR,
      show 1860791584097281910092485408*(128*R+75)-37 = 238181322764452084491838132224*R+139559368807296143256936405563 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 331 ∧ 3*h+2 = 2^(85+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (97+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (97+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C85_75


namespace C96_65

private theorem btail (R : ℕ) :
    shortcutStep^[8] (879023057994883196072409366855936*R+446378896638026623005520381606475) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
  have h1 : shortcutStep (879023057994883196072409366855936*R+446378896638026623005520381606475) = 1318534586992324794108614050283904*R+669568344957039934508280572409713 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1318534586992324794108614050283904*R+669568344957039934508280572409713) = 1977801880488487191162921075425856*R+1004352517435559901762420858614570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1977801880488487191162921075425856*R+1004352517435559901762420858614570) = 988900940244243595581460537712928*R+502176258717779950881210429307285 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (988900940244243595581460537712928*R+502176258717779950881210429307285) = 1483351410366365393372190806569392*R+753264388076669926321815643960928 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1483351410366365393372190806569392*R+753264388076669926321815643960928) = 741675705183182696686095403284696*R+376632194038334963160907821980464 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (741675705183182696686095403284696*R+376632194038334963160907821980464) = 370837852591591348343047701642348*R+188316097019167481580453910990232 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (370837852591591348343047701642348*R+188316097019167481580453910990232) = 185418926295795674171523850821174*R+94158048509583740790226955495116 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (185418926295795674171523850821174*R+94158048509583740790226955495116) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ytail (R : ℕ) :
    shortcutStep^[12] (520902552885856708783649995173888*R+264520827637349109929197263174203) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
  have h1 : shortcutStep (520902552885856708783649995173888*R+264520827637349109929197263174203) = 781353829328785063175474992760832*R+396781241456023664893795894761305 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (781353829328785063175474992760832*R+396781241456023664893795894761305) = 1172030743993177594763212489141248*R+595171862184035497340693842141958 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1172030743993177594763212489141248*R+595171862184035497340693842141958) = 586015371996588797381606244570624*R+297585931092017748670346921070979 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (586015371996588797381606244570624*R+297585931092017748670346921070979) = 879023057994883196072409366855936*R+446378896638026623005520381606469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (879023057994883196072409366855936*R+446378896638026623005520381606469) = 1318534586992324794108614050283904*R+669568344957039934508280572409704 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1318534586992324794108614050283904*R+669568344957039934508280572409704) = 659267293496162397054307025141952*R+334784172478519967254140286204852 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (659267293496162397054307025141952*R+334784172478519967254140286204852) = 329633646748081198527153512570976*R+167392086239259983627070143102426 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (329633646748081198527153512570976*R+167392086239259983627070143102426) = 164816823374040599263576756285488*R+83696043119629991813535071551213 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (164816823374040599263576756285488*R+83696043119629991813535071551213) = 247225235061060898895365134428232*R+125544064679444987720302607326820 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (247225235061060898895365134428232*R+125544064679444987720302607326820) = 123612617530530449447682567214116*R+62772032339722493860151303663410 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (123612617530530449447682567214116*R+62772032339722493860151303663410) = 61806308765265224723841283607058*R+31386016169861246930075651831705 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (61806308765265224723841283607058*R+31386016169861246930075651831705) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- The caller on cell (L ≡ 96 mod 352, w ≡ 65 mod 128). -/
def caller (j w : ℕ) : ℕ := 7605903601369376408980219232256*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(96+352*j)*w := by
  have pw : 2^(96+352*j) = 79228162514264337593543950336*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 7605903601369376408980219232256*P*w = 7605903601369376408980219232256*(P*w) := by ring
  have e2 : 79228162514264337593543950336*P*w = 79228162514264337593543950336*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(79228162514264337593543950336*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 65) :
    shortcutStep^[108+352*j] (caller j w) = shortcutStep^[108+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+65 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 65 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+9)*(6*w)-55 := by
    unfold caller
    rw [show 7605903601369376408980219232256*2048^(32*j)*w = 7605903601369376408980219232256*(2048^(32*j)*w) by ring,
      show 2048^(32*j+9)*(6*w) = 3802951800684688204490109616128*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[108+352*j] (caller j w) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
    rw [show 108+352*j = 8+(11*(32*j+9)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+9)*(6*w) = 6867367640585024969315698178562*(2187^(32*j)*w) by ring, hR,
      show 6867367640585024969315698178562*(128*R+65)-55 = 879023057994883196072409366855936*R+446378896638026623005520381606475 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(130563988518379950868267008*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 7605903601369376408980219232256*2048^(32*j)*w = 7605903601369376408980219232256*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[108+352*j] (9*caller j w-1) = 92709463147897837085761925410587*R+47079024254791870395113477747558 := by
    have pm : 1 ≤ 130563988518379950868267008*(2048^(32*j)*w) := by omega
    rw [show 108+352*j = 12+(11*(32*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(130563988518379950868267008*(2048^(32*j)*w)) = 2048^(32*j+7)*(17006112*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+7)*(17006112*w) = 4069551194420755537372265587296*(2187^(32*j)*w) by ring, hR,
      show 4069551194420755537372265587296*(128*R+65)-37 = 520902552885856708783649995173888*R+264520827637349109929197263174203 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 65 ∧ 3*h+2 = 2^(96+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (108+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (108+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C96_65


end CollatzConjecture.Row314DriftZeroC7Cells10
