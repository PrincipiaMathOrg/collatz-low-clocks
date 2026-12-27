import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! c=6 sibling drift-zero fusion cells (L mod 176, w mod 64), part 2/12: [(66, 45), (77, 39), (88, 21), (99, 31)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+11] B = shortcutStep^[L+11] (9B-1)`.
Template: Row314DriftZeroCellsB1/B2. -/

namespace CollatzConjecture.Row314DriftZeroC6Cells2
open Function


namespace C66_45

private theorem btail (R : ℕ) :
    shortcutStep^[10] (336135134612005967490048*R+236345016524066695891385) = 26588814358957503287787*R+18695260096141994499221 := by
  have h1 : shortcutStep (336135134612005967490048*R+236345016524066695891385) = 504202701918008951235072*R+354517524786100043837078 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (504202701918008951235072*R+354517524786100043837078) = 252101350959004475617536*R+177258762393050021918539 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (252101350959004475617536*R+177258762393050021918539) = 378152026438506713426304*R+265888143589575032877809 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (378152026438506713426304*R+265888143589575032877809) = 567228039657760070139456*R+398832215384362549316714 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (567228039657760070139456*R+398832215384362549316714) = 283614019828880035069728*R+199416107692181274658357 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (283614019828880035069728*R+199416107692181274658357) = 425421029743320052604592*R+299124161538271911987536 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (425421029743320052604592*R+299124161538271911987536) = 212710514871660026302296*R+149562080769135955993768 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (212710514871660026302296*R+149562080769135955993768) = 106355257435830013151148*R+74781040384567977996884 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (106355257435830013151148*R+74781040384567977996884) = 53177628717915006575574*R+37390520192283988998442 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (53177628717915006575574*R+37390520192283988998442) = 26588814358957503287787*R+18695260096141994499221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (199191190881188721475584*R+140056306088335819787483) = 26588814358957503287787*R+18695260096141994499221 := by
  have h1 : shortcutStep (199191190881188721475584*R+140056306088335819787483) = 298786786321783082213376*R+210084459132503729681225 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (298786786321783082213376*R+210084459132503729681225) = 448180179482674623320064*R+315126688698755594521838 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (448180179482674623320064*R+315126688698755594521838) = 224090089741337311660032*R+157563344349377797260919 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (224090089741337311660032*R+157563344349377797260919) = 336135134612005967490048*R+236345016524066695891379 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (336135134612005967490048*R+236345016524066695891379) = 504202701918008951235072*R+354517524786100043837069 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (504202701918008951235072*R+354517524786100043837069) = 756304052877013426852608*R+531776287179150065755604 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (756304052877013426852608*R+531776287179150065755604) = 378152026438506713426304*R+265888143589575032877802 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (378152026438506713426304*R+265888143589575032877802) = 189076013219253356713152*R+132944071794787516438901 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (189076013219253356713152*R+132944071794787516438901) = 283614019828880035069728*R+199416107692181274658352 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (283614019828880035069728*R+199416107692181274658352) = 141807009914440017534864*R+99708053846090637329176 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (141807009914440017534864*R+99708053846090637329176) = 70903504957220008767432*R+49854026923045318664588 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (70903504957220008767432*R+49854026923045318664588) = 35451752478610004383716*R+24927013461522659332294 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (35451752478610004383716*R+24927013461522659332294) = 17725876239305002191858*R+12463506730761329666147 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (17725876239305002191858*R+12463506730761329666147) = 26588814358957503287787*R+18695260096141994499221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 66 mod 176, w ≡ 45 mod 64). -/
def caller (j w : ℕ) : ℕ := 7083549724304467820544*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(66+176*j)*w := by
  have pw : 2^(66+176*j) = 73786976294838206464*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 7083549724304467820544*P*w = 7083549724304467820544*(P*w) := by ring
  have e2 : 73786976294838206464*P*w = 73786976294838206464*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(73786976294838206464*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 45) :
    shortcutStep^[77+176*j] (caller j w) = shortcutStep^[77+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+45 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 45 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+6)*(48*w)-55 := by
    unfold caller
    rw [show 7083549724304467820544*2048^(16*j)*w = 7083549724304467820544*(2048^(16*j)*w) by ring,
      show 2048^(16*j+6)*(48*w) = 3541774862152233910272*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[77+176*j] (caller j w) = 26588814358957503287787*R+18695260096141994499221 := by
    rw [show 77+176*j = 10+(11*(16*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+6)*(48*w) = 5252111478312593242032*(2187^(16*j)*w) by ring, hR,
      show 5252111478312593242032*(64*R+45)-55 = 336135134612005967490048*R+236345016524066695891385 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(121597189939003392*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 7083549724304467820544*2048^(16*j)*w = 7083549724304467820544*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[77+176*j] (9*caller j w-1) = 26588814358957503287787*R+18695260096141994499221 := by
    have pm : 1 ≤ 121597189939003392*(2048^(16*j)*w) := by omega
    rw [show 77+176*j = 14+(11*(16*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(121597189939003392*(2048^(16*j)*w)) = 2048^(16*j+4)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+4)*(136048896*w) = 3112362357518573773056*(2187^(16*j)*w) by ring, hR,
      show 3112362357518573773056*(64*R+45)-37 = 199191190881188721475584*R+140056306088335819787483 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 173 ∧ 3*h+2 = 2^(66+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (77+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (77+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C66_45


namespace C77_39

private theorem btail (R : ℕ) :
    shortcutStep^[10] (735127539396457050900734976*R+447968344319716015392635321) = 58149737003040059690390169*R+35434995986227536373831505 := by
  have h1 : shortcutStep (735127539396457050900734976*R+447968344319716015392635321) = 1102691309094685576351102464*R+671952516479574023088952982 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1102691309094685576351102464*R+671952516479574023088952982) = 551345654547342788175551232*R+335976258239787011544476491 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (551345654547342788175551232*R+335976258239787011544476491) = 827018481821014182263326848*R+503964387359680517316714737 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (827018481821014182263326848*R+503964387359680517316714737) = 1240527722731521273394990272*R+755946581039520775975072106 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1240527722731521273394990272*R+755946581039520775975072106) = 620263861365760636697495136*R+377973290519760387987536053 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (620263861365760636697495136*R+377973290519760387987536053) = 930395792048640955046242704*R+566959935779640581981304080 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (930395792048640955046242704*R+566959935779640581981304080) = 465197896024320477523121352*R+283479967889820290990652040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (465197896024320477523121352*R+283479967889820290990652040) = 232598948012160238761560676*R+141739983944910145495326020 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (232598948012160238761560676*R+141739983944910145495326020) = 116299474006080119380780338*R+70869991972455072747663010 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (116299474006080119380780338*R+70869991972455072747663010) = 58149737003040059690390169*R+35434995986227536373831505 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (435631134457159733867102208*R+265462722559831712825265371) = 58149737003040059690390169*R+35434995986227536373831505 := by
  have h1 : shortcutStep (435631134457159733867102208*R+265462722559831712825265371) = 653446701685739600800653312*R+398194083839747569237898057 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (653446701685739600800653312*R+398194083839747569237898057) = 980170052528609401200979968*R+597291125759621353856847086 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (980170052528609401200979968*R+597291125759621353856847086) = 490085026264304700600489984*R+298645562879810676928423543 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (490085026264304700600489984*R+298645562879810676928423543) = 735127539396457050900734976*R+447968344319716015392635315 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (735127539396457050900734976*R+447968344319716015392635315) = 1102691309094685576351102464*R+671952516479574023088952973 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1102691309094685576351102464*R+671952516479574023088952973) = 1654036963642028364526653696*R+1007928774719361034633429460 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (1654036963642028364526653696*R+1007928774719361034633429460) = 827018481821014182263326848*R+503964387359680517316714730 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (827018481821014182263326848*R+503964387359680517316714730) = 413509240910507091131663424*R+251982193679840258658357365 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (413509240910507091131663424*R+251982193679840258658357365) = 620263861365760636697495136*R+377973290519760387987536048 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (620263861365760636697495136*R+377973290519760387987536048) = 310131930682880318348747568*R+188986645259880193993768024 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (310131930682880318348747568*R+188986645259880193993768024) = 155065965341440159174373784*R+94493322629940096996884012 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (155065965341440159174373784*R+94493322629940096996884012) = 77532982670720079587186892*R+47246661314970048498442006 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (77532982670720079587186892*R+47246661314970048498442006) = 38766491335360039793593446*R+23623330657485024249221003 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (38766491335360039793593446*R+23623330657485024249221003) = 58149737003040059690390169*R+35434995986227536373831505 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 77 mod 176, w ≡ 39 mod 64). -/
def caller (j w : ℕ) : ℕ := 14507109835375550096474112*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(77+176*j)*w := by
  have pw : 2^(77+176*j) = 151115727451828646838272*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 14507109835375550096474112*P*w = 14507109835375550096474112*(P*w) := by ring
  have e2 : 151115727451828646838272*P*w = 151115727451828646838272*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(151115727451828646838272*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 39) :
    shortcutStep^[88+176*j] (caller j w) = shortcutStep^[88+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+39 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 39 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+7)*(48*w)-55 := by
    unfold caller
    rw [show 14507109835375550096474112*2048^(16*j)*w = 14507109835375550096474112*(2048^(16*j)*w) by ring,
      show 2048^(16*j+7)*(48*w) = 7253554917687775048237056*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[88+176*j] (caller j w) = 58149737003040059690390169*R+35434995986227536373831505 := by
    rw [show 88+176*j = 10+(11*(16*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+7)*(48*w) = 11486367803069641420323984*(2187^(16*j)*w) by ring, hR,
      show 11486367803069641420323984*(64*R+39)-55 = 735127539396457050900734976*R+447968344319716015392635321 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(249031044995078946816*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 14507109835375550096474112*2048^(16*j)*w = 14507109835375550096474112*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[88+176*j] (9*caller j w-1) = 58149737003040059690390169*R+35434995986227536373831505 := by
    have pm : 1 ≤ 249031044995078946816*(2048^(16*j)*w) := by omega
    rw [show 88+176*j = 14+(11*(16*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(249031044995078946816*(2048^(16*j)*w)) = 2048^(16*j+5)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+5)*(136048896*w) = 6806736475893120841673472*(2187^(16*j)*w) by ring, hR,
      show 6806736475893120841673472*(64*R+39)-37 = 435631134457159733867102208*R+265462722559831712825265371 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 103 ∧ 3*h+2 = 2^(77+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (88+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (88+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C77_39


namespace C88_21

private theorem btail (R : ℕ) :
    shortcutStep^[10] (1607723928660051570319907392512*R+527534414091579421511219613113) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
  have h1 : shortcutStep (1607723928660051570319907392512*R+527534414091579421511219613113) = 2411585892990077355479861088768*R+791301621137369132266829419670 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2411585892990077355479861088768*R+791301621137369132266829419670) = 1205792946495038677739930544384*R+395650810568684566133414709835 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (1205792946495038677739930544384*R+395650810568684566133414709835) = 1808689419742558016609895816576*R+593476215853026849200122064753 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1808689419742558016609895816576*R+593476215853026849200122064753) = 2713034129613837024914843724864*R+890214323779540273800183097130 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (2713034129613837024914843724864*R+890214323779540273800183097130) = 1356517064806918512457421862432*R+445107161889770136900091548565 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1356517064806918512457421862432*R+445107161889770136900091548565) = 2034775597210377768686132793648*R+667660742834655205350137322848 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (2034775597210377768686132793648*R+667660742834655205350137322848) = 1017387798605188884343066396824*R+333830371417327602675068661424 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1017387798605188884343066396824*R+333830371417327602675068661424) = 508693899302594442171533198412*R+166915185708663801337534330712 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (508693899302594442171533198412*R+166915185708663801337534330712) = 254346949651297221085766599206*R+83457592854331900668767165356 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (254346949651297221085766599206*R+83457592854331900668767165356) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (952725291057808337967352528896*R+312612986128343360895537548507) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
  have h1 : shortcutStep (952725291057808337967352528896*R+312612986128343360895537548507) = 1429087936586712506951028793344*R+468919479192515041343306322761 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (1429087936586712506951028793344*R+468919479192515041343306322761) = 2143631904880068760426543190016*R+703379218788772562014959484142 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2143631904880068760426543190016*R+703379218788772562014959484142) = 1071815952440034380213271595008*R+351689609394386281007479742071 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (1071815952440034380213271595008*R+351689609394386281007479742071) = 1607723928660051570319907392512*R+527534414091579421511219613107 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (1607723928660051570319907392512*R+527534414091579421511219613107) = 2411585892990077355479861088768*R+791301621137369132266829419661 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2411585892990077355479861088768*R+791301621137369132266829419661) = 3617378839485116033219791633152*R+1186952431706053698400244129492 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (3617378839485116033219791633152*R+1186952431706053698400244129492) = 1808689419742558016609895816576*R+593476215853026849200122064746 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (1808689419742558016609895816576*R+593476215853026849200122064746) = 904344709871279008304947908288*R+296738107926513424600061032373 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (904344709871279008304947908288*R+296738107926513424600061032373) = 1356517064806918512457421862432*R+445107161889770136900091548560 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1356517064806918512457421862432*R+445107161889770136900091548560) = 678258532403459256228710931216*R+222553580944885068450045774280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (678258532403459256228710931216*R+222553580944885068450045774280) = 339129266201729628114355465608*R+111276790472442534225022887140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (339129266201729628114355465608*R+111276790472442534225022887140) = 169564633100864814057177732804*R+55638395236221267112511443570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (169564633100864814057177732804*R+55638395236221267112511443570) = 84782316550432407028588866402*R+27819197618110633556255721785 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (84782316550432407028588866402*R+27819197618110633556255721785) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 88 mod 176, w ≡ 21 mod 64). -/
def caller (j w : ℕ) : ℕ := 29710560942849126597578981376*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(88+176*j)*w := by
  have pw : 2^(88+176*j) = 309485009821345068724781056*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 29710560942849126597578981376*P*w = 29710560942849126597578981376*(P*w) := by ring
  have e2 : 309485009821345068724781056*P*w = 309485009821345068724781056*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(309485009821345068724781056*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 21) :
    shortcutStep^[99+176*j] (caller j w) = shortcutStep^[99+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+21 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 21 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+8)*(48*w)-55 := by
    unfold caller
    rw [show 29710560942849126597578981376*2048^(16*j)*w = 29710560942849126597578981376*(2048^(16*j)*w) by ring,
      show 2048^(16*j+8)*(48*w) = 14855280471424563298789490688*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[99+176*j] (caller j w) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
    rw [show 99+176*j = 10+(11*(16*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+8)*(48*w) = 25120686385313305786248553008*(2187^(16*j)*w) by ring, hR,
      show 25120686385313305786248553008*(64*R+21)-55 = 1607723928660051570319907392512*R+527534414091579421511219613113 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(510015580149921683079168*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 29710560942849126597578981376*2048^(16*j)*w = 29710560942849126597578981376*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[99+176*j] (9*caller j w-1) = 127173474825648610542883299603*R+41728796427165950334383582678 := by
    have pm : 1 ≤ 510015580149921683079168*(2048^(16*j)*w) := by omega
    rw [show 99+176*j = 14+(11*(16*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(510015580149921683079168*(2048^(16*j)*w)) = 2048^(16*j+6)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+6)*(136048896*w) = 14886332672778255280739883264*(2187^(16*j)*w) by ring, hR,
      show 14886332672778255280739883264*(64*R+21)-37 = 952725291057808337967352528896*R+312612986128343360895537548507 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 149 ∧ 3*h+2 = 2^(88+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (99+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (99+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C88_21


namespace C99_31

private theorem btail (R : ℕ) :
    shortcutStep^[10] (3516092231979532784289637467423744*R+1703107174865086192390293148283321) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
  have h1 : shortcutStep (3516092231979532784289637467423744*R+1703107174865086192390293148283321) = 5274138347969299176434456201135616*R+2554660762297629288585439722424982 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (5274138347969299176434456201135616*R+2554660762297629288585439722424982) = 2637069173984649588217228100567808*R+1277330381148814644292719861212491 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2637069173984649588217228100567808*R+1277330381148814644292719861212491) = 3955603760976974382325842150851712*R+1915995571723221966439079791818737 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3955603760976974382325842150851712*R+1915995571723221966439079791818737) = 5933405641465461573488763226277568*R+2873993357584832949658619687728106 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (5933405641465461573488763226277568*R+2873993357584832949658619687728106) = 2966702820732730786744381613138784*R+1436996678792416474829309843864053 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (2966702820732730786744381613138784*R+1436996678792416474829309843864053) = 4450054231099096180116572419708176*R+2155495018188624712243964765796080 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (4450054231099096180116572419708176*R+2155495018188624712243964765796080) = 2225027115549548090058286209854088*R+1077747509094312356121982382898040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (2225027115549548090058286209854088*R+1077747509094312356121982382898040) = 1112513557774774045029143104927044*R+538873754547156178060991191449020 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1112513557774774045029143104927044*R+538873754547156178060991191449020) = 556256778887387022514571552463522*R+269436877273578089030495595724510 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (556256778887387022514571552463522*R+269436877273578089030495595724510) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem ytail (R : ℕ) :
    shortcutStep^[14] (2083610211543426835134599980695552*R+1009248696216347373268321865649371) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
  have h1 : shortcutStep (2083610211543426835134599980695552*R+1009248696216347373268321865649371) = 3125415317315140252701899971043328*R+1513873044324521059902482798474057 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (3125415317315140252701899971043328*R+1513873044324521059902482798474057) = 4688122975972710379052849956564992*R+2270809566486781589853724197711086 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4688122975972710379052849956564992*R+2270809566486781589853724197711086) = 2344061487986355189526424978282496*R+1135404783243390794926862098855543 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2344061487986355189526424978282496*R+1135404783243390794926862098855543) = 3516092231979532784289637467423744*R+1703107174865086192390293148283315 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3516092231979532784289637467423744*R+1703107174865086192390293148283315) = 5274138347969299176434456201135616*R+2554660762297629288585439722424973 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (5274138347969299176434456201135616*R+2554660762297629288585439722424973) = 7911207521953948764651684301703424*R+3831991143446443932878159583637460 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7911207521953948764651684301703424*R+3831991143446443932878159583637460) = 3955603760976974382325842150851712*R+1915995571723221966439079791818730 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3955603760976974382325842150851712*R+1915995571723221966439079791818730) = 1977801880488487191162921075425856*R+957997785861610983219539895909365 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1977801880488487191162921075425856*R+957997785861610983219539895909365) = 2966702820732730786744381613138784*R+1436996678792416474829309843864048 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (2966702820732730786744381613138784*R+1436996678792416474829309843864048) = 1483351410366365393372190806569392*R+718498339396208237414654921932024 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1483351410366365393372190806569392*R+718498339396208237414654921932024) = 741675705183182696686095403284696*R+359249169698104118707327460966012 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (741675705183182696686095403284696*R+359249169698104118707327460966012) = 370837852591591348343047701642348*R+179624584849052059353663730483006 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (370837852591591348343047701642348*R+179624584849052059353663730483006) = 185418926295795674171523850821174*R+89812292424526029676831865241503 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (185418926295795674171523850821174*R+89812292424526029676831865241503) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The caller on cell (L ≡ 99 mod 176, w ≡ 31 mod 64). -/
def caller (j w : ℕ) : ℕ := 60847228810955011271841753858048*2048^(16*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(99+176*j)*w := by
  have pw : 2^(99+176*j) = 633825300114114700748351602688*2048^(16*j) := by
    rw [pow_add, show 176*j = 11*(16*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(16*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(16*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(16*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 60847228810955011271841753858048*P*w = 60847228810955011271841753858048*(P*w) := by ring
  have e2 : 633825300114114700748351602688*P*w = 633825300114114700748351602688*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(633825300114114700748351602688*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 64 = 31) :
    shortcutStep^[110+176*j] (caller j w) = shortcutStep^[110+176*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(16*j)*w = 64*R+31 := ⟨(2187^(16*j)*w)/64, by
    have hmod : (2187^(16*j)*w) % 64 = 31 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(16*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(16*j+9)*(48*w)-55 := by
    unfold caller
    rw [show 60847228810955011271841753858048*2048^(16*j)*w = 60847228810955011271841753858048*(2048^(16*j)*w) by ring,
      show 2048^(16*j+9)*(48*w) = 30423614405477505635920876929024*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[110+176*j] (caller j w) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
    rw [show 110+176*j = 10+(11*(16*j+9)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(16*j+9)*(48*w) = 54938941124680199754525585428496*(2187^(16*j)*w) by ring, hR,
      show 54938941124680199754525585428496*(64*R+31)-55 = 3516092231979532784289637467423744*R+1703107174865086192390293148283321 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(1044511908147039606946136064*(2048^(16*j)*w))-991 := by
    unfold caller
    rw [show 60847228810955011271841753858048*2048^(16*j)*w = 60847228810955011271841753858048*(2048^(16*j)*w) by ring]
    generalize 2048^(16*j)*w = X at p
    omega
  have yside : shortcutStep^[110+176*j] (9*caller j w-1) = 278128389443693511257285776231761*R+134718438636789044515247797862255 := by
    have pm : 1 ≤ 1044511908147039606946136064*(2048^(16*j)*w) := by omega
    rw [show 110+176*j = 14+(11*(16*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(1044511908147039606946136064*(2048^(16*j)*w)) = 2048^(16*j+7)*(136048896*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(16*j+7)*(136048896*w) = 32556409555366044298978124698368*(2187^(16*j)*w) by ring, hR,
      show 32556409555366044298978124698368*(64*R+31)-37 = 2083610211543426835134599980695552*R+1009248696216347373268321865649371 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 192 = 31 ∧ 3*h+2 = 2^(99+176*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (110+176*j) (caller j w),
    Row314DriftZeroLaps.labels inv (110+176*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C99_31


end CollatzConjecture.Row314DriftZeroC6Cells2
