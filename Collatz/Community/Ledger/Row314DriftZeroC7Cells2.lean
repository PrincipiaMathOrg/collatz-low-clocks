import Collatz.Community.Ledger.Row314DriftZeroLaps

set_option exponentiation.threshold 1024

/-! c=7 sibling drift-zero fusion cells (L mod 352, w mod 128), part 2/16: [(62, 35), (73, 73), (84, 123), (95, 81)].
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+12] B = shortcutStep^[L+12] (9B-1)`.
Template: Row314DriftZeroC6Cells1..12. -/

namespace CollatzConjecture.Row314DriftZeroC7Cells2
open Function


namespace C62_35

private theorem btail (R : ℕ) :
    shortcutStep^[7] (42016891826500745936256*R+11488993858808797716890) = 2954312706550833698643*R+807819880697493589469 := by
  have h1 : shortcutStep (42016891826500745936256*R+11488993858808797716890) = 21008445913250372968128*R+5744496929404398858445 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (21008445913250372968128*R+5744496929404398858445) = 31512668869875559452192*R+8616745394106598287668 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (31512668869875559452192*R+8616745394106598287668) = 15756334434937779726096*R+4308372697053299143834 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (15756334434937779726096*R+4308372697053299143834) = 7878167217468889863048*R+2154186348526649571917 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (7878167217468889863048*R+2154186348526649571917) = 11817250826203334794572*R+3231279522789974357876 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (11817250826203334794572*R+3231279522789974357876) = 5908625413101667397286*R+1615639761394987178938 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (5908625413101667397286*R+1615639761394987178938) = 2954312706550833698643*R+807819880697493589469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (24898898860148590184448*R+6808292657071880128523) = 2954312706550833698643*R+807819880697493589469 := by
  have h1 : shortcutStep (24898898860148590184448*R+6808292657071880128523) = 37348348290222885276672*R+10212438985607820192785 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (37348348290222885276672*R+10212438985607820192785) = 56022522435334327915008*R+15318658478411730289178 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (56022522435334327915008*R+15318658478411730289178) = 28011261217667163957504*R+7659329239205865144589 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (28011261217667163957504*R+7659329239205865144589) = 42016891826500745936256*R+11488993858808797716884 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (42016891826500745936256*R+11488993858808797716884) = 21008445913250372968128*R+5744496929404398858442 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (21008445913250372968128*R+5744496929404398858442) = 10504222956625186484064*R+2872248464702199429221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (10504222956625186484064*R+2872248464702199429221) = 15756334434937779726096*R+4308372697053299143832 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (15756334434937779726096*R+4308372697053299143832) = 7878167217468889863048*R+2154186348526649571916 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (7878167217468889863048*R+2154186348526649571916) = 3939083608734444931524*R+1077093174263324785958 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (3939083608734444931524*R+1077093174263324785958) = 1969541804367222465762*R+538546587131662392979 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1969541804367222465762*R+538546587131662392979) = 2954312706550833698643*R+807819880697493589469 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 62 mod 352, w ≡ 35 mod 128). -/
def caller (j w : ℕ) : ℕ := 442721857769029238784*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(62+352*j)*w := by
  have pw : 2^(62+352*j) = 4611686018427387904*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 442721857769029238784*P*w = 442721857769029238784*(P*w) := by ring
  have e2 : 4611686018427387904*P*w = 4611686018427387904*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(4611686018427387904*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 35) :
    shortcutStep^[74+352*j] (caller j w) = shortcutStep^[74+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+35 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 35 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+6)*(3*w)-55 := by
    unfold caller
    rw [show 442721857769029238784*2048^(32*j)*w = 442721857769029238784*(2048^(32*j)*w) by ring,
      show 2048^(32*j+6)*(3*w) = 221360928884514619392*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[74+352*j] (caller j w) = 2954312706550833698643*R+807819880697493589469 := by
    rw [show 74+352*j = 7+(11*(32*j+6)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+6)*(3*w) = 328256967394537077627*(2187^(32*j)*w) by ring, hR,
      show 328256967394537077627*(128*R+35)-55 = 42016891826500745936256*R+11488993858808797716890 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(7599824371187712*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 442721857769029238784*2048^(32*j)*w = 442721857769029238784*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[74+352*j] (9*caller j w-1) = 2954312706550833698643*R+807819880697493589469 := by
    have pm : 1 ≤ 7599824371187712*(2048^(32*j)*w) := by omega
    rw [show 74+352*j = 11+(11*(32*j+4)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(7599824371187712*(2048^(32*j)*w)) = 2048^(32*j+4)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+4)*(8503056*w) = 194522647344910860816*(2187^(32*j)*w) by ring, hR,
      show 194522647344910860816*(128*R+35)-37 = 24898898860148590184448*R+6808292657071880128523 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 35 ∧ 3*h+2 = 2^(62+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (74+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (74+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C62_35


namespace C73_73

private theorem btail (R : ℕ) :
    shortcutStep^[7] (91890942424557131362591872*R+52406553101505238980228122) = 6461081889226673298932241*R+3684835764949587115797290 := by
  have h1 : shortcutStep (91890942424557131362591872*R+52406553101505238980228122) = 45945471212278565681295936*R+26203276550752619490114061 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (45945471212278565681295936*R+26203276550752619490114061) = 68918206818417848521943904*R+39304914826128929235171092 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (68918206818417848521943904*R+39304914826128929235171092) = 34459103409208924260971952*R+19652457413064464617585546 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (34459103409208924260971952*R+19652457413064464617585546) = 17229551704604462130485976*R+9826228706532232308792773 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (17229551704604462130485976*R+9826228706532232308792773) = 25844327556906693195728964*R+14739343059798348463189160 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (25844327556906693195728964*R+14739343059798348463189160) = 12922163778453346597864482*R+7369671529899174231594580 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (12922163778453346597864482*R+7369671529899174231594580) = 6461081889226673298932241*R+3684835764949587115797290 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (54453891807144966733387776*R+31055735171262363840135179) = 6461081889226673298932241*R+3684835764949587115797290 := by
  have h1 : shortcutStep (54453891807144966733387776*R+31055735171262363840135179) = 81680837710717450100081664*R+46583602756893545760202769 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (81680837710717450100081664*R+46583602756893545760202769) = 122521256566076175150122496*R+69875404135340318640304154 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (122521256566076175150122496*R+69875404135340318640304154) = 61260628283038087575061248*R+34937702067670159320152077 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (61260628283038087575061248*R+34937702067670159320152077) = 91890942424557131362591872*R+52406553101505238980228116 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (91890942424557131362591872*R+52406553101505238980228116) = 45945471212278565681295936*R+26203276550752619490114058 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (45945471212278565681295936*R+26203276550752619490114058) = 22972735606139282840647968*R+13101638275376309745057029 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (22972735606139282840647968*R+13101638275376309745057029) = 34459103409208924260971952*R+19652457413064464617585544 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (34459103409208924260971952*R+19652457413064464617585544) = 17229551704604462130485976*R+9826228706532232308792772 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (17229551704604462130485976*R+9826228706532232308792772) = 8614775852302231065242988*R+4913114353266116154396386 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (8614775852302231065242988*R+4913114353266116154396386) = 4307387926151115532621494*R+2456557176633058077198193 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (4307387926151115532621494*R+2456557176633058077198193) = 6461081889226673298932241*R+3684835764949587115797290 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 73 mod 352, w ≡ 73 mod 128). -/
def caller (j w : ℕ) : ℕ := 906694364710971881029632*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(73+352*j)*w := by
  have pw : 2^(73+352*j) = 9444732965739290427392*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 906694364710971881029632*P*w = 906694364710971881029632*(P*w) := by ring
  have e2 : 9444732965739290427392*P*w = 9444732965739290427392*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(9444732965739290427392*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 73) :
    shortcutStep^[85+352*j] (caller j w) = shortcutStep^[85+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+73 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 73 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+7)*(3*w)-55 := by
    unfold caller
    rw [show 906694364710971881029632*2048^(32*j)*w = 906694364710971881029632*(2048^(32*j)*w) by ring,
      show 2048^(32*j+7)*(3*w) = 453347182355485940514816*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[85+352*j] (caller j w) = 6461081889226673298932241*R+3684835764949587115797290 := by
    rw [show 85+352*j = 7+(11*(32*j+7)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+7)*(3*w) = 717897987691852588770249*(2187^(32*j)*w) by ring, hR,
      show 717897987691852588770249*(128*R+73)-55 = 91890942424557131362591872*R+52406553101505238980228122 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(15564440312192434176*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 906694364710971881029632*2048^(32*j)*w = 906694364710971881029632*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[85+352*j] (9*caller j w-1) = 6461081889226673298932241*R+3684835764949587115797290 := by
    have pm : 1 ≤ 15564440312192434176*(2048^(32*j)*w) := by omega
    rw [show 85+352*j = 11+(11*(32*j+5)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(15564440312192434176*(2048^(32*j)*w)) = 2048^(32*j+5)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+5)*(8503056*w) = 425421029743320052604592*(2187^(32*j)*w) by ring, hR,
      show 425421029743320052604592*(128*R+73)-37 = 54453891807144966733387776*R+31055735171262363840135179 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 73 ∧ 3*h+2 = 2^(73+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (85+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (85+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C73_73


namespace C84_123

private theorem btail (R : ℕ) :
    shortcutStep^[7] (200965491082506446289988424064*R+193115276587096038231785751194) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
  have h1 : shortcutStep (200965491082506446289988424064*R+193115276587096038231785751194) = 100482745541253223144994212032*R+96557638293548019115892875597 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (100482745541253223144994212032*R+96557638293548019115892875597) = 150724118311879834717491318048*R+144836457440322028673839313396 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (150724118311879834717491318048*R+144836457440322028673839313396) = 75362059155939917358745659024*R+72418228720161014336919656698 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (75362059155939917358745659024*R+72418228720161014336919656698) = 37681029577969958679372829512*R+36209114360080507168459828349 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (37681029577969958679372829512*R+36209114360080507168459828349) = 56521544366954938019059244268*R+54313671540120760752689742524 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (56521544366954938019059244268*R+54313671540120760752689742524) = 28260772183477469009529622134*R+27156835770060380376344871262 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (28260772183477469009529622134*R+27156835770060380376344871262) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (119090661382226042245919066112*R+114438682421982837470687852555) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
  have h1 : shortcutStep (119090661382226042245919066112*R+114438682421982837470687852555) = 178635992073339063368878599168*R+171658023632974256206031778833 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (178635992073339063368878599168*R+171658023632974256206031778833) = 267953988110008595053317898752*R+257487035449461384309047668250 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (267953988110008595053317898752*R+257487035449461384309047668250) = 133976994055004297526658949376*R+128743517724730692154523834125 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (133976994055004297526658949376*R+128743517724730692154523834125) = 200965491082506446289988424064*R+193115276587096038231785751188 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (200965491082506446289988424064*R+193115276587096038231785751188) = 100482745541253223144994212032*R+96557638293548019115892875594 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (100482745541253223144994212032*R+96557638293548019115892875594) = 50241372770626611572497106016*R+48278819146774009557946437797 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (50241372770626611572497106016*R+48278819146774009557946437797) = 75362059155939917358745659024*R+72418228720161014336919656696 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (75362059155939917358745659024*R+72418228720161014336919656696) = 37681029577969958679372829512*R+36209114360080507168459828348 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (37681029577969958679372829512*R+36209114360080507168459828348) = 18840514788984979339686414756*R+18104557180040253584229914174 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (18840514788984979339686414756*R+18104557180040253584229914174) = 9420257394492489669843207378*R+9052278590020126792114957087 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (9420257394492489669843207378*R+9052278590020126792114957087) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 84 mod 352, w ≡ 123 mod 128). -/
def caller (j w : ℕ) : ℕ := 1856910058928070412348686336*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(84+352*j)*w := by
  have pw : 2^(84+352*j) = 19342813113834066795298816*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1856910058928070412348686336*P*w = 1856910058928070412348686336*(P*w) := by ring
  have e2 : 19342813113834066795298816*P*w = 19342813113834066795298816*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(19342813113834066795298816*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 123) :
    shortcutStep^[96+352*j] (caller j w) = shortcutStep^[96+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+123 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 123 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+8)*(3*w)-55 := by
    unfold caller
    rw [show 1856910058928070412348686336*2048^(32*j)*w = 1856910058928070412348686336*(2048^(32*j)*w) by ring,
      show 2048^(32*j+8)*(3*w) = 928455029464035206174343168*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[96+352*j] (caller j w) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
    rw [show 96+352*j = 7+(11*(32*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+8)*(3*w) = 1570042899082081611640534563*(2187^(32*j)*w) by ring, hR,
      show 1570042899082081611640534563*(128*R+123)-55 = 200965491082506446289988424064*R+193115276587096038231785751194 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(31875973759370105192448*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 1856910058928070412348686336*2048^(32*j)*w = 1856910058928070412348686336*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[96+352*j] (9*caller j w-1) = 14130386091738734504764811067*R+13578417885030190188172435631 := by
    have pm : 1 ≤ 31875973759370105192448*(2048^(32*j)*w) := by omega
    rw [show 96+352*j = 11+(11*(32*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(31875973759370105192448*(2048^(32*j)*w)) = 2048^(32*j+6)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+6)*(8503056*w) = 930395792048640955046242704*(2187^(32*j)*w) by ring, hR,
      show 930395792048640955046242704*(128*R+123)-37 = 119090661382226042245919066112*R+114438682421982837470687852555 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 251 ∧ 3*h+2 = 2^(84+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (96+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (96+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C84_123


namespace C95_81

private theorem btail (R : ℕ) :
    shortcutStep^[7] (439511528997441598036204683427968*R+278128389443693511257285776231706) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
  have h1 : shortcutStep (439511528997441598036204683427968*R+278128389443693511257285776231706) = 219755764498720799018102341713984*R+139064194721846755628642888115853 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (219755764498720799018102341713984*R+139064194721846755628642888115853) = 329633646748081198527153512570976*R+208596292082770133442964332173780 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (329633646748081198527153512570976*R+208596292082770133442964332173780) = 164816823374040599263576756285488*R+104298146041385066721482166086890 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (164816823374040599263576756285488*R+104298146041385066721482166086890) = 82408411687020299631788378142744*R+52149073020692533360741083043445 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (82408411687020299631788378142744*R+52149073020692533360741083043445) = 123612617530530449447682567214116*R+78223609531038800041111624565168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (123612617530530449447682567214116*R+78223609531038800041111624565168) = 61806308765265224723841283607058*R+39111804765519400020555812282584 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (61806308765265224723841283607058*R+39111804765519400020555812282584) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

private theorem ytail (R : ℕ) :
    shortcutStep^[11] (260451276442928354391824997586944*R+164816823374040599263576756285451) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
  have h1 : shortcutStep (260451276442928354391824997586944*R+164816823374040599263576756285451) = 390676914664392531587737496380416*R+247225235061060898895365134428177 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (390676914664392531587737496380416*R+247225235061060898895365134428177) = 586015371996588797381606244570624*R+370837852591591348343047701642266 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (586015371996588797381606244570624*R+370837852591591348343047701642266) = 293007685998294398690803122285312*R+185418926295795674171523850821133 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (293007685998294398690803122285312*R+185418926295795674171523850821133) = 439511528997441598036204683427968*R+278128389443693511257285776231700 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (439511528997441598036204683427968*R+278128389443693511257285776231700) = 219755764498720799018102341713984*R+139064194721846755628642888115850 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (219755764498720799018102341713984*R+139064194721846755628642888115850) = 109877882249360399509051170856992*R+69532097360923377814321444057925 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (109877882249360399509051170856992*R+69532097360923377814321444057925) = 164816823374040599263576756285488*R+104298146041385066721482166086888 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (164816823374040599263576756285488*R+104298146041385066721482166086888) = 82408411687020299631788378142744*R+52149073020692533360741083043444 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (82408411687020299631788378142744*R+52149073020692533360741083043444) = 41204205843510149815894189071372*R+26074536510346266680370541521722 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (41204205843510149815894189071372*R+26074536510346266680370541521722) = 20602102921755074907947094535686*R+13037268255173133340185270760861 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (20602102921755074907947094535686*R+13037268255173133340185270760861) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- The caller on cell (L ≡ 95 mod 352, w ≡ 81 mod 128). -/
def caller (j w : ℕ) : ℕ := 3802951800684688204490109616128*2048^(32*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(95+352*j)*w := by
  have pw : 2^(95+352*j) = 39614081257132168796771975168*2048^(32*j) := by
    rw [pow_add, show 352*j = 11*(32*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(32*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(32*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(32*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 3802951800684688204490109616128*P*w = 3802951800684688204490109616128*(P*w) := by ring
  have e2 : 39614081257132168796771975168*P*w = 39614081257132168796771975168*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(39614081257132168796771975168*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 128 = 81) :
    shortcutStep^[107+352*j] (caller j w) = shortcutStep^[107+352*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(32*j)*w = 128*R+81 := ⟨(2187^(32*j)*w)/128, by
    have hmod : (2187^(32*j)*w) % 128 = 81 := by
      rw [Nat.mul_mod, pow_mul, Nat.pow_mod, hw]; norm_num
    omega⟩
  have p : 1 ≤ 2048^(32*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(32*j+9)*(3*w)-55 := by
    unfold caller
    rw [show 3802951800684688204490109616128*2048^(32*j)*w = 3802951800684688204490109616128*(2048^(32*j)*w) by ring,
      show 2048^(32*j+9)*(3*w) = 1901475900342344102245054808064*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[107+352*j] (caller j w) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
    rw [show 107+352*j = 7+(11*(32*j+9)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(32*j+9)*(3*w) = 3433683820292512484657849089281*(2187^(32*j)*w) by ring, hR,
      show 3433683820292512484657849089281*(128*R+81)-55 = 439511528997441598036204683427968*R+278128389443693511257285776231706 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(65281994259189975434133504*(2048^(32*j)*w))-991 := by
    unfold caller
    rw [show 3802951800684688204490109616128*2048^(32*j)*w = 3802951800684688204490109616128*(2048^(32*j)*w) by ring]
    generalize 2048^(32*j)*w = X at p
    omega
  have yside : shortcutStep^[107+352*j] (9*caller j w-1) = 30903154382632612361920641803529*R+19555902382759700010277906141292 := by
    have pm : 1 ≤ 65281994259189975434133504*(2048^(32*j)*w) := by omega
    rw [show 107+352*j = 11+(11*(32*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(65281994259189975434133504*(2048^(32*j)*w)) = 2048^(32*j+7)*(8503056*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(32*j+7)*(8503056*w) = 2034775597210377768686132793648*(2187^(32*j)*w) by ring, hR,
      show 2034775597210377768686132793648*(128*R+81)-37 = 260451276442928354391824997586944*R+164816823374040599263576756285451 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 384 = 337 ∧ 3*h+2 = 2^(95+352*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (107+352*j) (caller j w),
    Row314DriftZeroLaps.labels inv (107+352*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C95_81


end CollatzConjecture.Row314DriftZeroC7Cells2
