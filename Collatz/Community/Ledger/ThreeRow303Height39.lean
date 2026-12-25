import Collatz.Community.Ledger.ThreeChain303
import Collatz.Community.Ledger.ThreeVariableDepth303Callback

/-! # Row 303 at the original Three wallet, exact own height 39

`C = 91 + 144 i`, `272 + 432 i = 2^39 n`, `n` odd. The cofactor is split dyadically,
`n = r + 27·2^t m` (the residue of `n` mod 27 is forced by the height). In each class a chain of
bottom parents `α + 2^S 3^E m`, each strictly below `C` for every `m`, carries the normal form of
`C` to that of `9C - 1` (normal forms meet after affine shortcut runs, `ThreeGradeLadder.affine_run`).
The certificate is checked by the kernel (`covOK`, `decide +kernel`); `cov_sound` is the soundness
proof of the checker. Off-label meeting chains after wmid (n-63f5822c4a and addendum), wlmid/erichou (`ThreeChain303`),
wlow (`ThreeRow224Height24`). No Low0, no rank change.
-/

namespace CollatzConjecture.ThreeRow303Height39
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

/-- Normal form of the affine value `α + 2^S 3^E m`: after `S` shortcut steps it is
`(nd α S E).1 + 3^(nd α S E).2 * m`. -/
def nd (α S E : ℕ) : ℕ × ℕ := (shortcutStep^[S] α, E + oddc S α)

/-- A parent `α + 2^S 3^E m` is a bottom parent strictly below `A0 + β0 m` for every `m`. -/
def okP (A0 β0 α S E : ℕ) : Bool :=
  decide (4 ≤ S) && decide (2 ≤ E) && decide (1 ≤ α) && decide (α < A0) &&
  decide (2^S*3^E ≤ β0) &&
  (decide (α % 144 = 91) || (decide (5 ≤ S) && (decide (α % 288 = 244) || decide (α % 288 = 82))))

/-- A chain of bought parents carrying the normal form `cur` to `dst`. -/
def chainOK (A0 β0 : ℕ) (dst : ℕ × ℕ) : ℕ × ℕ → List (ℕ × ℕ × ℕ) → Bool
  | cur, [] => decide (cur = dst)
  | cur, (α, S, E) :: L => okP A0 β0 α S E &&
      (if nd α S E = cur then chainOK A0 β0 dst (nd (9*α-1) S (E+2)) L
       else if nd (9*α-1) S (E+2) = cur then chainOK A0 β0 dst (nd α S E) L else false)

/-- A dyadic cover of the cofactor classes `n = r + 27·2^t m`: a chain per leaf, or the landed
slice (`ext`, one class mod 32). -/
inductive Cov
  | leaf (L : List (ℕ × ℕ × ℕ))
  | ext
  | split (l q : Cov)

def covOK (a c32 : ℕ) : ℕ → ℕ → Cov → Bool
  | r, t, .leaf L => chainOK ((1 + 2^a*r)/3) (9*2^(a+t))
      (nd (9*((1 + 2^a*r)/3) - 1) (a+t) 4) (nd ((1 + 2^a*r)/3) (a+t) 2) L
  | r, t, .ext => decide (5 ≤ t) && decide (r % 32 = c32)
  | r, t, .split l q => covOK a c32 r (t+1) l && covOK a c32 (r + 27*2^t) (t+1) q

section sound
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem form (α S E m : ℕ) :
    P (α + 2^S*3^E*m) ↔ P ((nd α S E).1 + 3^(nd α S E).2*m) := by
  simp only [nd]
  rw [show α + 2^S*3^E*m = α + 2^S*(3^E*m) by ring, affine_run hp S,
    show 3^(E + oddc S α)*m = 3^(oddc S α)*(3^E*m) by rw [pow_add]; ring]

theorem edge {A0 β0 m α S E : ℕ} (hok : okP A0 β0 α S E = true)
    (hC : (A0 + β0*m) % 144 = 91)
    (below : TriplingAgreementBelowWith rank P (A0 + β0*m)) :
    P ((nd α S E).1 + 3^(nd α S E).2*m) ↔
      P ((nd (9*α-1) S (E+2)).1 + 3^(nd (9*α-1) S (E+2)).2*m) := by
  simp only [okP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hS, hE⟩, h1⟩, hlt⟩, hsl⟩, hbot⟩ := hok
  rw [← form hp α S E m, ← form hp (9*α-1) S (E+2) m]
  obtain ⟨u, rfl⟩ : ∃ u, S = u + 4 := ⟨S - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, E = v + 2 := ⟨E - 2, by omega⟩
  have e144 : 2^(u+4)*3^(v+2)*m = 144*(2^u*3^v*m) := by ring
  have e9 : 2^(u+4)*3^(v+2+2)*m = 9*(2^(u+4)*3^(v+2)*m) := by ring
  rw [e9]
  obtain ⟨X, hX⟩ : ∃ X, 2^(u+4)*3^(v+2)*m = X := ⟨_, rfl⟩
  rw [hX]
  have hXm : X ≤ β0*m := by rw [← hX]; exact Nat.mul_le_mul_right m hsl
  have hb : Bottom (α + X) := by
    rcases hbot with h | ⟨h5, h | h⟩
    · right; left; rw [← hX, e144]; omega
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
      have e288 : 2^(w+1+4)*3^(v+2)*m = 288*(2^w*3^v*m) := by ring
      left; rw [← hX, e288]; omega
    · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
      have e288 : 2^(w+1+4)*3^(v+2)*m = 288*(2^w*3^v*m) := by ring
      right; right; rw [← hX, e288]; omega
  have h9 : (α + X) % 9 = 1 := by
    rcases hb with h | h | h <;> omega
  have key := below (α + X) (by omega) h9 (by
    rw [rank_bottom _ hb, rank_bottom _ (Or.inr (Or.inl hC))]; omega)
  rw [show 9*α - 1 + 9*X = 9*(α + X) - 1 by omega]
  exact key

theorem chain_sound {A0 β0 m : ℕ} (dst : ℕ × ℕ) (hC : (A0 + β0*m) % 144 = 91)
    (below : TriplingAgreementBelowWith rank P (A0 + β0*m)) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (cur : ℕ × ℕ), chainOK A0 β0 dst cur L = true →
      (P (cur.1 + 3^cur.2*m) ↔ P (dst.1 + 3^dst.2*m)) := by
  intro L
  induction L with
  | nil =>
    intro cur h
    simp only [chainOK, decide_eq_true_eq] at h
    rw [h]
  | cons p L ih =>
    intro cur h
    obtain ⟨α, S, E⟩ := p
    simp only [chainOK, Bool.and_eq_true] at h
    obtain ⟨hok, h⟩ := h
    have he := edge hp hok hC below
    split_ifs at h with h1 h2
    · rw [← h1]; exact he.trans (ih _ h)
    · rw [← h2]; exact he.symm.trans (ih _ h)

theorem cov_sound (a c32 : ℕ)
    (hext : ∀ i n, n % 32 = c32 → 272 + 432*i = 2^a*n →
      TriplingAgreementBelowWith rank P (91 + 144*i) → (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1))) :
    ∀ (cv : Cov) (r t : ℕ), covOK a c32 r t cv = true → ∀ i m,
      272 + 432*i = 2^a*(r + 27*2^t*m) →
      TriplingAgreementBelowWith rank P (91 + 144*i) → (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) := by
  intro cv
  induction cv with
  | leaf L =>
    intro r t hcov i m h below
    simp only [covOK] at hcov
    obtain ⟨X, hX⟩ : ∃ X, 2^a*r = X := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, 2^(a+t)*m = Y := ⟨_, rfl⟩
    have hsplit : 2^a*(r + 27*2^t*m) = X + 27*Y := by
      rw [← hX, ← hY, pow_add]; ring
    rw [hX] at hcov
    rw [hsplit] at h
    have e1 : 2^(a+t)*3^2*m = 9*Y := by rw [← hY]; ring
    have e2 : 2^(a+t)*3^4*m = 81*Y := by rw [← hY]; ring
    have e3 : 9*2^(a+t)*m = 9*Y := by rw [← hY]; ring
    have hC : 91 + 144*i = (1 + X)/3 + 9*2^(a+t)*m := by rw [e3]; omega
    have hc144 : ((1 + X)/3 + 9*2^(a+t)*m) % 144 = 91 := by rw [← hC]; omega
    rw [hC] at below
    have lo := form hp ((1 + X)/3) (a+t) 2 m
    have up := form hp (9*((1 + X)/3) - 1) (a+t) 4 m
    rw [e1] at lo
    rw [e2] at up
    rw [hC, e3, show 9*((1 + X)/3 + 9*Y) - 1 = 9*((1 + X)/3) - 1 + 81*Y by omega]
    exact lo.trans ((chain_sound hp _ hc144 below L _ hcov).trans up.symm)
  | ext =>
    intro r t hcov i m h below
    simp only [covOK, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨ht, hr⟩ := hcov
    obtain ⟨w, rfl⟩ : ∃ w, t = w + 5 := ⟨t - 5, by omega⟩
    have e : 27*2^(w+5)*m = 32*(27*2^w*m) := by ring
    exact hext i _ (by rw [e]; omega) h below
  | split l q ihl ihq =>
    intro r t hcov i m h below
    simp only [covOK, Bool.and_eq_true] at hcov
    obtain ⟨hl, hq⟩ := hcov
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply ihl r (t+1) hl i k _ below
      rw [h, hk, pow_succ]; ring
    · apply ihq (r + 27*2^t) (t+1) hq i k _ below
      rw [h, hk, pow_succ]; ring

end sound
def T1 : Cov := (.split (.leaf [(29764123361524,38,5), (22323092522770,36,6), (19842748907563,39,4), (40226937569371,21,16)]) (.split (.split (.leaf [(74858416657876,45,2), (56143812493396,43,3)]) (.split (.split (.split (.leaf [(221346508309012,40,7), (280141674578164,34,11)]) (.leaf [(1067746854961684,38,8), (1647757492219,35,4)])) (.leaf [(1462230205858324,43,5), (1387976328216820,35,10), (520491123081307,32,11)])) (.leaf [(293583093498100,34,9), (660561960370420,32,11), (371566102708315,28,13), (940526697480427,23,17)]))) (.split (.leaf [(154023253857748,45,2), (115517440393300,43,3), (117093475418203,24,15)]) (.split (.leaf [(44523905900500,21,16)]) (.leaf [(796093663150612,40,6), (471759207792715,44,3), (566750273863771,30,12)])))))
theorem ok1 : covOK 39 99 385 4 T1 = true := by decide +kernel
def T3 : Cov := (.split (.split (.leaf [(11854109737108,41,4), (20003810182516,37,7), (18987991695604,29,12)]) (.split (.leaf [(63859989676123,35,8), (161645598867691,30,12), (56764435267666,38,6), (60617099575387,27,13)]) (.leaf [(223480406606068,29,12), (3314559253204,15,17), (23252952940219,40,3), (75509802988075,10,23), (335220609908818,28,13), (377123186147419,25,15)]))) (.split (.split (.leaf [(15052799213659,29,11), (1881599901643,26,11)]) (.leaf [])) (.leaf [(92039270105179,34,8), (232974402453739,29,12), (81812684537938,37,6), (87365400920155,26,13)])))
theorem ok3 : covOK 39 99 115 4 T3 = true := by decide +kernel
def T5 : Cov := (.split (.leaf [(5426718363595,17,17), (19035295055659,41,3)]) (.split (.split (.split (.split (.leaf [(7813152048340,17,19), (10417536064459,19,18)]) (.leaf [(279627989776939,33,10), (1325643803394292,40,7)])) (.split (.split (.leaf [(38726552080468,13,22), (120747636818002,40,6), (3227212673371,11,21)]) (.leaf [(198238070801620,18,19), (264317427735499,20,18)])) (.leaf [(40689367766740,17,18), (285452116426450,42,4), (685858643509339,29,13), (782117993900116,7,27)]))) (.leaf [(35807525231707,17,18), (211953414832651,37,7), (423906829664500,38,7), (226338924920923,26,14)])) (.leaf [(27023934222388,40,3), (81071802679339,40,4)])))
theorem ok5 : covOK 39 99 277 4 T5 = true := by decide +kernel
def T7 : Cov := (.leaf [(308558896219,14,19), (288947699794,25,12), (325066162267,22,14), (721554505876,39,4), (120259080244,38,3)])
theorem ok7 : covOK 39 99 7 4 T7 = true := by decide +kernel
def T9 : Cov := (.leaf [(17420387352724,39,4), (122625404875,16,14), (114831654859,27,7)])
theorem ok9 : covOK 39 99 169 4 T9 = true := by decide +kernel
def T11 : Cov := (.split (.leaf [(5686536695860,39,3), (57576184093972,36,7), (22746146799691,41,3), (25589415149650,38,5)]) (.split (.leaf [(62990598537460,28,12), (19662360281227,39,4), (52432960749643,42,3), (58987080843346,39,5), (55991643144274,31,10), (59791857205339,20,17)]) (.leaf [(3541624860628,18,15), (37268862882706,42,2)])))
theorem ok11 : covOK 39 99 331 4 T11 = true := by decide +kernel
def T13 : Cov := (.split (.split (.split (.split (.leaf [(1047972016180,42,3), (3143916060715,42,4), (6373618679899,24,16)]) (.split (.leaf [(611768699191387,40,7), (186244627463218,5,28), (551213530251346,24,17), (558733882389652,5,29), (620115221532763,21,19), (465086416149595,19,20)]) (.leaf [(268753283580187,42,4), (716675422879819,45,3), (806259850739794,42,5)]))) (.split (.split (.split (.split (.leaf [(20769405861844,27,14), (262566316081234,37,10), (266148577851346,18,22), (7894788136948,5,27)]) (.leaf [(22808993869387,12,21), (2430215267549275,33,12), (1039234783173940,8,27)])) (.split (.split (.leaf [(181259213930452,28,14)]) (.leaf [(54943198909003,13,21), (4939310677229659,29,15), (12502630151737579,24,19)])) (.leaf [(49603835068363,30,10), (1981915522050763,48,2), (5016723665190994,43,6), (5720814173740123,21,20)]))) (.leaf [(957765308643883,33,11), (448446125309995,43,4), (909128789065819,25,16)])) (.leaf [(684260767826011,37,8), (693596318653531,18,20)]))) (.leaf [(18121712947147,18,17), (63565515980587,42,3)])) (.split (.split (.split (.split (.split (.split (.leaf [(85755464515675,42,7), (26107080278491,7,28), (73343347613650,18,22), (72356173185106,37,10), (65194086767698,21,20), (68681836265563,29,15)]) (.split (.leaf [(516271569372532,35,10), (1450376096120875,46,4), (2940327922434139,28,16)]) (.leaf [(107629148307412,28,12), (8600620470632308,47,4)]))) (.split (.split (.split (.leaf [(1232599809115,14,19), (655904498952907,50,2), (1772941807190107,34,13), (399362338152955,16,23), (1893273306799195,23,20)]) (.split (.leaf [(21727442834030683,45,7), (6614623307307259,10,28), (18582645450432466,21,22), (18332529891213394,40,10), (16517907067051090,24,20), (17401581107675227,32,15)]) (.split (.split (.leaf [(4762036963640107,37,11), (23783329861992523,52,3), (28572221781835858,38,12), (30511449725036635,27,19)]) (.leaf [(90322592581289332,41,10), (63436443623620651,50,4)])) (.leaf [(14318716227067,9,22), (34755236542854091,25,19), (21993548124774898,18,23), (130185138435784795,38,12), (8807352859292491,4,31), (104265709628562523,25,20)])))) (.split (.leaf [(2873502317152891,34,12), (4783768934023243,49,3), (5747004634300498,35,12), (6137060124616795,24,19)]) (.leaf [(31345970553815131,44,7), (9542852741542267,9,28), (26809001940574162,20,22), (26448162654781522,39,10), (23830223947177042,23,20), (23509477915361362,42,8), (25105091894968411,31,15)]))) (.split (.leaf [(7299651254354011,43,7), (2222279155954747,8,28), (6243110715219922,19,22), (6159080745861202,38,10), (5549431746862162,22,20), (5474738440765522,41,8), (5846314926735451,30,15)]) (.split (.split (.leaf [(12044289523592404,35,13), (13367450053640242,51,3), (9156459715892884,14,26), (16059052698107995,37,12), (12861748626988123,24,20)]) (.leaf [(128222893178866,41,4), (175660690907602,5,27), (42111016147491931,24,20)])) (.leaf [(36155234413707355,44,7), (11006967458659771,9,28), (34787452708850635,17,24), (32137986145517650,47,5), (34319226416136283,36,12), (23191635139233778,18,23), (22879484277424210,37,11), (24432339899768923,26,18), (1031903199249355,4,29)]))))) (.split (.split (.split (.split (.split (.leaf [(305665388053003,35,12), (339245150153419,51,2), (392135759557876,10,28), (979233696783451,24,20)]) (.split (.split (.leaf [(39762182308626523,47,7), (12105053496497899,12,28), (38257946853129163,20,24), (6376324475521531,19,23)]) (.leaf [(153014222874214459,53,3), (183824398732492891,39,12), (31055393945946619,19,23)])) (.split (.split (.leaf [(92215627904712763,54,3), (110783703860379739,40,12), (18715859210734075,20,23)]) (.leaf [(424503291100004443,48,7), (129234230865898219,13,28), (408443988909505483,21,24), (68073998151584251,20,23)])) (.split (.split (.leaf [(270606847583453275,49,7), (260369572086954955,22,24), (43394928681159163,21,23)]) (.leaf [(700201577599729723,55,3), (841190652581511259,41,12), (142111206562859515,21,23)])) (.split (.split (.leaf [(457007197721722939,56,3), (549027873093058651,42,12), (92753067622009339,22,23)]) (.leaf [(10602956734857172,41,8), (1288259243285151835,40,13), (1222839828587077723,32,18)])) (.split (.leaf [(6303517547447188,25,18), (596992754341380187,49,7)]) (.split (.leaf [(7201887060502036,22,20), (1726503412517830747,41,13), (1638829411100909659,33,18)]) (.split (.leaf [(2172222290257772635,54,5)]) (.leaf [(7752838594061926459,58,3), (9313911257746636891,44,12), (1573497235847514619,24,23)]))))))))) (.split (.leaf [(120264415248340,36,8), (19482835270238299,37,12), (3291440791718395,17,23), (6248594628027892,10,28), (15603867457035355,24,20)]) (.leaf [(345698658680788,36,8), (9461208159324667,17,23), (17961512364967924,10,28), (44853134977539163,24,20)]))) (.leaf [(10352748411227179,35,12), (2872519940549323,49,2), (6901832274149458,36,11), (7370267179475035,25,18), (3320365193792884,8,28), (8291550576909403,22,20)])) (.split (.split (.leaf [(5144626650420244,39,10), (2408823818027092,49,3), (3255584052215899,32,14), (309375079445899,8,27), (1856250476675380,9,28), (4635392136846427,23,20)]) (.split (.split (.leaf [(2671986522195019,38,10), (10008648189214804,51,3), (7712709345145396,11,28), (19260025897098331,25,20)]) (.split (.leaf [(236765306683378,43,4), (31138544819025460,12,28), (77758560938105947,26,20)]) (.leaf [(10819757278895572,25,18), (77990215766785588,12,28), (194755631020121179,26,20)]))) (.leaf [(60568226135800363,37,12), (31904250804043867,44,7), (3237604513680907,9,27), (19425627082085428,10,28), (48509293417602139,24,20)]))) (.split (.leaf [(8391257910414379,32,14), (4139157335747275,50,2), (9945194560487506,37,11), (10620185792864347,26,18)]) (.split (.leaf [(8857447592410900,24,19), (13808560374808651,50,3), (1773489796563403,9,27)]) (.split (.split (.leaf [(18607203432578836,26,19), (29008209117184075,52,3)]) (.leaf [(675072970233364,18,20), (41010682941677332,16,25)])) (.leaf [(9526678778227924,23,19), (71369503933464667,37,12), (66833444927176786,48,5)])))))) (.leaf [(3692703359434843,41,7), (1124193118116619,6,28), (3158227031416786,17,22), (3115718459523154,36,10), (2807312916814930,20,20), (2769527519576146,39,8), (2957498381500507,28,15)]))) (.leaf [(1590077423602,35,4)])) (.split (.split (.split (.split (.leaf [(894292721650,38,4), (371719111421899,15,24), (330416987930578,18,22), (325969697046610,37,10), (309416548368475,29,15)]) (.split (.split (.leaf [(1605390409684,26,11), (1368388033751755,50,2), (3463732210434130,45,6), (3510988826075218,26,18), (4161171942015067,31,15)]) (.leaf [(6434937614543563,50,2), (16288435836813394,45,6), (16510663279632466,26,18), (18574496189586523,23,20)])) (.leaf [(34291958415346,39,4), (13168112031498322,46,5), (14061846197698651,35,12), (11262179309460562,22,20), (11110594526576722,41,8), (11864682729308251,30,15)]))) (.leaf [(6460570337266,37,4)])) (.split (.leaf [(150967949910868,17,20), (941422471544539,45,4), (1528550492848075,14,24), (1358711549198290,17,22), (1340423792492626,36,10), (1207743599287378,20,20), (1191487815549010,39,8), (1130982574915666,31,13), (1207743599287387,20,20)]) (.split (.leaf [(3899689795540,32,7)]) (.leaf [(8596236533716,32,7), (7824485520506962,45,5), (7427148365168722,37,10), (6691981259381842,21,20), (6601909657927762,40,8), (7049988487250011,29,15)])))) (.split (.leaf [(2285862125554,36,4)]) (.split (.split (.split (.leaf [(648832119472171,46,4), (1248572553221467,20,21)]) (.split (.leaf [(207568408412116,35,9)]) (.leaf [(9198634537058347,47,4)]))) (.leaf [(2073799189069867,45,4), (3737053476421714,30,14)])) (.split (.split (.leaf [(9095944334194,15,19), (1210058359352011,49,2), (2098071941364244,7,29)]) (.leaf [(20819777421268,32,8), (8537409978826843,28,16), (7588808870068306,31,14)])) (.split (.split (.leaf [(18617190271858,16,19), (2476695754549963,50,2), (4294244017040500,8,29), (6031969648078834,18,23), (1610341506390187,5,30), (1507992412019707,16,23), (7531457911455835,31,15)]) (.split (.leaf [(1209646379146708,23,18), (24165640940027563,40,10), (1148219023955707,15,23), (22938479486042203,32,15)]) (.leaf [(98312798601172,34,8), (68030536460193883,26,19), (60471587964616786,29,17), (59657662677123154,48,5), (63706693493588059,37,12), (53752522635214939,32,15)]))) (.split (.leaf [(27864597528532,33,8), (11426226524061787,29,16), (10156645799166034,32,14)]) (.leaf [(75744665897842,16,19), (10076520125737675,50,2), (17471276471098036,8,29)])))))))) (.split (.leaf [(546400370674,34,4)]) (.split (.split (.leaf [(310546268146,34,4), (158999689297963,43,4)]) (.leaf [(1650634373729323,32,12), (457992405953227,46,2), (1650634373726299,32,12), (1545724370092114,43,5), (1673154415526356,13,24)])) (.leaf [(937503424468,24,10), (674241145996690,43,4), (299662731553483,45,2), (810002958778459,29,13), (960003506700379,34,10), (864978745531474,18,20), (853336450400338,37,8), (911253328625755,26,15)])))))
theorem ok13 : covOK 39 99 61 4 T13 = true := by decide +kernel
def T15 : Cov := (.split (.leaf []) (.leaf [(67516885893268,40,4), (11252814311476,39,3)]))
theorem ok15 : covOK 39 99 223 4 T15 = true := by decide +kernel
set_option maxHeartbeats 1000000 in
/-- **Row 303 at the original wallet, exact own height 39.** With `272 + 432 i = 2^39 n`, `n` odd,
the callback at `91 + 144 i` follows from `TriplingAgreementBelowWith rank P (91 + 144 i)`. -/
theorem q303_height39 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) (hn : n % 2 = 1)
    (h : 272 + 432*i = 2^39*n) (below : TriplingAgreementBelowWith rank P (91 + 144*i)) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  have hext : ∀ i n, n % 32 = 99 → 272 + 432*i = 2^39*n →
      TriplingAgreementBelowWith rank P (91 + 144*i) → (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) := by
    intro i n hc
    exact absurd hc (ne_of_lt (lt_of_lt_of_le (Nat.mod_lt n (by norm_num)) (by norm_num)))
  have h27 : n % 27 = 7 := by
    have e : (2^39*n) % 27 = 2 := by rw [← h]; clear h below hext; omega
    rw [Nat.mul_mod, show (2:ℕ)^39 % 27 = 8 by norm_num] at e
    clear h below hext; omega
  have hc : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨ n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15 := by clear h below hext; omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc
  · obtain ⟨m, hm⟩ : ∃ m, n = 385 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T1 385 4 ok1 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 115 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T3 115 4 ok3 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 277 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T5 277 4 ok5 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 7 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T7 7 4 ok7 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 169 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T9 169 4 ok9 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 331 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T11 331 4 ok11 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 61 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T13 61 4 ok13 i m (by rw [h, hm]; ring) below
  · obtain ⟨m, hm⟩ : ∃ m, n = 223 + 432*m := ⟨n / 432, by clear h below hext; omega⟩
    exact cov_sound hp 39 99 hext T15 223 4 ok15 i m (by rw [h, hm]; ring) below

#print axioms q303_height39
end CollatzConjecture.ThreeRow303Height39
