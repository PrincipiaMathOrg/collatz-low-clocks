import Collatz.Community.Ledger.TriplingPositiveGrowth881

namespace CollatzConjecture.PhysicalUpperSixLow0
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def Q (P : ℕ → Prop) (c : ℕ) := P c ↔ P (9*c-1)
def Low0 (P : ℕ → Prop) := ∀ c, c%144=10 → (27*c+2)%32=16 → Q P c
def X (P : ℕ → Prop) (g : ℕ) := P (18*g-1)
private def lowForm (x : Form) : Bool := decide (x.1%288=10 ∧ x.2%288=0)
private theorem low_sound {P : ℕ → Prop} (low : Low0 P) (x : Form) (t : ℕ)
    (ok : lowForm x=true) : Q P (value x t) := by
  have hx : x.1%288=10 ∧ x.2%288=0 := of_decide_eq_true ok
  have h : value x t %288=10 := by
    change (x.1+x.2*t)%288=10
    rw [Nat.add_mod,Nat.mul_mod,hx.1,hx.2]
    norm_num
  exact low _ (by omega) (by omega)
private theorem route {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (t : ℕ) (x y : Form) (word : String)
    (ok : follow lowForm x (digits word)=some y) : P (value x t) ↔ P (value y t) := by
  apply walk_label hp (afford:=lowForm) _ (digits word) x y ok
  intro c _ _ hc
  exact low_sound low c t hc

private theorem phase7 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (132120575+169869312*t) ↔ P (66060287+84934656*t) := by
  have h0 := route hp low t (132120575,169869312) (86782189535,111577100832) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h1 := route hp low t (86782189535,111577100832) (29621654028182,38084983750656) "OOODDDDIDDDIDIID" (by decide +kernel)
  have h2 := route hp low t (29621654028182,38084983750656) (2662942000536241,3423782572130304) "DDIDDIDIDIDDDIDI" (by decide +kernel)
  have h3 := route hp low t (2662942000536241,3423782572130304) (26599385299061587,34199209670344704) "DDDIDDDIIIIIDDII" (by decide +kernel)
  have h4 := route hp low t (26599385299061587,34199209670344704) (350675489782552,450868486864896) "DIRHOHHHOOHHOOOH" (by decide +kernel)
  have h5 := route hp low t (350675489782552,450868486864896) (192631799807,247669456896) "HHHOOHHHHHOHHHHI" (by decide +kernel)
  have h6 := route hp low t (192631799807,247669456896) (975198486527,1253826625536) "IIIIIIOOOOOOOOOO" (by decide +kernel)
  have h7 := route hp low t (975198486527,1253826625536) (2024454917495792,2602870608208896) "OOOOOOOOOOOODDDD" (by decide +kernel)
  have h8 := route hp low t (2024454917495792,2602870608208896) (545986327049400035,701982420492091392) "DDIDDIIDDDDDDDII" (by decide +kernel)
  have h9 := route hp low t (545986327049400035,701982420492091392) (605967246346415354,779100745302540288) "IDIIDIIDIIIIDDID" (by decide +kernel)
  have h10 := route hp low t (605967246346415354,779100745302540288) (47287796087389828,60798594969501696) "IIDIIDDDIIDIRHOH" (by decide +kernel)
  have h11 := route hp low t (47287796087389828,60798594969501696) (526013234675708,676302730297344) "HHOHOHOOHOHHHOHH" (by decide +kernel)
  have h12 := route hp low t (526013234675708,676302730297344) (665735500136447,855945643032576) "HHIIIIIOOOOOOOOO" (by decide +kernel)
  have h13 := route hp low t (665735500136447,855945643032576) (583043016238792702,749626735164162048) "OOOOOOOOOOOOOOOD" (by decide +kernel)
  have h14 := route hp low t (583043016238792702,749626735164162048) (157244062190228471261,202170937101722320896) "DDDDDIDDIDDIIDDI" (by decide +kernel)
  have h15 := route hp low t (157244062190228471261,202170937101722320896) (4712001307589763645344,6058287395472553279488) "DDIIIIIIDDIDDDDD" (by decide +kernel)
  have h16 := route hp low t (4712001307589763645344,6058287395472553279488) (423601807536629287052309,544630895404237656686592) "IIDIDDDIDIDDDDDI" (by decide +kernel)
  have h17 := route hp low t (423601807536629287052309,544630895404237656686592) (387381625547900582581,498062089990157893632) "IIIDIIDIRHOHHHHH" (by decide +kernel)
  have h18 := route hp low t (387381625547900582581,498062089990157893632) (12927301255390298068,16620815899787526144) "OHHHHOHOHOHOOHOH" (by decide +kernel)
  have h19 := route hp low t (12927301255390298068,16620815899787526144) (39899077948735487,51298814505517056) "HHOHHHHIIIIIIIOO" (by decide +kernel)
  have h20 := route hp low t (39899077948735487,51298814505517056) (24211351596743786077,31128880624384868352) "ODDDDIDDDDDIIDDI" (by decide +kernel)
  have h21 := route hp low t (24211351596743786077,31128880624384868352) (26475112971039330075185,34039430962764853542912) "DDDDDIDGOHOOHOOO" (by decide +kernel)
  have h22 := route hp low t (26475112971039330075185,34039430962764853542912) (883500245173080671302,1135928886651103739904) "OHOHHHOOOOHHOHHH" (by decide +kernel)
  have h23 := route hp low t (883500245173080671302,1135928886651103739904) (9827753886889279319,12635683568857645056) "HOOHHHHOHHOHHOHO" (by decide +kernel)
  have h24 := route hp low t (9827753886889279319,12635683568857645056) (983885089902962672,1264995115589523456) "OOOHHHOHOOHOHHHO" (by decide +kernel)
  have h25 := route hp low t (983885089902962672,1264995115589523456) (473946464452607,609359740010496) "HHHHIIIIIIIIIIII" (by decide +kernel)
  have h26 := route hp low t (473946464452607,609359740010496) (1623497637887,2087354105856) "IIIIIIIIIIIIIIIO" (by decide +kernel)
  have h27 := route hp low t (1623497637887,2087354105856) (6312158816108192,8115632763568128) "OOOOOODDDDIDDDDD" (by decide +kernel)
  have h28 := route hp low t (6312158816108192,8115632763568128) (189151184349550232,243194379878006784) "IIDDDDIIIDDIIDDD" (by decide +kernel)
  have h29 := route hp low t (189151184349550232,243194379878006784) (1817901739039158794,2337302235907620864) "IDGOHOOHHOOOOOHH" (by decide +kernel)
  have h30 := route hp low t (1817901739039158794,2337302235907620864) (20221715816643476,25999348907114496) "HOHHHOHOHHHOHOHO" (by decide +kernel)
  have h31 := route hp low t (20221715816643476,25999348907114496) (74979811759100,96402615118848) "HHOHHHOOHOHHHOHH" (by decide +kernel)
  have h32 := route hp low t (74979811759100,96402615118848) (64210599935,82556485632) "HHIIIIIIIIIIIIII" (by decide +kernel)
  have h33 := route hp low t (64210599935,82556485632) (1826434842581,2348273369088) "IIIIIOOOODDDDDDI" (by decide +kernel)
  have h34 := route hp low t (1826434842581,2348273369088) (492581209231882,633318697598976) "IDDDIDDDIDIDDDID" (by decide +kernel)
  have h35 := route hp low t (492581209231882,633318697598976) (7988826001446560,10271347716390912) "GOHOOHHHOOOOOOHO" (by decide +kernel)
  have h36 := route hp low t (7988826001446560,10271347716390912) (9873884675861,12694994583552) "HHHHHOHHHHOHOHHO" (by decide +kernel)
  have h37 := route hp low t (9873884675861,12694994583552) (5714053631,7346640384) "OHHHHHOHHHHIIIII" (by decide +kernel)
  have h38 := route hp low t (5714053631,7346640384) (66060287,84934656) "IIIIIIIIIII" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35.trans (h36.trans (h37.trans (h38))))))))))))))))))))))))))))))))))))))

private theorem phase5 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (94371839+169869312*t) ↔ P (47185919+84934656*t) := by
  have h0 := route hp low t (94371839,169869312) (61987278239,111577100832) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h1 := route hp low t (61987278239,111577100832) (15868743229387,28563737812992) "OOOODDDDIDDDIDII" (by decide +kernel)
  have h2 := route hp low t (15868743229387,28563737812992) (4279728215148556,7703510787293184) "DDDIDDIDIDDDIIDD" (by decide +kernel)
  have h3 := route hp low t (4279728215148556,7703510787293184) (42749012087787791,76948221758275584) "DIIDDIIDDDDDIIII" (by decide +kernel)
  have h4 := route hp low t (42749012087787791,76948221758275584) (593736278997053,1068725302198272) "DDIIDIRHOHHHOOHH" (by decide +kernel)
  have h5 := route hp low t (593736278997053,1068725302198272) (6604518850538,11888133931008) "OHHOOOHHHHOOHHHH" (by decide +kernel)
  have h6 := route hp low t (6604518850538,11888133931008) (27179089919,48922361856) "HOHHHHIIIIIIIIOO" (by decide +kernel)
  have h7 := route hp low t (27179089919,48922361856) (17852336133119,32134205039616) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h8 := route hp low t (17852336133119,32134205039616) (30848836838031130,55527906308456448) "OOOOODDDDDDIDDID" (by decide +kernel)
  have h9 := route hp low t (30848836838031130,55527906308456448) (102713477163908348,184884258895036416) "DIIDDIDDIIIIIIDD" (by decide +kernel)
  have h10 := route hp low t (102713477163908348,184884258895036416) (1025976290110333403,1846757322198614016) "DDIIDIDDDDIIIDII" (by decide +kernel)
  have h11 := route hp low t (1025976290110333403,1846757322198614016) (25332747903958850,45598946227126272) "DDIDIIDIRHOHHHHO" (by decide +kernel)
  have h12 := route hp low t (25332747903958850,45598946227126272) (281792804290558,507227047723008) "HOHOHOOHOHHHOHHH" (by decide +kernel)
  have h13 := route hp low t (281792804290558,507227047723008) (475525357240319,855945643032576) "HIIIIIIOOOOOOOOO" (by decide +kernel)
  have h14 := route hp low t (475525357240319,855945643032576) (740372084112752632,1332669751402954752) "OOOOOOOOOOOOODDD" (by decide +kernel)
  have h15 := route hp low t (740372084112752632,1332669751402954752) (66558333202213109030,119804999763983597568) "DDDIDDIDDIIDDIID" (by decide +kernel)
  have h16 := route hp low t (66558333202213109030,119804999763983597568) (17950481171770528038280,32310866109186950823936) "IIDDDDIDDDIDIDDD" (by decide +kernel)
  have h17 := route hp low t (17950481171770528038280,32310866109186950823936) (368934881474191028266,664082786653543858176) "DIIDIIIIIIDIIDIR" (by decide +kernel)
  have h18 := route hp low t (368934881474191028266,664082786653543858176) (4103905160441364436,7387029288794456064) "HOHHHHHOHOHOOHOH" (by decide +kernel)
  have h19 := route hp low t (4103905160441364436,7387029288794456064) (85498024175861758,153896443516551168) "HHOHHHHIIIIIOOOD" (by decide +kernel)
  have h20 := route hp low t (85498024175861758,153896443516551168) (69175290276410816881,124515522497539473408) "DDDIDDDIDDDDDIDI" (by decide +kernel)
  have h21 := route hp low t (69175290276410816881,124515522497539473408) (4727698744828451766209,8509857740691213385728) "DDDIDGOHOOHHHOOO" (by decide +kernel)
  have h22 := route hp low t (4727698744828451766209,8509857740691213385728) (157767900923764404491,283982221662775934976) "OHOHOHHOOHHOHOHH" (by decide +kernel)
  have h23 := route hp low t (157767900923764404491,283982221662775934976) (5264868153690685313,9476762676643233792) "OOHOHHOHOHHHOHHO" (by decide +kernel)
  have h24 := route hp low t (5264868153690685313,9476762676643233792) (175693766054100476,316248778897380864) "OHOHOHOOHOHHHOHH" (by decide +kernel)
  have h25 := route hp low t (175693766054100476,316248778897380864) (150459195064319,270826551115776) "HHIIIIIIIIIIIIII" (by decide +kernel)
  have h26 := route hp low t (150459195064319,270826551115776) (2609192632319,4696546738176) "IIIIIIIIIIIIIOOO" (by decide +kernel)
  have h27 := route hp low t (2609192632319,4696546738176) (4508684868648725,8115632763568128) "OOOOODDDDIDDDDDI" (by decide +kernel)
  have h28 := route hp low t (4508684868648725,8115632763568128) (135107988821107814,243194379878006784) "IDDDDIIIDDIDDIID" (by decide +kernel)
  have h29 := route hp low t (135107988821107814,243194379878006784) (6925339958244440368,12465611924840644608) "DDIDGOHOOHHOOOOH" (by decide +kernel)
  have h30 := route hp low t (6925339958244440368,12465611924840644608) (77035107872927812,138663194171277312) "HHHHOOHHOOHHHOOH" (by decide +kernel)
  have h31 := route hp low t (77035107872927812,138663194171277312) (856912134389716,1542441841901568) "HHOHOHHOHHHOOHOH" (by decide +kernel)
  have h32 := route hp low t (856912134389716,1542441841901568) (522427760639,940369969152) "HHOHHHHIIIIIIIII" (by decide +kernel)
  have h33 := route hp low t (522427760639,940369969152) (45864714239,82556485632) "IIIIIIIIIIIOOOOO" (by decide +kernel)
  have h34 := route hp low t (45864714239,82556485632) (62620623175052,112717121716224) "OODDDDIDDDDDIIDD" (by decide +kernel)
  have h35 := route hp low t (62620623175052,112717121716224) (18999560927778470,34199209670344704) "DDIIIDDIIDDDIDGO" (by decide +kernel)
  have h36 := route hp low t (18999560927778470,34199209670344704) (1902101428942178,3423782572130304) "HOOHHOOOOOHHHOHH" (by decide +kernel)
  have h37 := route hp low t (1902101428942178,3423782572130304) (21158324305708,38084983750656) "HOHOHHHOHOHOHHOH" (by decide +kernel)
  have h38 := route hp low t (21158324305708,38084983750656) (46490458679,83682825624) "HHOOHOHHHOHHHHII" (by decide +kernel)
  have h39 := route hp low t (46490458679,83682825624) (70778879,127401984) "IIIIIIIIIIIIIIII" (by decide +kernel)
  have h40 := route hp low t (70778879,127401984) (47185919,84934656) "I" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35.trans (h36.trans (h37.trans (h38.trans (h39.trans (h40))))))))))))))))))))))))))))))))))))))))

private theorem phase1 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (18874367+169869312*t) ↔ P (9437183+84934656*t) := by
  have h0 := route hp low t (18874367,169869312) (12397455647,111577100832) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h1 := route hp low t (12397455647,111577100832) (7522959752804,67706637778944) "ODDDDDDIDDIIDIDD" (by decide +kernel)
  have h2 := route hp low t (7522959752804,67706637778944) (676302730260176,6086724572676096) "IDIDDIIDIDDIDDDD" (by decide +kernel)
  have h3 := route hp low t (676302730260176,6086724572676096) (1125899906780746,10133099161583616) "IDDDIDIDIDDIIDIR" (by decide +kernel)
  have h4 := route hp low t (1125899906780746,10133099161583616) (12524124634448,112717121716224) "HOHHHOOOHHHOHOHH" (by decide +kernel)
  have h5 := route hp low t (12524124634448,112717121716224) (2415919103,21743271936) "HHHHOHHHHHHIIIII" (by decide +kernel)
  have h6 := route hp low t (2415919103,21743271936) (1586874322943,14281868906496) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h7 := route hp low t (1586874322943,14281868906496) (11555266180932416,103997395628457984) "DDDDDDIDDIDDDDDD" (by decide +kernel)
  have h8 := route hp low t (11555266180932416,103997395628457984) (3116402981208176084,28047626830891450368) "DDIIDDDIIDDDDIDD" (by decide +kernel)
  have h9 := route hp low t (3116402981208176084,28047626830891450368) (108086391056823056,972777519512027136) "IIIIIDDIDIIDIRHO" (by decide +kernel)
  have h10 := route hp low t (108086391056823056,972777519512027136) (133590662774699,1202315964973056) "HHHHOHOHHHOOHHHH" (by decide +kernel)
  have h11 := route hp low t (133590662774699,1202315964973056) (13374150672376,120367356051456) "OOHOHOHOOHOHHHOH" (by decide +kernel)
  have h12 := route hp low t (13374150672376,120367356051456) (43486543871,391378894848) "HHHIIIIIIIIIIIOO" (by decide +kernel)
  have h13 := route hp low t (43486543871,391378894848) (28563737812991,257073640316928) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h14 := route hp low t (28563737812991,257073640316928) (65810851921133108,592297667290202112) "OOOODDDDDDIDDIDD" (by decide +kernel)
  have h15 := route hp low t (65810851921133108,592297667290202112) (1972098761547041236,17748888853923495936) "IIDDIIDIIDDDDIDD" (by decide +kernel)
  have h16 := route hp low t (1972098761547041236,17748888853923495936) (6566248256706136991,59096234310355648512) "DIDIDDDDIIDIIIII" (by decide +kernel)
  have h17 := route hp low t (6566248256706136991,59096234310355648512) (10133099161583545,91197892454252544) "IDIIDIRHOHHHHHOH" (by decide +kernel)
  have h18 := route hp low t (10133099161583545,91197892454252544) (66795331387391,601157982486528) "OHOOHOHHHOHHHHII" (by decide +kernel)
  have h19 := route hp low t (66795331387391,601157982486528) (7599824371187594,68398419340689408) "IIIOOODDDDIDDDID" (by decide +kernel)
  have h20 := route hp low t (7599824371187594,68398419340689408) (11673330234144144293,105059972107298930688) "DDDDIDIDDDIDGOHO" (by decide +kernel)
  have h21 := route hp low t (11673330234144144293,105059972107298930688) (3505953353861376836,31553580184752881664) "OHHHOOOOHOHOHHOO" (by decide +kernel)
  have h22 := route hp low t (3505953353861376836,31553580184752881664) (116997070082013416,1052973630738137088) "HHOHOHHOOHOHHOHO" (by decide +kernel)
  have h23 := route hp low t (116997070082013416,1052973630738137088) (3904305912313285,35138753210820096) "HHHOHHOOHOHOHOOH" (by decide +kernel)
  have h24 := route hp low t (3904305912313285,35138753210820096) (4016775629951,36150980669568) "OHHHOHHHHIIIIIII" (by decide +kernel)
  have h25 := route hp low t (4016775629951,36150980669568) (6115295231,55037657088) "IIIIIIIIIIIIIIII" (by decide +kernel)
  have h26 := route hp low t (6115295231,55037657088) (495338913776,4458050224128) "IIIIOOOOOOOODDDD" (by decide +kernel)
  have h27 := route hp low t (495338913776,4458050224128) (44530220923438,400771988324352) "IDDDDDIIDDDDIIID" (by decide +kernel)
  have h28 := route hp low t (44530220923438,400771988324352) (17099604834599996,153896443516551168) "DIDDIIDDDIDGOHOO" (by decide +kernel)
  have h29 := route hp low t (17099604834599996,153896443516551168) (570630428669285,5135673858195456) "HHOOOOHHHHHOOHHO" (by decide +kernel)
  have h30 := route hp low t (570630428669285,5135673858195456) (6347497291564,57127475625984) "OHHHOOHHHOHOHHOH" (by decide +kernel)
  have h31 := route hp low t (6347497291564,57127475625984) (13947137603,125524238436) "HHOOHOHHHOHHHHII" (by decide +kernel)
  have h32 := route hp low t (13947137603,125524238436) (21233663,191102976) "IIIIIIIIIIIIIIII" (by decide +kernel)
  have h33 := route hp low t (21233663,191102976) (9437183,84934656) "II" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33)))))))))))))))))))))))))))))))))

private theorem phase8 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (150994943+169869312*t) ↔ P (75497471+84934656*t) := by
  have h0 := route hp low t (150994943,169869312) (99179645183,111577100832) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h1 := route hp low t (99179645183,111577100832) (80244904033466,90275517038592) "DDDDIDDDDDIIDDID" (by decide +kernel)
  have h2 := route hp low t (80244904033466,90275517038592) (7213895789762951,8115632763568128) "IDDDDIDDDDDIDIII" (by decide +kernel)
  have h3 := route hp low t (7213895789762951,8115632763568128) (105553116265393,118747255799808) "IIIDDDIIDIRHOHHH" (by decide +kernel)
  have h4 := route hp low t (105553116265393,118747255799808) (391378894844,440301256704) "OHOHHHOHHHOOHHHH" (by decide +kernel)
  have h5 := route hp low t (391378894844,440301256704) (1114512556031,1253826625536) "HHIIIIOOOOOOOOOO" (by decide +kernel)
  have h6 := route hp low t (1114512556031,1253826625536) (2313662762852336,2602870608208896) "OOOOOOOOOOOODDDD" (by decide +kernel)
  have h7 := route hp low t (2313662762852336,2602870608208896) (69331597085638169,77998046721343488) "DDIDDIDDIIDDIIDI" (by decide +kernel)
  have h8 := route hp low t (69331597085638169,77998046721343488) (56095253661782506256,63107160369505763328) "IDDDDIDDDIDIDDDD" (by decide +kernel)
  have h9 := route hp low t (56095253661782506256,63107160369505763328) (288230376151709717,324259173170675712) "IIDIIIIIIDIIDIRH" (by decide +kernel)
  have h10 := route hp low t (288230376151709717,324259173170675712) (3206175906594794,3606947894919168) "OHHHHHOHOHOOHOHH" (by decide +kernel)
  have h11 := route hp low t (3206175906594794,3606947894919168) (633318697598944,712483534798848) "HOHHHHIIIIIDDDDD" (by decide +kernel)
  have h12 := route hp low t (633318697598944,712483534798848) (102597629011028884,115422332637413376) "DIDDDDIDGOHOOHOH" (by decide +kernel)
  have h13 := route hp low t (102597629011028884,115422332637413376) (3423782572130132,3851755393646592) "HHOHHHOOHOHHOHOO" (by decide +kernel)
  have h14 := route hp low t (3423782572130132,3851755393646592) (1174136684543,1320903770112) "HHOHHHHHHIIIIIII" (by decide +kernel)
  have h15 := route hp low t (1174136684543,1320903770112) (13374150672383,15045919506432) "IIIIIOOOOOOOOOOO" (by decide +kernel)
  have h16 := route hp low t (13374150672383,15045919506432) (23110532361879322,25999348907114496) "OOOOODDDDDDIDDID" (by decide +kernel)
  have h17 := route hp low t (23110532361879322,25999348907114496) (18698417887260780812,21035720123168587776) "DDDDDDDIIDDDIIDD" (by decide +kernel)
  have h18 := route hp low t (18698417887260780812,21035720123168587776) (62257761248769117067,70039981404865953792) "DDIDDIIIIIDDIDII" (by decide +kernel)
  have h19 := route hp low t (62257761248769117067,70039981404865953792) (91197892454251637,102597629011034112) "DIRHOHHHHOHOHHHO" (by decide +kernel)
  have h20 := route hp low t (91197892454251637,102597629011034112) (9130086859014056,10271347716390912) "OHHHHOOHOHOHOOHO" (by decide +kernel)
  have h21 := route hp low t (9130086859014056,10271347716390912) (4174708211711,4696546738176) "HHHOHHHHIIIIIIII" (by decide +kernel)
  have h22 := route hp low t (4174708211711,4696546738176) (356241767399366,400771988324352) "IIIOOOODDDDDDIID" (by decide +kernel)
  have h23 := route hp low t (356241767399366,400771988324352) (972777519511868294,1094374709451030528) "DDIDDDIDIDDDIDGO" (by decide +kernel)
  have h24 := route hp low t (972777519511868294,1094374709451030528) (292162779488404904,328683126924509184) "HOOHHHOOOOOOHOHH" (by decide +kernel)
  have h25 := route hp low t (292162779488404904,328683126924509184) (1083306204462928,1218719480020992) "HHHOHHHHOHOHHOOH" (by decide +kernel)
  have h26 := route hp low t (1083306204462928,1218719480020992) (371504185343,417942208512) "HHHHOHHHHIIIIIII" (by decide +kernel)
  have h27 := route hp low t (371504185343,417942208512) (412316860373,463856467968) "IIIIIIIIIDDDDDDI" (by decide +kernel)
  have h28 := route hp low t (412316860373,463856467968) (601157982423824,676302730297344) "DDDDDDIDGOHOOHOO" (by decide +kernel)
  have h29 := route hp low t (601157982423824,676302730297344) (2229025111832,2507653251072) "HHHHOHOHHHOHOOHH" (by decide +kernel)
  have h30 := route hp low t (2229025111832,2507653251072) (1289945087,1451188224) "HHHOOHHHHHHIIIII" (by decide +kernel)
  have h31 := route hp low t (1289945087,1451188224) (75497471,84934656) "IIIIIII" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31)))))))))))))))))))))))))))))))

private theorem phase4 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (75497471+169869312*t) ↔ P (37748735+84934656*t) := by
  have h0 := route hp low t (75497471,169869312) (156728328176,352638738432) "OOOOOOOOOOOODDDD" (by decide +kernel)
  have h1 := route hp low t (156728328176,352638738432) (42268920639176,95105071448064) "DDIIDDDDDIIDIDDD" (by decide +kernel)
  have h2 := route hp low t (42268920639176,95105071448064) (17592186042581,39582418599936) "IDIDDDDIIDIIDIRH" (by decide +kernel)
  have h3 := route hp low t (17592186042581,39582418599936) (21743271935,48922361856) "OHHHHHHOHHHHHHOO" (by decide +kernel)
  have h4 := route hp low t (21743271935,48922361856) (25389989167100,57127475625984) "OOOOOOOOOOOOOODD" (by decide +kernel)
  have h5 := route hp low t (25389989167100,57127475625984) (6847565144259490,15407021574586368) "DDIDDDDDIIDDIDID" (by decide +kernel)
  have h6 := route hp low t (6847565144259490,15407021574586368) (205195258022034719,461689330549653504) "DDDIDDDDDIDIIIII" (by decide +kernel)
  have h7 := route hp low t (205195258022034719,461689330549653504) (5066549580790981,11399736556781568) "IDDDIIDIRHOHHHOH" (by decide +kernel)
  have h8 := route hp low t (5066549580790981,11399736556781568) (6262062317567,14089640214528) "OHHHOHHHOOHHHHHH" (by decide +kernel)
  have h9 := route hp low t (6262062317567,14089640214528) (160489808068607,361102068154368) "IIIIOOOOOOOOOOOO" (by decide +kernel)
  have h10 := route hp low t (160489808068607,361102068154368) (592297667290202048,1332669751402954752) "OOOOOOOOOODDDDDD" (by decide +kernel)
  have h11 := route hp low t (592297667290202048,1332669751402954752) (5916296284641164662,13311666640442621952) "IDDIDDIIDDIIDIID" (by decide +kernel)
  have h12 := route hp low t (5916296284641164662,13311666640442621952) (1595598326379602334499,3590096234354105647104) "DDDIDDDIDIDDDDII" (by decide +kernel)
  have h13 := route hp low t (1595598326379602334499,3590096234354105647104) (13835058055282162192,31128880624384868352) "DIIIIIIDIIDIRHOH" (by decide +kernel)
  have h14 := route hp low t (13835058055282162192,31128880624384868352) (153896443516551152,346266997912240128) "HHHHOHOHOOHOHHHO" (by decide +kernel)
  have h15 := route hp low t (153896443516551152,346266997912240128) (54043195528445909,121597189939003392) "HHHHIIIIIDDDDDDI" (by decide +kernel)
  have h16 := route hp low t (54043195528445909,121597189939003392) (1641562064176544485,3693514644397228032) "DDDDIDGOHOOHOHHH" (by decide +kernel)
  have h17 := route hp low t (1641562064176544485,3693514644397228032) (54780521154084821,123256172596690944) "OHHHOOHOHHOHOOHH" (by decide +kernel)
  have h18 := route hp low t (54780521154084821,123256172596690944) (33397665693695,75144747810816) "OHHHHHHIIIIIIIII" (by decide +kernel)
  have h19 := route hp low t (33397665693695,75144747810816) (1925877696823295,4333224817852416) "IIIOOOOOOOOOOOOO" (by decide +kernel)
  have h20 := route hp low t (1925877696823295,4333224817852416) (5916296284641164392,13311666640442621952) "OOODDDDDDIDDIDDD" (by decide +kernel)
  have h21 := route hp low t (5916296284641164392,13311666640442621952) (4786794979138806785072,10770288703062316941312) "DDDDDIIDDDIIDDDD" (by decide +kernel)
  have h22 := route hp low t (4786794979138806785072,10770288703062316941312) (5312662293228350039225,11953490159763789447168) "IDDIIIIIDDIDIIDI" (by decide +kernel)
  have h23 := route hp low t (5312662293228350039225,11953490159763789447168) (4377498837804121432,9849372385059274752) "RHOHHHHOHOHHHOOH" (by decide +kernel)
  have h24 := route hp low t (4377498837804121432,9849372385059274752) (146081389744226282,328683126924509184) "HHHOOHOHOHOOHOHH" (by decide +kernel)
  have h25 := route hp low t (146081389744226282,328683126924509184) (118747255799807,267181325549568) "HOHHHHIIIIIIIIII" (by decide +kernel)
  have h26 := route hp low t (118747255799807,267181325549568) (91197892454252312,205195258022068224) "IOOOODDDDDDIIDDD" (by decide +kernel)
  have h27 := route hp low t (91197892454252312,205195258022068224) (46693320936577183397,105059972107298930688) "IDDDIDIDDDIDGOHO" (by decide +kernel)
  have h28 := route hp low t (46693320936577183397,105059972107298930688) (4674604471815229802,10517860061584293888) "OHHHOOOOOOHOHHHH" (by decide +kernel)
  have h29 := route hp low t (4674604471815229802,10517860061584293888) (17332899271409620,38999023360671744) "HOHHHHOHOHHOOHHH" (by decide +kernel)
  have h30 := route hp low t (17332899271409620,38999023360671744) (10567230160895,23776267862016) "HHOHHHHIIIIIIIII" (by decide +kernel)
  have h31 := route hp low t (10567230160895,23776267862016) (105553116266324,237494511599616) "IIIIIIIDDDDDDIDD" (by decide +kernel)
  have h32 := route hp low t (105553116266324,237494511599616) (9618527719768772,21641687369515008) "DDDDIDGOHOOHOOHH" (by decide +kernel)
  have h33 := route hp low t (9618527719768772,21641687369515008) (35664401792966,80244904034304) "HHOHOHHHOHOOHHHH" (by decide +kernel)
  have h34 := route hp low t (35664401792966,80244904034304) (36691771391,82556485632) "HOOHHHHHHIIIIIII" (by decide +kernel)
  have h35 := route hp low t (36691771391,82556485632) (3298534882640,7421703487488) "IIIIIDDDDDDIDDDD" (by decide +kernel)
  have h36 := route hp low t (3298534882640,7421703487488) (1174136684299,2641807540224) "IDGOHOOHOHHHOHHH" (by decide +kernel)
  have h37 := route hp low t (1174136684299,2641807540224) (39182082040,88159684608) "OOHOHHOHOOHHOHHH" (by decide +kernel)
  have h38 := route hp low t (39182082040,88159684608) (37748735,84934656) "HHHIIIIIIIIIIII" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33.trans (h34.trans (h35.trans (h36.trans (h37.trans (h38))))))))))))))))))))))))))))))))))))))

private theorem phase2 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P) (t : ℕ) :
    P (37748735+169869312*t) ↔ P (18874367+84934656*t) := by
  have h0 := route hp low t (37748735,169869312) (78364164080,352638738432) "OOOOOOOOOOOODDDD" (by decide +kernel)
  have h1 := route hp low t (78364164080,352638738432) (2348273368598,10567230160896) "DDIDDIIDIDDIDIID" (by decide +kernel)
  have h2 := route hp low t (2348273368598,10567230160896) (1649267441320,7421703487488) "DDIDDDIDIIDIRHOH" (by decide +kernel)
  have h3 := route hp low t (1649267441320,7421703487488) (55037657087,247669456896) "HHHOHHHHHHOOOOOO" (by decide +kernel)
  have h4 := route hp low t (55037657087,247669456896) (36150980669567,162679413013056) "OOOOOOOOOOOOOOOO" (by decide +kernel)
  have h5 := route hp low t (36150980669567,162679413013056) (12339534735212441,55527906308456448) "OOODDDDDDIDDIIDI" (by decide +kernel)
  have h6 := route hp low t (12339534735212441,55527906308456448) (123256172596689910,554652776685109248) "DDIDIDDIIDIIDIID" (by decide +kernel)
  have h7 := route hp low t (123256172596689910,554652776685109248) (3693514644397197038,16620815899787526144) "DDDIIDIDDIDDIIID" (by decide +kernel)
  have h8 := route hp low t (3693514644397197038,16620815899787526144) (4611686018427349205,20752587082923245568) "DDIDDDDIIDIIDIRH" (by decide +kernel)
  have h9 := route hp low t (4611686018427349205,20752587082923245568) (17099604835172210,76948221758275584) "OHHHHHHOHHHHOOHO" (by decide +kernel)
  have h10 := route hp low t (17099604835172210,76948221758275584) (84537841287167,380420285792256) "HOHOOHOHHHOHHHHI" (by decide +kernel)
  have h11 := route hp low t (84537841287167,380420285792256) (190210142896127,855945643032576) "IIIIIIIOOOOOOOOO" (by decide +kernel)
  have h12 := route hp low t (190210142896127,855945643032576) (222111625233825788,999502313552216064) "OOOOOOOOOOOOOODD" (by decide +kernel)
  have h13 := route hp low t (222111625233825788,999502313552216064) (59902499881991797690,269561249468963094528) "DDDDIDDIDDIIDDID" (by decide +kernel)
  have h14 := route hp low t (59902499881991797690,269561249468963094528) (199449790797450310066,897524058588526411776) "DIIIIIIDDDDIIDID" (by decide +kernel)
  have h15 := route hp low t (199449790797450310066,897524058588526411776) (1992248359960631537942,8965117619822842085376) "DDDIIIDIIDDIDIID" (by decide +kernel)
  have h16 := route hp low t (1992248359960631537942,8965117619822842085376) (6566248256706183050,29548117155177824256) "IRHOHHHHOHOHOHOO" (by decide +kernel)
  have h17 := route hp low t (6566248256706183050,29548117155177824256) (5066549580791807,22799473113563136) "HOHHHOHHHHIIIIII" (by decide +kernel)
  have h18 := route hp low t (5066549580791807,22799473113563136) (110680464442257287680,498062089990157893632) "DDDDDDIDDDDDDDDD" (by decide +kernel)
  have h19 := route hp low t (110680464442257287680,498062089990157893632) (4254928870345605846488,19147179916555230117888) "DIDGOHOOHOOHOOHO" (by decide +kernel)
  have h20 := route hp low t (4254928870345605846488,19147179916555230117888) (425973332494163817733,1916879996223737561088) "HHHOOHOOHHOOHOOH" (by decide +kernel)
  have h21 := route hp low t (425973332494163817733,1916879996223737561088) (1579460446107205318,7107572007482425344) "OHHHOHOHHHHOOHHH" (by decide +kernel)
  have h22 := route hp low t (1579460446107205318,7107572007482425344) (1542441841901567,6940988288557056) "HOOHHHHHOHHHHIII" (by decide +kernel)
  have h23 := route hp low t (1542441841901567,6940988288557056) (2348273369087,10567230160896) "IIIIIIIIIIIIIIII" (by decide +kernel)
  have h24 := route hp low t (2348273369087,10567230160896) (211106232532304,949978046398464) "IIIIIDDDDDDIDDDD" (by decide +kernel)
  have h25 := route hp low t (211106232532304,949978046398464) (75144747810571,338151365148672) "IDGOHOOHOHHHOHHH" (by decide +kernel)
  have h26 := route hp low t (75144747810571,338151365148672) (2507653251064,11284439629824) "OOHOHHOHOOHHOHHH" (by decide +kernel)
  have h27 := route hp low t (2507653251064,11284439629824) (3623878655,16307453952) "HHHIIIIIIIIIIIIO" (by decide +kernel)
  have h28 := route hp low t (3623878655,16307453952) (25048249268896,112717121716224) "OOOODDDDDDIDDDDD" (by decide +kernel)
  have h29 := route hp low t (25048249268896,112717121716224) (10133099161026713,45598946227126272) "DIDIDDDIIIDDDIDG" (by decide +kernel)
  have h30 := route hp low t (10133099161026713,45598946227126272) (338151365130088,1521681143169024) "OHOOHHOHOHOHHHOH" (by decide +kernel)
  have h31 := route hp low t (338151365130088,1521681143169024) (3761479876402,16926659444736) "HHHOHHOHOOHHOHOH" (by decide +kernel)
  have h32 := route hp low t (3761479876402,16926659444736) (8264970431,37192366944) "HOHOOHHOHHHHHHII" (by decide +kernel)
  have h33 := route hp low t (8264970431,37192366944) (18874367,84934656) "IIIIIIIIIIIIIII" (by decide +kernel)
  exact h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans (h18.trans (h19.trans (h20.trans (h21.trans (h22.trans (h23.trans (h24.trans (h25.trans (h26.trans (h27.trans (h28.trans (h29.trans (h30.trans (h31.trans (h32.trans (h33)))))))))))))))))))))))))))))))))

private theorem linear_half {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (u : ℕ) (unit : u%3≠0) : P (18874368*u-1) ↔ P (9437184*u-1) := by
  have rem : u%9%3=u%3 := Nat.mod_mod_of_dvd _ (by decide)
  have cases : u%9=1 ∨ u%9=2 ∨ u%9=4 ∨ u%9=5 ∨ u%9=7 ∨ u%9=8 := by omega
  rcases cases with h | h | h | h | h | h
  · have ue : u=1+9*(u/9) := by omega
    have e1 : 18874368*u-1=18874367+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=9437183+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase1 hp low (u/9)
  · have ue : u=2+9*(u/9) := by omega
    have e1 : 18874368*u-1=37748735+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=18874367+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase2 hp low (u/9)
  · have ue : u=4+9*(u/9) := by omega
    have e1 : 18874368*u-1=75497471+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=37748735+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase4 hp low (u/9)
  · have ue : u=5+9*(u/9) := by omega
    have e1 : 18874368*u-1=94371839+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=47185919+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase5 hp low (u/9)
  · have ue : u=7+9*(u/9) := by omega
    have e1 : 18874368*u-1=132120575+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=66060287+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase7 hp low (u/9)
  · have ue : u=8+9*(u/9) := by omega
    have e1 : 18874368*u-1=150994943+169869312*(u/9) := by omega
    have e2 : 9437184*u-1=75497471+84934656*(u/9) := by omega
    rw [e1,e2]
    exact phase8 hp low (u/9)

theorem upper_half {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (g : ℕ) (div : 2^20∣g) (unit : g%3≠0) : X P g ↔ X P (g/2) := by
  obtain ⟨u,rfl⟩ := div
  have um : u%3≠0 := by intro h; apply unit; rw [Nat.mul_mod,h]; simp
  unfold X
  have h := linear_half hp low u um
  have quotient : (2^20*u)/2=2^19*u := by
    rw [show (2:ℕ)^20=2*2^19 by norm_num, Nat.mul_assoc]
    simp
  rw [quotient]
  simpa [←Nat.mul_assoc] using h

private theorem two_mod_three (a : ℕ) : (2^a)%3=1 ∨ (2^a)%3=2 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h | h <;> simp [h]
private theorem free_mul (a u : ℕ) (hu : u%3≠0) : (2^a*u)%3≠0 := by
  have um : u%3=1 ∨ u%3=2 := by omega
  rcases two_mod_three a with h | h <;> rcases um with r | r <;> rw [Nat.mul_mod,h,r] <;> decide

private theorem iter_linear {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (D u : ℕ) (unit : u%3≠0) : X P (2^(19+D)*u) ↔ X P (2^19*u) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have div : 2^20 ∣ 2^(19+(D+1))*u := by
      rw [show 19+(D+1)=20+D by omega,pow_add]
      exact ⟨2^D*u,by ring⟩
    have lab := upper_half hp low _ div (free_mul _ u unit)
    have quotient : (2^(19+(D+1))*u)/2=2^(19+D)*u := by
      rw [show 19+(D+1)=(19+D)+1 by omega,pow_succ]
      have e : 2^(19+D)*2*u=2*(2^(19+D)*u) := by ring
      rw [e]
      simp
    rw [quotient] at lab
    exact lab.trans ih

theorem upper_iterated {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (g D : ℕ) (div : 2^(19+D) ∣ g) (unit : g%3≠0) :
    X P g ↔ X P (g/2^D) := by
  obtain ⟨u,rfl⟩ := div
  have um : u%3≠0 := by intro h; apply unit; rw [Nat.mul_mod,h]; simp
  have quotient : (2^(19+D)*u)/2^D=2^19*u := by
    rw [pow_add]
    have e : 2^19*2^D*u=2^D*(2^19*u) := by ring
    rw [e]
    simp
  rw [quotient]
  exact iter_linear hp low D u um

#print axioms upper_half
#print axioms upper_iterated
end CollatzConjecture.PhysicalUpperSixLow0

namespace CollatzConjecture.PhysicalHigh25
open TriplingAffineRoute TriplingTowerForkRoute
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
set_option maxHeartbeats 2000000
abbrev Q := PositiveCycleGrowth881.Q
abbrev Low02 := PositiveCycleGrowth881.Low02
abbrev Low0 := PositiveCycleGrowth881.Low0

private theorem lower_entry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (div : 8∣17+243*k) : P (10+144*k) ↔ P (1+(17+243*k)/8) := by
  obtain ⟨u,hu⟩ := div
  have km : k%8=5 := by omega
  let t := k/8
  have ke : k=5+8*t := by dsimp [t]; omega
  have h := plain hp (730,1152) (155,243) (digits "HOHHOHO") (by decide +kernel) t
  simp only [value] at h
  have e1 : 10+144*k=730+1152*t := by omega
  have e2 : 1+(17+243*k)/8=155+243*t := by omega
  rw [e1,e2]
  exact h

private theorem upper_entry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) : P (9*(10+144*k)-1) ↔ P (9*(17+243*k)-1) := by
  have h := plain hp (89,1296) (152,2187) (digits "OHOO") (by decide +kernel) k
  simp only [value] at h
  have e1 : 9*(10+144*k)-1=89+1296*k := by omega
  have e2 : 9*(17+243*k)-1=152+2187*k := by omega
  rw [e1,e2]
  exact h

private theorem two_mod_three (a : ℕ) : (2^a)%3=1 ∨ (2^a)%3=2 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h | h <;> simp [h]
private theorem free_mul (a u : ℕ) (hu : u%3≠0) : (2^a*u)%3≠0 := by
  have um : u%3=1 ∨ u%3=2 := by omega
  rcases two_mod_three a with h | h <;> rcases um with r | r <;> rw [Nat.mul_mod,h,r] <;> decide

theorem upper_expansion {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (f D : ℕ) (div : 2^20∣f) (unit : f%3≠0) :
    P (9*f-1) ↔ P (9*(2^D*f)-1) := by
  obtain ⟨u,rfl⟩ := div
  have um : u%3≠0 := by intro h; apply unit; rw [Nat.mul_mod,h]; simp
  have lowU : PhysicalUpperSixLow0.Low0 P := low
  have lab := PhysicalUpperSixLow0.upper_iterated hp lowU (2^(19+D)*u) D
    (dvd_mul_right _ _) (free_mul _ u um)
  have quotient : (2^(19+D)*u)/2^D=2^19*u := by
    rw [pow_add]
    have e : 2^19*2^D*u=2^D*(2^19*u) := by ring
    rw [e]
    simp
  rw [quotient] at lab
  unfold PhysicalUpperSixLow0.X at lab
  have e1 : 18*(2^(19+D)*u)=9*(2^D*(2^20*u)) := by rw [pow_add]; norm_num; ring
  have e2 : 18*(2^19*u)=9*(2^20*u) := by norm_num; ring
  rw [e1,e2] at lab
  exact lab.symm

theorem lower_expansion {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (f s : ℕ) (div : 2^25∣f) :
    P (1+f/8) ↔ P (1+(2^(324*s)*f)/8) := by
  obtain ⟨u,rfl⟩ := div
  have lab := (PositiveCycleGrowth881.quarters hp low 0 (81*s) u).symm
  have e : 22+0+4*(81*s)=22+324*s := by omega
  rw [e] at lab
  have q1 : (2^25*u)/8=2^22*u := by norm_num; omega
  have q2 : (2^(324*s)*(2^25*u))/8=2^(22+324*s)*u := by
    have e : 2^(324*s)*(2^25*u)=8*(2^(22+324*s)*u) := by rw [pow_add]; norm_num; ring
    rw [e]
    simp
  rw [q1,q2]
  simpa using lab

theorem high25 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low02 P) (k : ℕ) (height : 2^25∣17+243*k) : Q P (10+144*k) := by
  let f := 17+243*k
  have fp : f%243=17 := by dsimp [f]; omega
  have fu : f%3≠0 := by dsimp [f]; omega
  have low0 : Low0 P := fun c hc hh => low c hc (Or.inl hh)
  obtain ⟨s,spos,sbound,phase⟩ := PhysicalTernaryPhase881.phase_selection f fp
  let F := 2^(324*s)*f
  let k' := 881+2187*(F/531441)
  have eqF : F=17+243*k' := by dsimp [k']; change F%531441=214100 at phase; omega
  have hF : 2^31∣17+243*k' := by
    rw [←eqF]
    dsimp [F]
    have e : 324*s=31+(324*s-31) := by omega
    rw [e,pow_add]
    exact ⟨2^(324*s-31)*f,by ring⟩
  have kp : k'%2187=881 := by dsimp [k']; omega
  have target := PositiveCycleGrowth881.old881_from_residues hp low k' kp hF
  have left := lower_entry hp k (dvd_trans (by decide : 8∣2^25) height)
  have lower := lower_expansion hp low0 f s height
  have targetLeft := lower_entry hp k' (dvd_trans (by decide : 8∣2^31) hF)
  rw [←eqF] at targetLeft
  have upper := upper_expansion hp low0 f (324*s) (dvd_trans (by decide : 2^20∣2^25) height) fu
  have targetRight := upper_entry hp k'
  rw [←eqF] at targetRight
  have right := upper_entry hp k
  unfold Q PositiveCycleGrowth881.Q at target ⊢
  exact left.trans (lower.trans (targetLeft.symm.trans (target.trans (targetRight.trans (upper.symm.trans right.symm)))))

#print axioms lower_expansion
#print axioms upper_expansion
#print axioms high25
end CollatzConjecture.PhysicalHigh25
