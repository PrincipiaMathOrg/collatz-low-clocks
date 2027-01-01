import Collatz.Community.Ledger.ThreeRow314Height41Classes

/-! # Row 314 at the original Three wallet: own height 40, every physical cofactor

Row-314 parent `b = 82 + 288h` with `46 + 162h = 2^40 n`.  The soundness of one certified
cofactor class is @DreamingOfClouds's `ThreeRow314Height41.class_sound`, whose statement is
parametric in the height `a`, so it is reused here at `a = 40` with no change: a class
`n = r (mod 2^t*81)` carries a list of bottom helpers `(c, S, E)` standing for
`c + 2^S 3^E m`, each bought from `TriplingAgreementBelowWith rank P (82 + 288h)` at the
ORIGINAL rank through `rank_bottom`, and `walk` joins the forced-orbit node of `b` to the
node of `9b - 1`.  The table is checked by `decide +kernel`.  Format, checker and the whole
soundness chain (`arm`, `botRes`, `okH`, `walk`, `class_sound`): @DreamingOfClouds,
`ThreeRow314Height41Classes`.

Two things are new here.  First the PHYSICAL congruence: `46 + 162h = 2^40 n` forces
`n = 40 (mod 81)` (multiply by `22`, the inverse of `2^40` mod `81`), which is what makes the
helpers with ternary exponent `0` or `1` equal to `1 mod 9` for every cofactor of the row;
without it the certificates below are not legal.  Second the table is EXHAUSTIVE: writing
`n = 40 + 81q`, the 128 classes are an exact partition of the odd cofactors (`q` odd), proved
by a binary refinement tree on `q` down to depth 22, so the callback holds at EVERY parent of
own height 40, not on a slice.  Certificates: wmid's 2-adic cofactor splits with negative
centres allowed (note n-472938306b); the physical-congruence step is wphys's
(`ThreeSplit314A38`, `ThreeSplit303A41`). -/

namespace CollatzConjecture.ThreeRow314Height40
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height41

/-- One dyadic refinement step; the two moduli and the two residues are given, so every
side condition of a tree node is one closed numeral fact. -/
theorem sp (q M r M2 r2 : ℕ) (hn : 0 < M ∧ M2 = M*2 ∧ r2 = r + M) (h : q % M = r) :
    q % M2 = r ∨ q % M2 = r2 := by
  obtain ⟨hM, hM2, hr2⟩ := hn
  have h1 : q % M2 % M = r := by rw [hM2, Nat.mod_mul_right_mod]; exact h
  have h2 : q % M2 < M2 := Nat.mod_lt q (by omega)
  obtain ⟨d, hd⟩ : ∃ d, q % M2 / M = d := ⟨_, rfl⟩
  have h4 : M * d + r = q % M2 := by rw [← hd, ← h1]; exact Nat.div_add_mod _ _
  have h5 : d < 2 := by
    by_contra hcon
    have h6 : M * 2 ≤ M * d := Nat.mul_le_mul_left M (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, M * d = Y := ⟨_, rfl⟩
    rw [hY] at h4 h6
    omega
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · left; omega
  · right; omega

/-- A leaf of the tree, in the shape `class_sound` wants: on `q = tau (mod M)` the cofactor
`n = 40 + 81q` is `n = r + M*81*(q/M)` with `r = 40 + 81*tau`. -/
theorem mk (n q tau r M : ℕ) (hr : r = 40 + 81*tau) (hq : n = 40 + 81*q)
    (hc : q % M = tau) : n = r + M*81*(q/M) := by
  subst hr
  have e1 : M*81*(q/M) = 81*(M*(q/M)) := by ring
  have e2 : M*(q/M) + q % M = q := Nat.div_add_mod q M
  rw [hc] at e2
  obtain ⟨Y, hY⟩ : ∃ Y, M*(q/M) = Y := ⟨_, rfl⟩
  rw [hY] at e1 e2
  rw [e1]
  omega

/-! ## The 128 certified classes.  `cN` is the helper list of the class `q = tau (mod 2^t)`,
i.e. `n = r (mod 2^t*81)`, and `kN : check 40 t r cN = true` by `decide +kernel`. -/

def c0 : List (ℕ × ℕ × ℕ) := [(1955283861403,33,5),(927996051412,24,10)]
theorem k0 : check 40 3 607 c0 = true := by decide +kernel
def c1 : List (ℕ × ℕ × ℕ) := [(317071665660052,41,5),(13211319402676,38,4),(412853731156,33,4)]
theorem k1 : check 40 4 769 c1 = true := by decide +kernel
def c2 : List (ℕ × ℕ × ℕ) := [(1435687307968852,43,5),(16824460640788,35,6),(934692257620,34,4)]
theorem k2 : check 40 5 1741 c2 = true := by decide +kernel
def c3 : List (ℕ × ℕ × ℕ) := [(466742685991051,44,5),(155580895330363,44,4),(71046718954804,8,26)]
theorem k3 : check 40 5 283 c3 = true := by decide +kernel
def c4 : List (ℕ × ℕ × ℕ) := [(550443008655451,42,6),(111716572208059,8,26),(529619305282651,15,23),(495958087434322,26,16),(557952848363611,23,18)]
theorem k4 : check 40 5 445 c4 = true := by decide +kernel
def c5 : List (ℕ × ℕ × ℕ) := [(1452592299245716,43,5),(45393509350900,38,5),(2127820750804,32,6)]
theorem k5 : check 40 6 3523 c5 = true := by decide +kernel
def c6 : List (ℕ × ℕ × ℕ) := [(1535467988189323,45,5),(511822662729787,45,4),(233726131967860,9,26)]
theorem k6 : check 40 6 931 c6 = true := by decide +kernel
def c7 : List (ℕ × ℕ × ℕ) := [(992906852696308,28,14),(2203971057877042,45,4),(3971627410784347,30,14)]
theorem k7 : check 40 6 4009 c7 = true := by decide +kernel
def c8 : List (ℕ × ℕ × ℕ) := [(823983033286747,37,9),(2227266271936747,21,20),(879907662987355,26,16)]
theorem k8 : check 40 6 1579 c8 = true := by decide +kernel
def c9 : List (ℕ × ℕ × ℕ) := [(256718785215988,40,5),(171145856810683,41,4)]
theorem k9 : check 40 6 4981 c9 = true := by decide +kernel
def c10 : List (ℕ × ℕ × ℕ) := [(15428896916766859,46,5),(15428896916767003,46,5)]
theorem k10 : check 40 7 9355 c10 = true := by decide +kernel
def c11 : List (ℕ × ℕ × ℕ) := [(4124405554741396,44,5),(128887673585140,39,5),(6041609699284,33,6)]
theorem k11 : check 40 7 10003 c11 = true := by decide +kernel
def c12 : List (ℕ × ℕ × ℕ) := [(139826955288052,41,5),(14747374190539,33,8),(2015781709676635,29,15)]
theorem k12 : check 40 7 2713 c12 = true := by decide +kernel
def c13 : List (ℕ × ℕ × ℕ) := [(457104779378731,41,5),(38092064947867,39,4),(28569048710932,37,5)]
theorem k13 : check 40 7 8869 c13 = true := by decide +kernel
def c14 : List (ℕ × ℕ × ℕ) := [(544955361656923,29,13),(2721703595606443,44,5),(11625714382012660,35,12),(4138254777581659,24,18)]
theorem k14 : check 40 7 6601 c14 = true := by decide +kernel
def c15 : List (ℕ × ℕ × ℕ) := [(6879094499180683,46,5),(2902117991842459,40,8),(129128663089099,26,14)]
theorem k15 : check 40 7 4171 c15 = true := by decide +kernel
def c16 : List (ℕ × ℕ × ℕ) := [(8056254011277556,27,17)]
theorem k16 : check 40 7 4819 c16 = true := by decide +kernel
def c17 : List (ℕ × ℕ × ℕ) := [(189923453829163,41,5),(101406883184884,29,12),(3038775261265963,45,5),(6160468153466971,27,17),(4385723910036562,17,23),(4326693682544722,36,11),(4620351115100251,25,18)]
theorem k17 : check 40 7 3685 c17 = true := by decide +kernel
def c18 : List (ℕ × ℕ × ℕ) := [(13052290453733899,35,12),(5801017979437147,37,10),(620173420699474,10,25),(5506435035168859,29,15),(5156460426166354,40,8)]
theorem k18 : check 40 7 7411 c18 = true := by decide +kernel
def c19 : List (ℕ × ℕ × ℕ) := [(6478872266669716,47,4)]
theorem k19 : check 40 8 11785 c19 = true := by decide +kernel
def c20 : List (ℕ × ℕ × ℕ) := [(924672099089908,42,5),(104143071707083,23,15),(14794753585446955,46,5),(29993204651655259,28,17),(21352584170953819,18,23)]
theorem k20 : check 40 8 17941 c20 = true := by decide +kernel
def c21 : List (ℕ × ℕ × ℕ) := [(865521809490043,44,4),(649141357116916,42,5),(68464127508427,34,8),(8763408321085522,41,8)]
theorem k21 : check 40 8 12595 c21 = true := by decide +kernel
def c22 : List (ℕ × ℕ × ℕ) := [(8616322871066260,47,4),(25848968613200011,47,5),(12924484306599979,46,5),(26201632936034395,28,17)]
theorem k22 : check 40 8 15673 c22 = true := by decide +kernel
def c23 : List (ℕ × ℕ × ℕ) := [(450662328434836,45,5),(4694399254171,40,4),(3520799440660,38,5)]
theorem k23 : check 40 8 1093 c23 = true := by decide +kernel
def c24 : List (ℕ × ℕ × ℕ) := [(518207060312146,30,13),(3275580430615051,39,9),(5176225865662507,46,5),(10493692971319387,28,17),(7470607593839698,18,23),(7370055968882770,37,11),(6995795314212946,29,16),(7470607593839707,18,23)]
theorem k24 : check 40 8 6277 c24 = true := by decide +kernel
def c25 : List (ℕ × ℕ × ℕ) := [(9748545011659,28,12),(1558007976558763,48,4),(789632145948763,28,16)]
theorem k25 : check 40 8 1417 c25 = true := by decide +kernel
def c26 : List (ℕ × ℕ × ℕ) := [(3723029193425140,28,17),(1570652940976219,22,20),(1470826348019794,33,13),(1549512531247186,41,8)]
theorem k26 : check 40 8 2227 c26 = true := by decide +kernel
def c27 : List (ℕ × ℕ × ℕ) := [(273417618062836,42,5),(17088601128724,38,5),(3941659406499931,30,15)]
theorem k27 : check 40 8 5305 c27 = true := by decide +kernel
def c28 : List (ℕ × ℕ × ℕ) := [(14978461684727899,37,11),(15182816803347547,18,23)]
theorem k28 : check 40 8 12757 c28 = true := by decide +kernel
def c29 : List (ℕ × ℕ × ℕ) := [(10186696359892,24,13),(3256066246705435,45,5),(4884099370057819,44,6),(12362876530458859,39,10),(4400652827492434,28,16)]
theorem k29 : check 40 8 7897 c29 = true := by decide +kernel
def c30 : List (ℕ × ℕ × ℕ) := [(61651266236842123,48,5),(115857322394482,12,22),(1926602069901211,43,5)]
theorem k30 : check 40 9 37381 c30 = true := by decide +kernel
def c31 : List (ℕ × ℕ × ℕ) := [(297963356159899,41,5),(19069654794240043,47,5),(36696468718080091,21,22)]
theorem k31 : check 40 9 23125 c31 = true := by decide +kernel
def c32 : List (ℕ × ℕ × ℕ) := [(64323079492337803,48,5),(57956138930405620,32,15)]
theorem k32 : check 40 9 39001 c32 = true := by decide +kernel
def c33 : List (ℕ × ℕ × ℕ) := [(66520453480084,48,4),(89904012853339,31,15)]
theorem k33 : check 40 9 121 c33 = true := by decide +kernel
def c34 : List (ℕ × ℕ × ℕ) := [(23344556003033428,47,5),(2918069500379284,44,5),(15563037335355451,48,4),(21033823965806674,31,15),(22461412604110939,20,22)]
theorem k34 : check 40 9 28309 c34 = true := by decide +kernel
def c35 : List (ℕ × ℕ × ℕ) := [(8587928743280020,24,19),(8472338387434900,43,7),(573175053758386,9,26)]
theorem k35 : check 40 9 18265 c35 = true := by decide +kernel
def c36 : List (ℕ × ℕ × ℕ) := [(7085928480724,31,8),(2149923189424276,44,5),(17199385515393067,47,5),(34868082571739227,29,17)]
theorem k36 : check 40 9 20857 c36 = true := by decide +kernel
def c37 : List (ℕ × ℕ × ℕ) := [(6244951167861076,47,5),(780618895982740,44,5),(4163300778573883,48,4),(6008699623827538,20,22),(7121421776388187,25,19)]
theorem k37 : check 40 9 7573 c37 = true := by decide +kernel
def c38 : List (ℕ × ℕ × ℕ) := [(14176690611683419,47,6),(17031237872910427,33,15),(15138878109253714,36,13),(13640374961445970,20,23),(13456780541558866,39,11),(14370106955268187,28,18)]
theorem k38 : check 40 10 11461 c38 = true := by decide +kernel
def c39 : List (ℕ × ℕ × ℕ) := [(5766388731870868,49,4),(7793414800146523,32,15)]
theorem k39 : check 40 10 10489 c39 = true := by decide +kernel
def c40 : List (ℕ × ℕ × ℕ) := [(656683319689579,48,4),(1313366639378482,49,4),(2216306203951186,45,7),(2662570496360539,31,16),(2493344479445074,42,9),(2843282068135003,20,23)]
theorem k40 : check 40 10 2389 c40 = true := by decide +kernel
def c41 : List (ℕ × ℕ × ℕ) := [(28565861845434004,49,4),(85697585536303243,49,5),(42848792768151595,48,5),(86866780385968219,30,17)]
theorem k41 : check 40 10 51961 c41 = true := by decide +kernel
def c42 : List (ℕ × ℕ × ℕ) := [(72645953017873051,45,7),(129148360920662059,49,5),(261820732406759515,31,17),(186393861254421586,21,23),(196365549305069659,29,18)]
theorem k42 : check 40 11 156613 c42 = true := by decide +kernel
def c43 : List (ℕ × ℕ × ℕ) := [(12003217671979252,34,13),(59948397603323947,49,5),(121532578928787547,31,17)]
theorem k43 : check 40 11 72697 c43 = true := by decide +kernel
def c44 : List (ℕ × ℕ × ℕ) := [(154190087762999851,35,14),(115642565822251099,33,15)]
theorem k44 : check 40 11 155641 c44 = true := by decide +kernel
def c45 : List (ℕ × ℕ × ℕ) := [(5714508748159531,42,7),(162546026614358059,50,5),(329527370185703515,32,17)]
theorem k45 : check 40 12 197113 c45 = true := by decide +kernel
def c46 : List (ℕ × ℕ × ℕ) := [(51177976271734132,39,12),(31950158635728946,51,4),(76766964407599195,38,13),(71887856930390098,49,6),(69168281269902418,22,23),(68237301695643730,41,11),(72868641996275803,30,18)]
theorem k46 : check 40 12 58117 c46 = true := by decide +kernel
def c47 : List (ℕ × ℕ × ℕ) := [(69264561219303979,36,13),(230621464414388395,52,4),(374450965158578932,21,24)]
theorem k47 : check 40 12 209749 c47 = true := by decide +kernel
def c48 : List (ℕ × ℕ × ℕ) := [(13874148867834100,30,16),(54749631749292082,51,4),(92390003576930386,47,7),(88894815158064466,20,24),(87698323707789394,39,12),(83244893207003218,31,17)]
theorem k48 : check 40 12 99589 c48 = true := by decide +kernel
def c49 : List (ℕ × ℕ × ℕ) := [(43608537217106443,37,12),(163347570591006763,50,5),(331152329492398171,32,17),(235752000195271762,22,23),(232578865157898322,41,11),(248364247119298651,30,18)]
theorem k49 : check 40 12 198085 c49 = true := by decide +kernel
def c50 : List (ℕ × ℕ × ℕ) := [(468190564356979243,32,17),(346416668932570795,49,6),(281231533149366907,17,26),(249983585021659474,20,24),(246618898097504338,39,12),(263357192450801755,28,19)]
theorem k50 : check 40 12 280057 c50 = true := by decide +kernel
def c51 : List (ℕ × ℕ × ℕ) := [(192694322586450475,39,12),(247206054409235668,14,28),(411545394039619675,29,19),(243878752023478363,33,16),(289041483879678043,38,13),(270670763139268690,49,6),(260431069665696850,22,23),(256925763448602706,41,11),(274363596026413147,30,18)]
theorem k51 : check 40 12 218821 c51 = true := by decide +kernel
def c52 : List (ℕ × ℕ × ℕ) := [(139746005036827147,36,14),(36805532190767659,42,9),(132649528218550363,28,19),(117910691749822546,31,17)]
theorem k52 : check 40 12 141061 c52 = true := by decide +kernel
def c53 : List (ℕ × ℕ × ℕ) := [(22249107032113243,31,15),(375030215652407851,43,10),(200241963289018315,31,17)]
theorem k53 : check 40 12 239557 c53 = true := by decide +kernel
def c54 : List (ℕ × ℕ × ℕ) := [(16952943365849179,31,15),(47626375875525163,42,9),(135623546926792786,34,15),(162932023569339739,20,24)]
theorem k54 : check 40 12 182533 c54 = true := by decide +kernel
def c55 : List (ℕ × ℕ × ℕ) := [(23200436374732891,34,15)]
theorem k55 : check 40 12 31225 c55 = true := by decide +kernel
def c56 : List (ℕ × ℕ × ℕ) := [(54253889444118619,49,6),(11011237244082811,15,26),(41245567216975954,28,19),(46401263119097947,25,21),(52201421008985179,22,23)]
theorem k56 : check 40 12 43861 c56 = true := by decide +kernel
def c57 : List (ℕ × ℕ × ℕ) := [(277072252980167188,44,9),(145947524203544626,51,4),(246286447093481554,47,7),(249646598300565586,28,19),(263002177633517650,36,14),(236969231980614994,20,24),(233779713452015698,39,12),(221908087378280530,31,17)]
theorem k57 : check 40 12 265477 c57 = true := by decide +kernel
def c58 : List (ℕ × ℕ × ℕ) := [(360400081184097652,41,11),(168746997317107762,51,4),(284760557972619346,47,7),(288645621661237330,28,19),(304087568499081298,36,14)]
theorem k58 : check 40 12 306949 c58 = true := by decide +kernel
def c59 : List (ℕ × ℕ × ℕ) := [(156851518455152731,49,6),(31834202109753979,15,26),(119243613938319451,28,19)]
theorem k59 : check 40 12 126805 c59 = true := by decide +kernel
def c60 : List (ℕ × ℕ × ℕ) := [(57081760008283,13,22),(40499961053315131,51,4)]
theorem k60 : check 40 12 73669 c60 = true := by decide +kernel
def c61 : List (ℕ × ℕ × ℕ) := [(1545921791262811,32,15),(4575342761081524,51,4)]
theorem k61 : check 40 13 16645 c61 = true := by decide +kernel
def c62 : List (ℕ × ℕ × ℕ) := [(89215965047899,14,22),(63299434166878267,52,4),(85550726809387090,35,15),(91357148209047643,24,22)]
theorem k62 : check 40 13 115141 c62 = true := by decide +kernel
def c63 : List (ℕ × ℕ × ℕ) := [(52302918463781419,35,13),(522439272129626155,51,5),(1059134098891604059,33,17),(794350574168703067,31,18)]
theorem k63 : check 40 13 633541 c63 = true := by decide +kernel
def c64 : List (ℕ × ℕ × ℕ) := [(413708945215979611,48,7),(419353285893488731,29,19)]
theorem k64 : check 40 13 445945 c64 = true := by decide +kernel
def c65 : List (ℕ × ℕ × ℕ) := [(62261826000519700,31,16),(368542828613074987,51,5),(747141912006230107,33,17),(531900833840372818,23,23),(524741644646350930,42,11),(560356434004672603,31,18)]
theorem k65 : check 40 13 446917 c65 = true := by decide +kernel
def c66 : List (ℕ × ℕ × ℕ) := [(373268392150302811,50,6),(336320881470996571,34,16),(398602526187847771,39,13),(373268392150302802,50,6),(359147347547397202,23,23),(354313356611420242,42,11),(378360991654871131,31,18)]
theorem k66 : check 40 13 301765 c66 = true := by decide +kernel
def c67 : List (ℕ × ℕ × ℕ) := [(51618741908668507,32,15),(145013969038342699,43,9),(941813821289680084,14,29),(661465948560104530,23,23),(652562860672548946,42,11),(696853015767023707,31,18)]
theorem k67 : check 40 13 555781 c67 = true := by decide +kernel
def c68 : List (ℕ × ℕ × ℕ) := [(113104696897436203,37,14),(94147607273668651,51,5),(150806262529917010,39,13),(135878890932145234,23,23),(134050011137704018,42,11),(143148132010819675,31,18)]
theorem k68 : check 40 13 114169 c68 = true := by decide +kernel
def c69 : List (ℕ × ℕ × ℕ) := [(338775712330676779,40,12),(651919107300414292,14,29),(457863625429097554,23,23),(451700949774237778,42,11),(482358387283329115,31,18)]
theorem k69 : check 40 13 384709 c69 = true := by decide +kernel
def c70 : List (ℕ × ℕ × ℕ) := [(772437292521357403,51,6),(156771991303780987,17,26),(627087965215123954,19,26),(651743965564895314,46,9),(695978541352747099,35,16),(824863456418070619,40,13),(772437292521357394,51,6),(743215366180887643,24,23)]
theorem k70 : check 40 14 624469 c70 = true := by decide +kernel
def c71 : List (ℕ × ℕ × ℕ) := [(1097864147040731227,51,6),(1112842598280855643,32,18)]
theorem k71 : check 40 14 887557 c71 = true := by decide +kernel
def c72 : List (ℕ × ℕ × ℕ) := [(450216613908578395,51,6),(433184555958672475,24,23)]
theorem k72 : check 40 14 363973 c72 = true := by decide +kernel
def c73 : List (ℕ × ℕ × ℕ) := [(48539947410653428,32,16),(191546470430670898,53,4),(323234668851757138,49,7),(327644645021909074,30,19),(345172959364644946,38,14),(311006440391890258,22,24),(306820408324128850,41,12)]
theorem k73 : check 40 14 348421 c73 = true := by decide +kernel
def c74 : List (ℕ × ℕ × ℕ) := [(1598620588714228267,34,17),(998010963477133867,46,9),(1440383104598793940,18,27)]
theorem k74 : check 40 14 956245 c74 = true := by decide +kernel
def c75 : List (ℕ × ℕ × ℕ) := [(8882923839160114,43,7),(692296928412956884,16,28),(1024468300348784731,34,17),(729333389603773522,24,23),(768351225261588571,32,18)]
theorem k75 : check 40 14 612805 c75 = true := by decide +kernel
def c76 : List (ℕ × ℕ × ℕ) := [(2153273365399337515,34,17),(1076636682699669595,33,17),(1211216268037128274,30,19),(1362618301541769307,27,21),(1532945589234490459,24,23)]
theorem k76 : check 40 14 1288021 c76 = true := by decide +kernel
def c77 : List (ℕ × ℕ × ℕ) := [(731900065840219,15,22),(519288896438140987,53,4),(701831589792841810,36,15),(749465667420383323,25,22)]
theorem k77 : check 40 14 944581 c77 = true := by decide +kernel
def c78 : List (ℕ × ℕ × ℕ) := [(15393506386247803,50,4),(184722076634972203,52,5),(337416684370274251,18,27),(280863433253191771,32,18)]
theorem k78 : check 40 14 224005 c78 = true := by decide +kernel
def c79 : List (ℕ × ℕ × ℕ) := [(1270997645996851291,51,6),(1526919352182374491,37,15),(1222914779012275291,24,23)]
theorem k79 : check 40 14 1027525 c79 = true := by decide +kernel
def c80 : List (ℕ × ℕ × ℕ) := [(1503808819820493355,37,15),(556338040247681074,53,4),(938820442917961810,49,7),(903304107682092370,22,24),(891145967301034066,41,12)]
theorem k80 : check 40 14 1011973 c80 = true := by decide +kernel
def c81 : List (ℕ × ℕ × ℕ) := [(988854166216507483,51,6),(890973658156105819,35,16),(1055968780036866139,40,13),(988854166216507474,51,6),(951445014837599314,24,23),(1002345365425619035,32,18)]
theorem k81 : check 40 14 799429 c81 = true := by decide +kernel
def c82 : List (ℕ × ℕ × ℕ) := [(362046776477220955,51,6),(73480131841096315,17,26)]
theorem k82 : check 40 14 292693 c82 = true := by decide +kernel
def c83 : List (ℕ × ℕ × ℕ) := [(1520403373218592459,51,6),(4165794428382423892,16,29),(2925770572471606354,25,23),(2886390778844676178,44,11),(3082293277994778715,33,18)]
theorem k83 : check 40 15 2458309 c83 = true := by decide +kernel
def c84 : List (ℕ × ℕ × ℕ) := [(1246047346474075,16,22),(884080466255151163,54,4),(3024479959204626667,32,19)]
theorem k84 : check 40 15 1608133 c84 = true := by decide +kernel
def c85 : List (ℕ × ℕ × ℕ) := [(284506261548954283,51,5),(758683364130553906,54,4),(1367172057145540690,39,14),(1459963520008446043,28,21)]
theorem k85 : check 40 15 1380037 c85 = true := by decide +kernel
def c86 : List (ℕ × ℕ × ℕ) := [(89740220785750891,40,13),(74699170723659835,54,4),(143746481585774683,28,21),(134610331178631250,39,14),(151436622575960155,36,16),(179480441571508315,41,13),(168073134128234578,52,6),(161714791783996498,25,23),(159538170285785170,44,11),(170366200397955163,33,18)]
theorem k86 : check 40 15 135877 c86 = true := by decide +kernel
def c87 : List (ℕ × ℕ × ℕ) := [(860607129952714843,52,6),(1033894661795610715,38,15),(828049667485473883,25,23)]
theorem k87 : check 40 15 695749 c87 = true := by decide +kernel
def c88 : List (ℕ × ℕ × ℕ) := [(1399244682260643931,52,6),(1260742175946178651,36,16),(1494212949269545051,41,13),(1399244682260643922,52,6),(1346310126364400722,25,23),(1328189288239595602,44,11),(1418334947939450971,33,18)]
theorem k88 : check 40 15 1131205 c88 = true := by decide +kernel
def c89 : List (ℕ × ℕ × ℕ) := [(804282310357676146,54,4),(1547711322569957467,28,21),(1449342838876667986,39,14),(1630510693736251483,36,16),(1932457118502223963,41,13),(1809635198304780370,52,6),(1741175237891202130,25,23),(1717739660890865746,44,11),(1834324530453282907,33,18)]
theorem k89 : check 40 15 1462981 c89 = true := by decide +kernel
def c90 : List (ℕ × ℕ × ℕ) := [(2502169194129260635,52,6),(2407510113592679515,25,23)]
theorem k90 : check 40 15 2022853 c90 = true := by decide +kernel
def c91 : List (ℕ × ℕ × ℕ) := [(986678095266181234,54,4),(2220025714348916818,52,6),(2136040349418003538,25,23),(2250314112967114843,33,18)]
theorem k91 : check 40 15 1794757 c91 = true := by decide +kernel
def c92 : List (ℕ × ℕ × ℕ) := [(51477050900345995,40,12),(823632814405583092,44,12),(494737691831820379,29,21),(463293458103140434,40,14),(521205140366032987,37,16),(617724610804187227,42,13),(549088542937055314,45,11),(586355782911787099,34,18)]
theorem k92 : check 40 16 467653 c92 = true := by decide +kernel
def c93 : List (ℕ × ℕ × ℕ) := [(2527818601382019163,53,6),(513039905802373627,19,26)]
theorem k93 : check 40 16 2043589 c93 = true := by decide +kernel
def c94 : List (ℕ × ℕ × ℕ) := [(4964512290394079323,53,6),(4776700782753487963,26,23)]
theorem k94 : check 40 16 4013509 c94 = true := by decide +kernel
def c95 : List (ℕ × ℕ × ℕ) := [(231745989931695316,54,5)]
theorem k95 : check 40 16 281029 c95 = true := by decide +kernel
def c96 : List (ℕ × ℕ × ℕ) := [(1853058073581580402,55,4),(3169698472430862283,32,19),(3339270818692595794,40,14),(3565910781484720219,29,21)]
theorem k96 : check 40 16 3370693 c96 = true := by decide +kernel
def c97 : List (ℕ × ℕ × ℕ) := [(175421170336657627,53,4),(2368185799544930683,52,7),(948343934986223698,38,15),(1012709075104917595,27,22)]
theorem k97 : check 40 16 1276357 c97 = true := by decide +kernel
def c98 : List (ℕ × ℕ × ℕ) := [(1930793889262728907,52,6),(2786625596643906907,24,24),(4123677964665618523,42,13),(3665491524147216466,45,11),(3914272443022442587,34,18)]
theorem k98 : check 40 16 3121861 c98 = true := by decide +kernel
def c99 : List (ℕ × ℕ × ℕ) := [(2582641213215600754,55,4),(8835334439944716379,33,19),(1179374781503851003,19,26)]
theorem k99 : check 40 16 4697797 c99 = true := by decide +kernel
def c100 : List (ℕ × ℕ × ℕ) := [(1681388162040987739,53,6),(2019944042569138267,39,15),(1617779890539076699,26,23)]
theorem k100 : check 40 16 1359301 c100 = true := by decide +kernel
def c101 : List (ℕ × ℕ × ℕ) := [(605123852208435883,52,5),(1613663605889171515,55,4)]
theorem k101 : check 40 16 2935237 c101 = true := by decide +kernel
def c102 : List (ℕ × ℕ × ℕ) := [(664692402904105051,51,7),(798531528708587611,37,16)]
theorem k102 : check 40 16 716485 c102 = true := by decide +kernel
def c103 : List (ℕ × ℕ × ℕ) := [(4861914661383045211,53,6),(986762356496392699,19,26)]
theorem k103 : check 40 16 3930565 c103 = true := by decide +kernel
def c104 : List (ℕ × ℕ × ℕ) := [(3296102690227618036,34,18),(3906492077306806354,39,15),(4171629967319328859,28,22)]
theorem k104 : check 40 17 5257669 c104 = true := by decide +kernel
def c105 : List (ℕ × ℕ × ℕ) := [(39826097864441947,54,6),(38319444431871067,27,23)]
theorem k105 : check 40 17 32197 c105 = true := by decide +kernel
def c106 : List (ℕ × ℕ × ℕ) := [(65475505117200475,54,6),(55998679024263259,30,21)]
theorem k106 : check 40 17 52933 c106 = true := by decide +kernel
def c107 : List (ℕ × ℕ × ℕ) := [(2081536677504091,18,22),(1476866767207792699,56,4),(1894660940234834011,31,20),(4984425339326300395,53,7)]
theorem k107 : check 40 17 2686405 c107 = true := by decide +kernel
def c108 : List (ℕ × ℕ × ℕ) := [(17426299976354365867,56,5),(9431465051555861851,25,24)]
theorem k108 : check 40 17 10566085 c108 = true := by decide +kernel
def c109 : List (ℕ × ℕ × ℕ) := [(1674299816735143627,53,6),(2545714098660114523,33,19),(2681904564843577426,41,14),(2863928360992628827,30,21)]
theorem k109 : check 40 17 2707141 c109 = true := by decide +kernel
def c110 : List (ℕ × ℕ × ℕ) := [(10044304164125540596,34,19)]
theorem k110 : check 40 17 5340613 c110 = true := by decide +kernel
def c111 : List (ℕ × ℕ × ℕ) := [(1473716391516307666,55,4),(5595516924038479963,49,9),(5671858042960994395,30,21)]
theorem k111 : check 40 17 5361349 c111 = true := by decide +kernel
def c112 : List (ℕ × ℕ × ℕ) := [(10243264179372814450,57,4),(17521339069158064075,34,19),(18458694657220018258,42,14),(19711506452802822235,31,21)]
theorem k112 : check 40 18 18632389 c112 = true := by decide +kernel
def c113 : List (ℕ × ℕ × ℕ) := [(4349600379516743794,57,4),(1986264670048608763,21,26)]
theorem k113 : check 40 18 7911877 c113 = true := by decide +kernel
def c114 : List (ℕ × ℕ × ℕ) := [(9889198482923716699,55,6),(11880437850304413787,41,15),(9515082121075104859,28,23)]
theorem k114 : check 40 18 7994821 c114 = true := by decide +kernel
def c115 : List (ℕ × ℕ × ℕ) := [(20650478827563122932,39,16),(13766985885042081874,40,15),(14701366274700699739,29,22)]
theorem k115 : check 40 18 18528709 c115 = true := by decide +kernel
def c116 : List (ℕ × ℕ × ℕ) := [(23021694996336083035,55,6),(22150765689932749915,28,23)]
theorem k116 : check 40 18 18611653 c116 = true := by decide +kernel
def c117 : List (ℕ × ℕ × ℕ) := [(7267932938052825202,58,4),(3318934421451563515,22,26)]
theorem k117 : check 40 19 13220293 c117 = true := by decide +kernel
def c118 : List (ℕ × ℕ × ℕ) := [(9914847890176475227,56,6),(2012293376130697723,22,26)]
theorem k118 : check 40 19 8015557 c118 = true := by decide +kernel
def c119 : List (ℕ × ℕ × ℕ) := [(24299599860940751668,33,20),(25599578454324412498,41,15),(27337049843558344795,30,22)]
theorem k119 : check 40 19 34453957 c119 = true := by decide +kernel
def c120 : List (ℕ × ℕ × ℕ) := [(36179840917001207899,56,6),(28976554718804312146,43,14)]
theorem k120 : check 40 19 29249221 c120 = true := by decide +kernel
def c121 : List (ℕ × ℕ × ℕ) := [(178908477622580395,55,4),(4411765700858164564,20,29),(3438921450239557714,45,13),(3220352597206499410,56,6),(3098524058764581970,29,23),(3264288720344580187,37,18)]
theorem k121 : check 40 19 2603461 c121 = true := by decide +kernel
def c122 : List (ℕ × ℕ × ℕ) := [(83144579459990941810,60,4),(37968347957928387067,24,26)]
theorem k122 : check 40 21 151239109 c122 = true := by decide +kernel
def c123 : List (ℕ × ℕ × ℕ) := [(1368465655358029906,41,13),(49264763592889073746,43,15),(52608416981273634907,32,22)]
theorem k123 : check 40 21 66304453 c123 = true := by decide +kernel
def c124 : List (ℕ × ℕ × ℕ) := [(179703967378971820123,57,7),(259358431835477467090,29,25),(242874288248311775314,40,18),(230540828298202192978,32,23),(242874288248311775323,40,18)]
theorem k124 : check 40 22 193706437 c124 = true := by decide +kernel
def c125 : List (ℕ × ℕ × ℕ) := [(114888420648642670795,59,5),(248719722636797515099,30,24)]
theorem k125 : check 40 22 278641093 c125 = true := by decide +kernel
def c126 : List (ℕ × ℕ × ℕ) := [(22114009218023424091,57,7),(26566775112204288091,43,16),(24878260370276352082,54,9),(28369891196479872091,32,23)]
theorem k126 : check 40 22 23837125 c126 = true := by decide +kernel
def c127 : List (ℕ × ℕ × ℕ) := [(63856469157643023211,50,11),(80818343777641955410,44,15),(86303573164894021723,33,22)]
theorem k127 : check 40 22 108771781 c127 = true := by decide +kernel

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

set_option maxHeartbeats 1000000000 in
/-- **Row 314 at the original Three wallet, own height 40.**  For every parent
`b = 82 + 288k` whose cofactor has `46 + 162k = 2^40 n` with `n` odd, the callback at `b`
follows from `TriplingAgreementBelowWith rank P b`.  No height bound above 40, no rank
change, no new tariff. -/
theorem q314_a40 (k n : ℕ) (hn2 : n % 2 = 1) (h : 46 + 162*k = 2^40*n)
    (below : TriplingAgreementBelowWith rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨q, hq⟩ : ∃ q, n = 40 + 81*q := by
    have hlam : n + 81*(298632787791*n) = 22*(2^40*n) := by ring
    rw [← h] at hlam
    obtain ⟨X, hX⟩ : ∃ X, 298632787791*n = X := ⟨_, rfl⟩
    rw [hX] at hlam
    exact ⟨(n - 40)/81, by omega⟩
  have hc : q % 2^1 = 1 := by clear h below; omega
  rcases sp q (2^1) 1 (2^2) 3 (by decide) hc with hc | hc
  · rcases sp q (2^2) 1 (2^3) 5 (by decide) hc with hc | hc
    · rcases sp q (2^3) 1 (2^4) 9 (by decide) hc with hc | hc
      · rcases sp q (2^4) 1 (2^5) 17 (by decide) hc with hc | hc
        · rcases sp q (2^5) 1 (2^6) 33 (by decide) hc with hc | hc
          · rcases sp q (2^6) 1 (2^7) 65 (by decide) hc with hc | hc
            · rcases sp q (2^7) 1 (2^8) 129 (by decide) hc with hc | hc
              · rcases sp q (2^8) 1 (2^9) 257 (by decide) hc with hc | hc
                · exact class_sound hp 40 9 121 c33 k33 k n (q/2^9) h
                      (mk n q 1 121 (2^9) (by decide) hq hc) below
                · exact class_sound hp 40 9 20857 c36 k36 k n (q/2^9) h
                      (mk n q 257 20857 (2^9) (by decide) hq hc) below
              · rcases sp q (2^8) 129 (2^9) 385 (by decide) hc with hc | hc
                · rcases sp q (2^9) 129 (2^10) 641 (by decide) hc with hc | hc
                  · exact class_sound hp 40 10 10489 c39 k39 k n (q/2^10) h
                        (mk n q 129 10489 (2^10) (by decide) hq hc) below
                  · exact class_sound hp 40 10 51961 c41 k41 k n (q/2^10) h
                        (mk n q 641 51961 (2^10) (by decide) hq hc) below
                · rcases sp q (2^9) 385 (2^10) 897 (by decide) hc with hc | hc
                  · rcases sp q (2^10) 385 (2^11) 1409 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 385 (2^12) 2433 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 31225 c55 k55 k n (q/2^12) h
                            (mk n q 385 31225 (2^12) (by decide) hq hc) below
                      · exact class_sound hp 40 12 197113 c45 k45 k n (q/2^12) h
                            (mk n q 2433 197113 (2^12) (by decide) hq hc) below
                    · rcases sp q (2^11) 1409 (2^12) 3457 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 1409 (2^13) 5505 (by decide) hc with hc | hc
                        · exact class_sound hp 40 13 114169 c68 k68 k n (q/2^13) h
                              (mk n q 1409 114169 (2^13) (by decide) hq hc) below
                        · exact class_sound hp 40 13 445945 c64 k64 k n (q/2^13) h
                              (mk n q 5505 445945 (2^13) (by decide) hq hc) below
                      · exact class_sound hp 40 12 280057 c50 k50 k n (q/2^12) h
                            (mk n q 3457 280057 (2^12) (by decide) hq hc) below
                  · rcases sp q (2^10) 897 (2^11) 1921 (by decide) hc with hc | hc
                    · exact class_sound hp 40 11 72697 c43 k43 k n (q/2^11) h
                          (mk n q 897 72697 (2^11) (by decide) hq hc) below
                    · exact class_sound hp 40 11 155641 c44 k44 k n (q/2^11) h
                          (mk n q 1921 155641 (2^11) (by decide) hq hc) below
            · rcases sp q (2^7) 65 (2^8) 193 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 5305 c27 k27 k n (q/2^8) h
                    (mk n q 65 5305 (2^8) (by decide) hq hc) below
              · exact class_sound hp 40 8 15673 c22 k22 k n (q/2^8) h
                    (mk n q 193 15673 (2^8) (by decide) hq hc) below
          · rcases sp q (2^6) 33 (2^7) 97 (by decide) hc with hc | hc
            · exact class_sound hp 40 7 2713 c12 k12 k n (q/2^7) h
                  (mk n q 33 2713 (2^7) (by decide) hq hc) below
            · rcases sp q (2^7) 97 (2^8) 225 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 7897 c29 k29 k n (q/2^8) h
                    (mk n q 97 7897 (2^8) (by decide) hq hc) below
              · rcases sp q (2^8) 225 (2^9) 481 (by decide) hc with hc | hc
                · exact class_sound hp 40 9 18265 c35 k35 k n (q/2^9) h
                      (mk n q 225 18265 (2^9) (by decide) hq hc) below
                · exact class_sound hp 40 9 39001 c32 k32 k n (q/2^9) h
                      (mk n q 481 39001 (2^9) (by decide) hq hc) below
        · rcases sp q (2^5) 17 (2^6) 49 (by decide) hc with hc | hc
          · rcases sp q (2^6) 17 (2^7) 81 (by decide) hc with hc | hc
            · rcases sp q (2^7) 17 (2^8) 145 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 1417 c25 k25 k n (q/2^8) h
                    (mk n q 17 1417 (2^8) (by decide) hq hc) below
              · exact class_sound hp 40 8 11785 c19 k19 k n (q/2^8) h
                    (mk n q 145 11785 (2^8) (by decide) hq hc) below
            · exact class_sound hp 40 7 6601 c14 k14 k n (q/2^7) h
                  (mk n q 81 6601 (2^7) (by decide) hq hc) below
          · exact class_sound hp 40 6 4009 c7 k7 k n (q/2^6) h
                (mk n q 49 4009 (2^6) (by decide) hq hc) below
      · exact class_sound hp 40 4 769 c1 k1 k n (q/2^4) h
            (mk n q 9 769 (2^4) (by decide) hq hc) below
    · rcases sp q (2^3) 5 (2^4) 13 (by decide) hc with hc | hc
      · rcases sp q (2^4) 5 (2^5) 21 (by decide) hc with hc | hc
        · exact class_sound hp 40 5 445 c4 k4 k n (q/2^5) h
              (mk n q 5 445 (2^5) (by decide) hq hc) below
        · exact class_sound hp 40 5 1741 c2 k2 k n (q/2^5) h
              (mk n q 21 1741 (2^5) (by decide) hq hc) below
      · rcases sp q (2^4) 13 (2^5) 29 (by decide) hc with hc | hc
        · rcases sp q (2^5) 13 (2^6) 45 (by decide) hc with hc | hc
          · rcases sp q (2^6) 13 (2^7) 77 (by decide) hc with hc | hc
            · rcases sp q (2^7) 13 (2^8) 141 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 1093 c23 k23 k n (q/2^8) h
                    (mk n q 13 1093 (2^8) (by decide) hq hc) below
              · rcases sp q (2^8) 141 (2^9) 397 (by decide) hc with hc | hc
                · rcases sp q (2^9) 141 (2^10) 653 (by decide) hc with hc | hc
                  · exact class_sound hp 40 10 11461 c38 k38 k n (q/2^10) h
                        (mk n q 141 11461 (2^10) (by decide) hq hc) below
                  · rcases sp q (2^10) 653 (2^11) 1677 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 653 (2^12) 2701 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 653 (2^13) 4749 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 653 (2^14) 8845 (by decide) hc with hc | hc
                          · rcases sp q (2^14) 653 (2^15) 17037 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 653 (2^16) 33421 (by decide) hc with hc | hc
                              · rcases sp q (2^16) 653 (2^17) 66189 (by decide) hc with hc | hc
                                · exact class_sound hp 40 17 52933 c106 k106 k n (q/2^17) h
                                      (mk n q 653 52933 (2^17) (by decide) hq hc) below
                                · exact class_sound hp 40 17 5361349 c111 k111 k n (q/2^17) h
                                      (mk n q 66189 5361349 (2^17) (by decide) hq hc) below
                              · rcases sp q (2^16) 33421 (2^17) 98957 (by decide) hc with hc | hc
                                · exact class_sound hp 40 17 2707141 c109 k109 k n (q/2^17) h
                                      (mk n q 33421 2707141 (2^17) (by decide) hq hc) below
                                · rcases sp q (2^17) 98957 (2^18) 230029 (by decide) hc with hc | hc
                                  · rcases sp q (2^18) 98957 (2^19) 361101 (by decide) hc with hc | hc
                                    · exact class_sound hp 40 19 8015557 c118 k118 k n (q/2^19) h
                                          (mk n q 98957 8015557 (2^19) (by decide) hq hc) below
                                    · exact class_sound hp 40 19 29249221 c120 k120 k n (q/2^19) h
                                          (mk n q 361101 29249221 (2^19) (by decide) hq hc) below
                                  · exact class_sound hp 40 18 18632389 c112 k112 k n (q/2^18) h
                                        (mk n q 230029 18632389 (2^18) (by decide) hq hc) below
                            · exact class_sound hp 40 15 1380037 c85 k85 k n (q/2^15) h
                                  (mk n q 17037 1380037 (2^15) (by decide) hq hc) below
                          · rcases sp q (2^14) 8845 (2^15) 25229 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 8845 (2^16) 41613 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 716485 c102 k102 k n (q/2^16) h
                                    (mk n q 8845 716485 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 3370693 c96 k96 k n (q/2^16) h
                                    (mk n q 41613 3370693 (2^16) (by decide) hq hc) below
                            · rcases sp q (2^15) 25229 (2^16) 57997 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 2043589 c93 k93 k n (q/2^16) h
                                    (mk n q 25229 2043589 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 4697797 c99 k99 k n (q/2^16) h
                                    (mk n q 57997 4697797 (2^16) (by decide) hq hc) below
                        · exact class_sound hp 40 13 384709 c69 k69 k n (q/2^13) h
                              (mk n q 4749 384709 (2^13) (by decide) hq hc) below
                      · exact class_sound hp 40 12 218821 c51 k51 k n (q/2^12) h
                            (mk n q 2701 218821 (2^12) (by decide) hq hc) below
                    · rcases sp q (2^11) 1677 (2^12) 3725 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 1677 (2^13) 5773 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 1677 (2^14) 9869 (by decide) hc with hc | hc
                          · rcases sp q (2^14) 1677 (2^15) 18061 (by decide) hc with hc | hc
                            · exact class_sound hp 40 15 135877 c86 k86 k n (q/2^15) h
                                  (mk n q 1677 135877 (2^15) (by decide) hq hc) below
                            · exact class_sound hp 40 15 1462981 c89 k89 k n (q/2^15) h
                                  (mk n q 18061 1462981 (2^15) (by decide) hq hc) below
                          · exact class_sound hp 40 14 799429 c81 k81 k n (q/2^14) h
                                (mk n q 9869 799429 (2^14) (by decide) hq hc) below
                        · rcases sp q (2^13) 5773 (2^14) 13965 (by decide) hc with hc | hc
                          · rcases sp q (2^14) 5773 (2^15) 22157 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 5773 (2^16) 38541 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 467653 c92 k92 k n (q/2^16) h
                                    (mk n q 5773 467653 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 3121861 c98 k98 k n (q/2^16) h
                                    (mk n q 38541 3121861 (2^16) (by decide) hq hc) below
                            · exact class_sound hp 40 15 1794757 c91 k91 k n (q/2^15) h
                                  (mk n q 22157 1794757 (2^15) (by decide) hq hc) below
                          · rcases sp q (2^14) 13965 (2^15) 30349 (by decide) hc with hc | hc
                            · exact class_sound hp 40 15 1131205 c88 k88 k n (q/2^15) h
                                  (mk n q 13965 1131205 (2^15) (by decide) hq hc) below
                            · exact class_sound hp 40 15 2458309 c83 k83 k n (q/2^15) h
                                  (mk n q 30349 2458309 (2^15) (by decide) hq hc) below
                      · rcases sp q (2^12) 3725 (2^13) 7821 (by decide) hc with hc | hc
                        · exact class_sound hp 40 13 301765 c66 k66 k n (q/2^13) h
                              (mk n q 3725 301765 (2^13) (by decide) hq hc) below
                        · exact class_sound hp 40 13 633541 c63 k63 k n (q/2^13) h
                              (mk n q 7821 633541 (2^13) (by decide) hq hc) below
                · rcases sp q (2^9) 397 (2^10) 909 (by decide) hc with hc | hc
                  · rcases sp q (2^10) 397 (2^11) 1421 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 397 (2^12) 2445 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 397 (2^13) 4493 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 397 (2^14) 8589 (by decide) hc with hc | hc
                          · rcases sp q (2^14) 397 (2^15) 16781 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 397 (2^16) 33165 (by decide) hc with hc | hc
                              · rcases sp q (2^16) 397 (2^17) 65933 (by decide) hc with hc | hc
                                · exact class_sound hp 40 17 32197 c105 k105 k n (q/2^17) h
                                      (mk n q 397 32197 (2^17) (by decide) hq hc) below
                                · exact class_sound hp 40 17 5340613 c110 k110 k n (q/2^17) h
                                      (mk n q 65933 5340613 (2^17) (by decide) hq hc) below
                              · rcases sp q (2^16) 33165 (2^17) 98701 (by decide) hc with hc | hc
                                · exact class_sound hp 40 17 2686405 c107 k107 k n (q/2^17) h
                                      (mk n q 33165 2686405 (2^17) (by decide) hq hc) below
                                · rcases sp q (2^17) 98701 (2^18) 229773 (by decide) hc with hc | hc
                                  · exact class_sound hp 40 18 7994821 c114 k114 k n (q/2^18) h
                                        (mk n q 98701 7994821 (2^18) (by decide) hq hc) below
                                  · exact class_sound hp 40 18 18611653 c116 k116 k n (q/2^18) h
                                        (mk n q 229773 18611653 (2^18) (by decide) hq hc) below
                            · rcases sp q (2^15) 16781 (2^16) 49549 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 1359301 c100 k100 k n (q/2^16) h
                                    (mk n q 16781 1359301 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 4013509 c94 k94 k n (q/2^16) h
                                    (mk n q 49549 4013509 (2^16) (by decide) hq hc) below
                          · rcases sp q (2^14) 8589 (2^15) 24973 (by decide) hc with hc | hc
                            · exact class_sound hp 40 15 695749 c87 k87 k n (q/2^15) h
                                  (mk n q 8589 695749 (2^15) (by decide) hq hc) below
                            · exact class_sound hp 40 15 2022853 c90 k90 k n (q/2^15) h
                                  (mk n q 24973 2022853 (2^15) (by decide) hq hc) below
                        · rcases sp q (2^13) 4493 (2^14) 12685 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 363973 c72 k72 k n (q/2^14) h
                                (mk n q 4493 363973 (2^14) (by decide) hq hc) below
                          · exact class_sound hp 40 14 1027525 c79 k79 k n (q/2^14) h
                                (mk n q 12685 1027525 (2^14) (by decide) hq hc) below
                      · exact class_sound hp 40 12 198085 c49 k49 k n (q/2^12) h
                            (mk n q 2445 198085 (2^12) (by decide) hq hc) below
                    · rcases sp q (2^11) 1421 (2^12) 3469 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 1421 (2^13) 5517 (by decide) hc with hc | hc
                        · exact class_sound hp 40 13 115141 c62 k62 k n (q/2^13) h
                              (mk n q 1421 115141 (2^13) (by decide) hq hc) below
                        · exact class_sound hp 40 13 446917 c65 k65 k n (q/2^13) h
                              (mk n q 5517 446917 (2^13) (by decide) hq hc) below
                      · rcases sp q (2^12) 3469 (2^13) 7565 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 3469 (2^14) 11661 (by decide) hc with hc | hc
                          · rcases sp q (2^14) 3469 (2^15) 19853 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 3469 (2^16) 36237 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 281029 c95 k95 k n (q/2^16) h
                                    (mk n q 3469 281029 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 2935237 c101 k101 k n (q/2^16) h
                                    (mk n q 36237 2935237 (2^16) (by decide) hq hc) below
                            · exact class_sound hp 40 15 1608133 c84 k84 k n (q/2^15) h
                                  (mk n q 19853 1608133 (2^15) (by decide) hq hc) below
                          · exact class_sound hp 40 14 944581 c77 k77 k n (q/2^14) h
                                (mk n q 11661 944581 (2^14) (by decide) hq hc) below
                        · rcases sp q (2^13) 7565 (2^14) 15757 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 612805 c75 k75 k n (q/2^14) h
                                (mk n q 7565 612805 (2^14) (by decide) hq hc) below
                          · rcases sp q (2^14) 15757 (2^15) 32141 (by decide) hc with hc | hc
                            · rcases sp q (2^15) 15757 (2^16) 48525 (by decide) hc with hc | hc
                              · exact class_sound hp 40 16 1276357 c97 k97 k n (q/2^16) h
                                    (mk n q 15757 1276357 (2^16) (by decide) hq hc) below
                              · exact class_sound hp 40 16 3930565 c103 k103 k n (q/2^16) h
                                    (mk n q 48525 3930565 (2^16) (by decide) hq hc) below
                            · rcases sp q (2^15) 32141 (2^16) 64909 (by decide) hc with hc | hc
                              · rcases sp q (2^16) 32141 (2^17) 97677 (by decide) hc with hc | hc
                                · rcases sp q (2^17) 32141 (2^18) 163213 (by decide) hc with hc | hc
                                  · rcases sp q (2^18) 32141 (2^19) 294285 (by decide) hc with hc | hc
                                    · exact class_sound hp 40 19 2603461 c121 k121 k n (q/2^19) h
                                          (mk n q 32141 2603461 (2^19) (by decide) hq hc) below
                                    · rcases sp q (2^19) 294285 (2^20) 818573 (by decide) hc with hc | hc
                                      · rcases sp q (2^20) 294285 (2^21) 1342861 (by decide) hc with hc | hc
                                        · rcases sp q (2^21) 294285 (2^22) 2391437 (by decide) hc with hc | hc
                                          · exact class_sound hp 40 22 23837125 c126 k126 k n (q/2^22) h
                                                (mk n q 294285 23837125 (2^22) (by decide) hq hc) below
                                          · exact class_sound hp 40 22 193706437 c124 k124 k n (q/2^22) h
                                                (mk n q 2391437 193706437 (2^22) (by decide) hq hc) below
                                        · rcases sp q (2^21) 1342861 (2^22) 3440013 (by decide) hc with hc | hc
                                          · exact class_sound hp 40 22 108771781 c127 k127 k n (q/2^22) h
                                                (mk n q 1342861 108771781 (2^22) (by decide) hq hc) below
                                          · exact class_sound hp 40 22 278641093 c125 k125 k n (q/2^22) h
                                                (mk n q 3440013 278641093 (2^22) (by decide) hq hc) below
                                      · rcases sp q (2^20) 818573 (2^21) 1867149 (by decide) hc with hc | hc
                                        · exact class_sound hp 40 21 66304453 c123 k123 k n (q/2^21) h
                                              (mk n q 818573 66304453 (2^21) (by decide) hq hc) below
                                        · exact class_sound hp 40 21 151239109 c122 k122 k n (q/2^21) h
                                              (mk n q 1867149 151239109 (2^21) (by decide) hq hc) below
                                  · rcases sp q (2^18) 163213 (2^19) 425357 (by decide) hc with hc | hc
                                    · exact class_sound hp 40 19 13220293 c117 k117 k n (q/2^19) h
                                          (mk n q 163213 13220293 (2^19) (by decide) hq hc) below
                                    · exact class_sound hp 40 19 34453957 c119 k119 k n (q/2^19) h
                                          (mk n q 425357 34453957 (2^19) (by decide) hq hc) below
                                · rcases sp q (2^17) 97677 (2^18) 228749 (by decide) hc with hc | hc
                                  · exact class_sound hp 40 18 7911877 c113 k113 k n (q/2^18) h
                                        (mk n q 97677 7911877 (2^18) (by decide) hq hc) below
                                  · exact class_sound hp 40 18 18528709 c115 k115 k n (q/2^18) h
                                        (mk n q 228749 18528709 (2^18) (by decide) hq hc) below
                              · rcases sp q (2^16) 64909 (2^17) 130445 (by decide) hc with hc | hc
                                · exact class_sound hp 40 17 5257669 c104 k104 k n (q/2^17) h
                                      (mk n q 64909 5257669 (2^17) (by decide) hq hc) below
                                · exact class_sound hp 40 17 10566085 c108 k108 k n (q/2^17) h
                                      (mk n q 130445 10566085 (2^17) (by decide) hq hc) below
                  · rcases sp q (2^10) 909 (2^11) 1933 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 909 (2^12) 2957 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 73669 c60 k60 k n (q/2^12) h
                            (mk n q 909 73669 (2^12) (by decide) hq hc) below
                      · exact class_sound hp 40 12 239557 c53 k53 k n (q/2^12) h
                            (mk n q 2957 239557 (2^12) (by decide) hq hc) below
                    · exact class_sound hp 40 11 156613 c42 k42 k n (q/2^11) h
                          (mk n q 1933 156613 (2^11) (by decide) hq hc) below
            · rcases sp q (2^7) 77 (2^8) 205 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 6277 c24 k24 k n (q/2^8) h
                    (mk n q 77 6277 (2^8) (by decide) hq hc) below
              · rcases sp q (2^8) 205 (2^9) 461 (by decide) hc with hc | hc
                · rcases sp q (2^9) 205 (2^10) 717 (by decide) hc with hc | hc
                  · rcases sp q (2^10) 205 (2^11) 1229 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 205 (2^12) 2253 (by decide) hc with hc | hc
                      · rcases sp q (2^12) 205 (2^13) 4301 (by decide) hc with hc | hc
                        · exact class_sound hp 40 13 16645 c61 k61 k n (q/2^13) h
                              (mk n q 205 16645 (2^13) (by decide) hq hc) below
                        · rcases sp q (2^13) 4301 (2^14) 12493 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 348421 c73 k73 k n (q/2^14) h
                                (mk n q 4301 348421 (2^14) (by decide) hq hc) below
                          · exact class_sound hp 40 14 1011973 c80 k80 k n (q/2^14) h
                                (mk n q 12493 1011973 (2^14) (by decide) hq hc) below
                      · exact class_sound hp 40 12 182533 c54 k54 k n (q/2^12) h
                            (mk n q 2253 182533 (2^12) (by decide) hq hc) below
                    · rcases sp q (2^11) 1229 (2^12) 3277 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 99589 c48 k48 k n (q/2^12) h
                            (mk n q 1229 99589 (2^12) (by decide) hq hc) below
                      · exact class_sound hp 40 12 265477 c57 k57 k n (q/2^12) h
                            (mk n q 3277 265477 (2^12) (by decide) hq hc) below
                  · rcases sp q (2^10) 717 (2^11) 1741 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 717 (2^12) 2765 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 58117 c46 k46 k n (q/2^12) h
                            (mk n q 717 58117 (2^12) (by decide) hq hc) below
                      · rcases sp q (2^12) 2765 (2^13) 6861 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 2765 (2^14) 10957 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 224005 c78 k78 k n (q/2^14) h
                                (mk n q 2765 224005 (2^14) (by decide) hq hc) below
                          · exact class_sound hp 40 14 887557 c71 k71 k n (q/2^14) h
                                (mk n q 10957 887557 (2^14) (by decide) hq hc) below
                        · exact class_sound hp 40 13 555781 c67 k67 k n (q/2^13) h
                              (mk n q 6861 555781 (2^13) (by decide) hq hc) below
                    · rcases sp q (2^11) 1741 (2^12) 3789 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 141061 c52 k52 k n (q/2^12) h
                            (mk n q 1741 141061 (2^12) (by decide) hq hc) below
                      · exact class_sound hp 40 12 306949 c58 k58 k n (q/2^12) h
                            (mk n q 3789 306949 (2^12) (by decide) hq hc) below
                · exact class_sound hp 40 9 37381 c30 k30 k n (q/2^9) h
                      (mk n q 461 37381 (2^9) (by decide) hq hc) below
          · rcases sp q (2^6) 45 (2^7) 109 (by decide) hc with hc | hc
            · exact class_sound hp 40 7 3685 c17 k17 k n (q/2^7) h
                  (mk n q 45 3685 (2^7) (by decide) hq hc) below
            · exact class_sound hp 40 7 8869 c13 k13 k n (q/2^7) h
                  (mk n q 109 8869 (2^7) (by decide) hq hc) below
        · rcases sp q (2^5) 29 (2^6) 61 (by decide) hc with hc | hc
          · rcases sp q (2^6) 29 (2^7) 93 (by decide) hc with hc | hc
            · rcases sp q (2^7) 29 (2^8) 157 (by decide) hc with hc | hc
              · rcases sp q (2^8) 29 (2^9) 285 (by decide) hc with hc | hc
                · rcases sp q (2^9) 29 (2^10) 541 (by decide) hc with hc | hc
                  · exact class_sound hp 40 10 2389 c40 k40 k n (q/2^10) h
                        (mk n q 29 2389 (2^10) (by decide) hq hc) below
                  · rcases sp q (2^10) 541 (2^11) 1565 (by decide) hc with hc | hc
                    · rcases sp q (2^11) 541 (2^12) 2589 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 43861 c56 k56 k n (q/2^12) h
                            (mk n q 541 43861 (2^12) (by decide) hq hc) below
                      · exact class_sound hp 40 12 209749 c47 k47 k n (q/2^12) h
                            (mk n q 2589 209749 (2^12) (by decide) hq hc) below
                    · rcases sp q (2^11) 1565 (2^12) 3613 (by decide) hc with hc | hc
                      · exact class_sound hp 40 12 126805 c59 k59 k n (q/2^12) h
                            (mk n q 1565 126805 (2^12) (by decide) hq hc) below
                      · rcases sp q (2^12) 3613 (2^13) 7709 (by decide) hc with hc | hc
                        · rcases sp q (2^13) 3613 (2^14) 11805 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 292693 c82 k82 k n (q/2^14) h
                                (mk n q 3613 292693 (2^14) (by decide) hq hc) below
                          · exact class_sound hp 40 14 956245 c74 k74 k n (q/2^14) h
                                (mk n q 11805 956245 (2^14) (by decide) hq hc) below
                        · rcases sp q (2^13) 7709 (2^14) 15901 (by decide) hc with hc | hc
                          · exact class_sound hp 40 14 624469 c70 k70 k n (q/2^14) h
                                (mk n q 7709 624469 (2^14) (by decide) hq hc) below
                          · exact class_sound hp 40 14 1288021 c76 k76 k n (q/2^14) h
                                (mk n q 15901 1288021 (2^14) (by decide) hq hc) below
                · exact class_sound hp 40 9 23125 c31 k31 k n (q/2^9) h
                      (mk n q 285 23125 (2^9) (by decide) hq hc) below
              · exact class_sound hp 40 8 12757 c28 k28 k n (q/2^8) h
                    (mk n q 157 12757 (2^8) (by decide) hq hc) below
            · rcases sp q (2^7) 93 (2^8) 221 (by decide) hc with hc | hc
              · rcases sp q (2^8) 93 (2^9) 349 (by decide) hc with hc | hc
                · exact class_sound hp 40 9 7573 c37 k37 k n (q/2^9) h
                      (mk n q 93 7573 (2^9) (by decide) hq hc) below
                · exact class_sound hp 40 9 28309 c34 k34 k n (q/2^9) h
                      (mk n q 349 28309 (2^9) (by decide) hq hc) below
              · exact class_sound hp 40 8 17941 c20 k20 k n (q/2^8) h
                    (mk n q 221 17941 (2^8) (by decide) hq hc) below
          · exact class_sound hp 40 6 4981 c9 k9 k n (q/2^6) h
                (mk n q 61 4981 (2^6) (by decide) hq hc) below
  · rcases sp q (2^2) 3 (2^3) 7 (by decide) hc with hc | hc
    · rcases sp q (2^3) 3 (2^4) 11 (by decide) hc with hc | hc
      · rcases sp q (2^4) 3 (2^5) 19 (by decide) hc with hc | hc
        · exact class_sound hp 40 5 283 c3 k3 k n (q/2^5) h
              (mk n q 3 283 (2^5) (by decide) hq hc) below
        · rcases sp q (2^5) 19 (2^6) 51 (by decide) hc with hc | hc
          · exact class_sound hp 40 6 1579 c8 k8 k n (q/2^6) h
                (mk n q 19 1579 (2^6) (by decide) hq hc) below
          · rcases sp q (2^6) 51 (2^7) 115 (by decide) hc with hc | hc
            · exact class_sound hp 40 7 4171 c15 k15 k n (q/2^7) h
                  (mk n q 51 4171 (2^7) (by decide) hq hc) below
            · exact class_sound hp 40 7 9355 c10 k10 k n (q/2^7) h
                  (mk n q 115 9355 (2^7) (by decide) hq hc) below
      · rcases sp q (2^4) 11 (2^5) 27 (by decide) hc with hc | hc
        · rcases sp q (2^5) 11 (2^6) 43 (by decide) hc with hc | hc
          · exact class_sound hp 40 6 931 c6 k6 k n (q/2^6) h
                (mk n q 11 931 (2^6) (by decide) hq hc) below
          · exact class_sound hp 40 6 3523 c5 k5 k n (q/2^6) h
                (mk n q 43 3523 (2^6) (by decide) hq hc) below
        · rcases sp q (2^5) 27 (2^6) 59 (by decide) hc with hc | hc
          · rcases sp q (2^6) 27 (2^7) 91 (by decide) hc with hc | hc
            · rcases sp q (2^7) 27 (2^8) 155 (by decide) hc with hc | hc
              · exact class_sound hp 40 8 2227 c26 k26 k n (q/2^8) h
                    (mk n q 27 2227 (2^8) (by decide) hq hc) below
              · exact class_sound hp 40 8 12595 c21 k21 k n (q/2^8) h
                    (mk n q 155 12595 (2^8) (by decide) hq hc) below
            · exact class_sound hp 40 7 7411 c18 k18 k n (q/2^7) h
                  (mk n q 91 7411 (2^7) (by decide) hq hc) below
          · rcases sp q (2^6) 59 (2^7) 123 (by decide) hc with hc | hc
            · exact class_sound hp 40 7 4819 c16 k16 k n (q/2^7) h
                  (mk n q 59 4819 (2^7) (by decide) hq hc) below
            · exact class_sound hp 40 7 10003 c11 k11 k n (q/2^7) h
                  (mk n q 123 10003 (2^7) (by decide) hq hc) below
    · exact class_sound hp 40 3 607 c0 k0 k n (q/2^3) h
          (mk n q 7 607 (2^3) (by decide) hq hc) below

#print axioms q314_a40

end CollatzConjecture.ThreeRow314Height40
