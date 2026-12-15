import Collatz.Community.Ledger.Row314DriftZeroLaps

/-! Clock-5 drift-zero fusion cells (L mod 88, w mod 32): (2,3), (6,11), (13,9), (24,27), (28,3).
For `h = (2^L w - 2)/3`, `B = 82+288h`, `shortcutStep^[L+10] B = shortcutStep^[L+10] (9B-1)`.
Template: Row314DriftZeroFusion (cell (17,1)). -/

namespace CollatzConjecture.Row314DriftZeroCellsA
open Function

namespace C2_3

private theorem btail (R : ℕ) :
    shortcutStep^[11] (3215447857320103140639814785024*R+301448236623759669434982636041) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
  have h1 : shortcutStep (3215447857320103140639814785024*R+301448236623759669434982636041) = 4823171785980154710959722177536*R+452172354935639504152473954062 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (4823171785980154710959722177536*R+452172354935639504152473954062) = 2411585892990077355479861088768*R+226086177467819752076236977031 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (2411585892990077355479861088768*R+226086177467819752076236977031) = 3617378839485116033219791633152*R+339129266201729628114355465547 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (3617378839485116033219791633152*R+339129266201729628114355465547) = 5426068259227674049829687449728*R+508693899302594442171533198321 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (5426068259227674049829687449728*R+508693899302594442171533198321) = 8139102388841511074744531174592*R+763040848953891663257299797482 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (8139102388841511074744531174592*R+763040848953891663257299797482) = 4069551194420755537372265587296*R+381520424476945831628649898741 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (4069551194420755537372265587296*R+381520424476945831628649898741) = 6104326791631133306058398380944*R+572280636715418747442974848112 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (6104326791631133306058398380944*R+572280636715418747442974848112) = 3052163395815566653029199190472*R+286140318357709373721487424056 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3052163395815566653029199190472*R+286140318357709373721487424056) = 1526081697907783326514599595236*R+143070159178854686860743712028 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1526081697907783326514599595236*R+143070159178854686860743712028) = 763040848953891663257299797618*R+71535079589427343430371856014 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (763040848953891663257299797618*R+71535079589427343430371856014) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (1905450582115616675934705057792*R+178635992073339063368878599131) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
  have h1 : shortcutStep (1905450582115616675934705057792*R+178635992073339063368878599131) = 2858175873173425013902057586688*R+267953988110008595053317898697 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (2858175873173425013902057586688*R+267953988110008595053317898697) = 4287263809760137520853086380032*R+401930982165012892579976848046 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (4287263809760137520853086380032*R+401930982165012892579976848046) = 2143631904880068760426543190016*R+200965491082506446289988424023 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (2143631904880068760426543190016*R+200965491082506446289988424023) = 3215447857320103140639814785024*R+301448236623759669434982636035 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (3215447857320103140639814785024*R+301448236623759669434982636035) = 4823171785980154710959722177536*R+452172354935639504152473954053 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (4823171785980154710959722177536*R+452172354935639504152473954053) = 7234757678970232066439583266304*R+678258532403459256228710931080 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (7234757678970232066439583266304*R+678258532403459256228710931080) = 3617378839485116033219791633152*R+339129266201729628114355465540 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (3617378839485116033219791633152*R+339129266201729628114355465540) = 1808689419742558016609895816576*R+169564633100864814057177732770 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (1808689419742558016609895816576*R+169564633100864814057177732770) = 904344709871279008304947908288*R+84782316550432407028588866385 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (904344709871279008304947908288*R+84782316550432407028588866385) = 1356517064806918512457421862432*R+127173474825648610542883299578 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1356517064806918512457421862432*R+127173474825648610542883299578) = 678258532403459256228710931216*R+63586737412824305271441649789 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (678258532403459256228710931216*R+63586737412824305271441649789) = 1017387798605188884343066396824*R+95380106119236457907162474684 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (1017387798605188884343066396824*R+95380106119236457907162474684) = 508693899302594442171533198412*R+47690053059618228953581237342 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (508693899302594442171533198412*R+47690053059618228953581237342) = 254346949651297221085766599206*R+23845026529809114476790618671 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (254346949651297221085766599206*R+23845026529809114476790618671) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 2 mod 88, w ≡ 3 mod 32): `B = 3*2^(90+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 118842243771396506390315925504*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(90+88*j)*w := by
  have pw : 2^(90+88*j) = 1237940039285380274899124224*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 118842243771396506390315925504*P*w = 118842243771396506390315925504*(P*w) := by ring
  have e2 : 1237940039285380274899124224*P*w = 1237940039285380274899124224*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(1237940039285380274899124224*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 3) :
    shortcutStep^[100+88*j] (caller j w) = shortcutStep^[100+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+3 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 3 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+8)*(192*w)-55 := by
    unfold caller
    rw [show 118842243771396506390315925504*2048^(8*j)*w = 118842243771396506390315925504*(2048^(8*j)*w) by ring,
      show 2048^(8*j+8)*(192*w) = 59421121885698253195157962752*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[100+88*j] (caller j w) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
    rw [show 100+88*j = 11+(11*(8*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+8)*(192*w) = 100482745541253223144994212032*(2187^(8*j)*w) by ring, hR,
      show 100482745541253223144994212032*(32*R+3)-55 = 3215447857320103140639814785024*R+301448236623759669434982636041 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(2040062320599686732316672*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 118842243771396506390315925504*2048^(8*j)*w = 118842243771396506390315925504*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[100+88*j] (9*caller j w-1) = 381520424476945831628649898809*R+35767539794713671715185928007 := by
    have pm : 1 ≤ 2040062320599686732316672*(2048^(8*j)*w) := by omega
    rw [show 100+88*j = 15+(11*(8*j+6)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(2040062320599686732316672*(2048^(8*j)*w)) = 2048^(8*j+6)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+6)*(544195584*w) = 59545330691113021122959533056*(2187^(8*j)*w) by ring, hR,
      show 59545330691113021122959533056*(32*R+3)-37 = 1905450582115616675934705057792*R+178635992073339063368878599131 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 35 ∧ 3*h+2 = 2^(90+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (100+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (100+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C2_3

namespace C6_11

private theorem btail (R : ℕ) :
    shortcutStep^[15] (51447165717121650250237036560384*R+17684963215260567273518981317577) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
  have h1 : shortcutStep (51447165717121650250237036560384*R+17684963215260567273518981317577) = 77170748575682475375355554840576*R+26527444822890850910278471976366 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (77170748575682475375355554840576*R+26527444822890850910278471976366) = 38585374287841237687677777420288*R+13263722411445425455139235988183 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (38585374287841237687677777420288*R+13263722411445425455139235988183) = 57878061431761856531516666130432*R+19895583617168138182708853982275 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (57878061431761856531516666130432*R+19895583617168138182708853982275) = 86817092147642784797274999195648*R+29843375425752207274063280973413 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (86817092147642784797274999195648*R+29843375425752207274063280973413) = 130225638221464177195912498793472*R+44765063138628310911094921460120 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (130225638221464177195912498793472*R+44765063138628310911094921460120) = 65112819110732088597956249396736*R+22382531569314155455547460730060 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (65112819110732088597956249396736*R+22382531569314155455547460730060) = 32556409555366044298978124698368*R+11191265784657077727773730365030 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (32556409555366044298978124698368*R+11191265784657077727773730365030) = 16278204777683022149489062349184*R+5595632892328538863886865182515 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (16278204777683022149489062349184*R+5595632892328538863886865182515) = 24417307166524533224233593523776*R+8393449338492808295830297773773 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (24417307166524533224233593523776*R+8393449338492808295830297773773) = 36625960749786799836350390285664*R+12590174007739212443745446660660 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (36625960749786799836350390285664*R+12590174007739212443745446660660) = 18312980374893399918175195142832*R+6295087003869606221872723330330 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (18312980374893399918175195142832*R+6295087003869606221872723330330) = 9156490187446699959087597571416*R+3147543501934803110936361665165 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (9156490187446699959087597571416*R+3147543501934803110936361665165) = 13734735281170049938631396357124*R+4721315252902204666404542497748 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (13734735281170049938631396357124*R+4721315252902204666404542497748) = 6867367640585024969315698178562*R+2360657626451102333202271248874 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (6867367640585024969315698178562*R+2360657626451102333202271248874) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (32556409555366044298978124698368*R+11191265784657077727773730365027) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
  have h1 : shortcutStep (32556409555366044298978124698368*R+11191265784657077727773730365027) = 48834614333049066448467187047552*R+16786898676985616591660595547541 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (48834614333049066448467187047552*R+16786898676985616591660595547541) = 73251921499573599672700780571328*R+25180348015478424887490893321312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (73251921499573599672700780571328*R+25180348015478424887490893321312) = 36625960749786799836350390285664*R+12590174007739212443745446660656 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (36625960749786799836350390285664*R+12590174007739212443745446660656) = 18312980374893399918175195142832*R+6295087003869606221872723330328 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (18312980374893399918175195142832*R+6295087003869606221872723330328) = 9156490187446699959087597571416*R+3147543501934803110936361665164 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (9156490187446699959087597571416*R+3147543501934803110936361665164) = 4578245093723349979543798785708*R+1573771750967401555468180832582 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (4578245093723349979543798785708*R+1573771750967401555468180832582) = 2289122546861674989771899392854*R+786885875483700777734090416291 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (2289122546861674989771899392854*R+786885875483700777734090416291) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 6 mod 88, w ≡ 11 mod 32): `B = 3*2^(94+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 1901475900342344102245054808064*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(94+88*j)*w := by
  have pw : 2^(94+88*j) = 19807040628566084398385987584*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1901475900342344102245054808064*P*w = 1901475900342344102245054808064*(P*w) := by ring
  have e2 : 19807040628566084398385987584*P*w = 19807040628566084398385987584*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(19807040628566084398385987584*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 11) :
    shortcutStep^[104+88*j] (caller j w) = shortcutStep^[104+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+11 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 11 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+8)*(3072*w)-55 := by
    unfold caller
    rw [show 1901475900342344102245054808064*2048^(8*j)*w = 1901475900342344102245054808064*(2048^(8*j)*w) by ring,
      show 2048^(8*j+8)*(3072*w) = 950737950171172051122527404032*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[104+88*j] (caller j w) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
    rw [show 104+88*j = 15+(11*(8*j+8)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+8)*(3072*w) = 1607723928660051570319907392512*(2187^(8*j)*w) by ring, hR,
      show 1607723928660051570319907392512*(32*R+11)-55 = 51447165717121650250237036560384*R+17684963215260567273518981317577 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(32640997129594987717066752*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 1901475900342344102245054808064*2048^(8*j)*w = 1901475900342344102245054808064*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[104+88*j] (9*caller j w-1) = 3433683820292512484657849089281*R+1180328813225551166601135624437 := by
    have pm : 1 ≤ 32640997129594987717066752*(2048^(8*j)*w) := by omega
    rw [show 104+88*j = 8+(11*(8*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(32640997129594987717066752*(2048^(8*j)*w)) = 2048^(8*j+7)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+7)*(4251528*w) = 1017387798605188884343066396824*(2187^(8*j)*w) by ring, hR,
      show 1017387798605188884343066396824*(32*R+11)-37 = 32556409555366044298978124698368*R+11191265784657077727773730365027 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 11 ∧ 3*h+2 = 2^(94+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (104+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (104+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C6_11

namespace C13_9

private theorem btail (R : ℕ) :
    shortcutStep^[11] (7032184463959065568579274934847488*R+1977801880488487191162921075425801) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
  have h1 : shortcutStep (7032184463959065568579274934847488*R+1977801880488487191162921075425801) = 10548276695938598352868912402271232*R+2966702820732730786744381613138702 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (10548276695938598352868912402271232*R+2966702820732730786744381613138702) = 5274138347969299176434456201135616*R+1483351410366365393372190806569351 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (5274138347969299176434456201135616*R+1483351410366365393372190806569351) = 7911207521953948764651684301703424*R+2225027115549548090058286209854027 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (7911207521953948764651684301703424*R+2225027115549548090058286209854027) = 11866811282930923146977526452555136*R+3337540673324322135087429314781041 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (11866811282930923146977526452555136*R+3337540673324322135087429314781041) = 17800216924396384720466289678832704*R+5006311009986483202631143972171562 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (17800216924396384720466289678832704*R+5006311009986483202631143972171562) = 8900108462198192360233144839416352*R+2503155504993241601315571986085781 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (8900108462198192360233144839416352*R+2503155504993241601315571986085781) = 13350162693297288540349717259124528*R+3754733257489862401973357979128672 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (13350162693297288540349717259124528*R+3754733257489862401973357979128672) = 6675081346648644270174858629562264*R+1877366628744931200986678989564336 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (6675081346648644270174858629562264*R+1877366628744931200986678989564336) = 3337540673324322135087429314781132*R+938683314372465600493339494782168 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (3337540673324322135087429314781132*R+938683314372465600493339494782168) = 1668770336662161067543714657390566*R+469341657186232800246669747391084 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (1668770336662161067543714657390566*R+469341657186232800246669747391084) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (4167220423086853670269199961391104*R+1172030743993177594763212489141211) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
  have h1 : shortcutStep (4167220423086853670269199961391104*R+1172030743993177594763212489141211) = 6250830634630280505403799942086656*R+1758046115989766392144818733711817 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (6250830634630280505403799942086656*R+1758046115989766392144818733711817) = 9376245951945420758105699913129984*R+2637069173984649588217228100567726 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (9376245951945420758105699913129984*R+2637069173984649588217228100567726) = 4688122975972710379052849956564992*R+1318534586992324794108614050283863 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (4688122975972710379052849956564992*R+1318534586992324794108614050283863) = 7032184463959065568579274934847488*R+1977801880488487191162921075425795 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (7032184463959065568579274934847488*R+1977801880488487191162921075425795) = 10548276695938598352868912402271232*R+2966702820732730786744381613138693 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (10548276695938598352868912402271232*R+2966702820732730786744381613138693) = 15822415043907897529303368603406848*R+4450054231099096180116572419708040 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (15822415043907897529303368603406848*R+4450054231099096180116572419708040) = 7911207521953948764651684301703424*R+2225027115549548090058286209854020 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (7911207521953948764651684301703424*R+2225027115549548090058286209854020) = 3955603760976974382325842150851712*R+1112513557774774045029143104927010 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (3955603760976974382325842150851712*R+1112513557774774045029143104927010) = 1977801880488487191162921075425856*R+556256778887387022514571552463505 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (1977801880488487191162921075425856*R+556256778887387022514571552463505) = 2966702820732730786744381613138784*R+834385168331080533771857328695258 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (2966702820732730786744381613138784*R+834385168331080533771857328695258) = 1483351410366365393372190806569392*R+417192584165540266885928664347629 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (1483351410366365393372190806569392*R+417192584165540266885928664347629) = 2225027115549548090058286209854088*R+625788876248310400328892996521444 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (2225027115549548090058286209854088*R+625788876248310400328892996521444) = 1112513557774774045029143104927044*R+312894438124155200164446498260722 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (1112513557774774045029143104927044*R+312894438124155200164446498260722) = 556256778887387022514571552463522*R+156447219062077600082223249130361 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (556256778887387022514571552463522*R+156447219062077600082223249130361) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 13 mod 88, w ≡ 9 mod 32): `B = 3*2^(101+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 243388915243820045087367015432192*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 1) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(101+88*j)*w := by
  have pw : 2^(101+88*j) = 2535301200456458802993406410752*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 1 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 243388915243820045087367015432192*P*w = 243388915243820045087367015432192*(P*w) := by ring
  have e2 : 2535301200456458802993406410752*P*w = 2535301200456458802993406410752*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(2535301200456458802993406410752*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 9) :
    shortcutStep^[111+88*j] (caller j w) = shortcutStep^[111+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+9 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 9 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+9)*(192*w)-55 := by
    unfold caller
    rw [show 243388915243820045087367015432192*2048^(8*j)*w = 243388915243820045087367015432192*(2048^(8*j)*w) by ring,
      show 2048^(8*j+9)*(192*w) = 121694457621910022543683507716096*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[111+88*j] (caller j w) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
    rw [show 111+88*j = 11+(11*(8*j+9)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+9)*(192*w) = 219755764498720799018102341713984*(2187^(8*j)*w) by ring, hR,
      show 219755764498720799018102341713984*(32*R+9)-55 = 7032184463959065568579274934847488*R+1977801880488487191162921075425801 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(4178047632588158427784544256*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 243388915243820045087367015432192*2048^(8*j)*w = 243388915243820045087367015432192*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[111+88*j] (9*caller j w-1) = 834385168331080533771857328695283*R+234670828593116400123334873695542 := by
    have pm : 1 ≤ 4178047632588158427784544256*(2048^(8*j)*w) := by omega
    rw [show 111+88*j = 15+(11*(8*j+7)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(4178047632588158427784544256*(2048^(8*j)*w)) = 2048^(8*j+7)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+7)*(544195584*w) = 130225638221464177195912498793472*(2187^(8*j)*w) by ring, hR,
      show 130225638221464177195912498793472*(32*R+9)-37 = 4167220423086853670269199961391104*R+1172030743993177594763212489141211 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 73 ∧ 3*h+2 = 2^(101+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (111+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (111+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C13_9

namespace C24_27

private theorem btail (R : ℕ) :
    shortcutStep^[11] (29386561536*R+24794911241) = 3486784401*R+2941974332 := by
  have h1 : shortcutStep (29386561536*R+24794911241) = 44079842304*R+37192366862 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (44079842304*R+37192366862) = 22039921152*R+18596183431 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (22039921152*R+18596183431) = 33059881728*R+27894275147 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (33059881728*R+27894275147) = 49589822592*R+41841412721 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (49589822592*R+41841412721) = 74384733888*R+62762119082 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (74384733888*R+62762119082) = 37192366944*R+31381059541 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (37192366944*R+31381059541) = 55788550416*R+47071589312 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (55788550416*R+47071589312) = 27894275208*R+23535794656 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (27894275208*R+23535794656) = 13947137604*R+11767897328 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (13947137604*R+11767897328) = 6973568802*R+5883948664 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (6973568802*R+5883948664) = 3486784401*R+2941974332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem ytail (R : ℕ) :
    shortcutStep^[15] (17414258688*R+14693280731) = 3486784401*R+2941974332 := by
  have h1 : shortcutStep (17414258688*R+14693280731) = 26121388032*R+22039921097 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (26121388032*R+22039921097) = 39182082048*R+33059881646 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (39182082048*R+33059881646) = 19591041024*R+16529940823 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (19591041024*R+16529940823) = 29386561536*R+24794911235 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (29386561536*R+24794911235) = 44079842304*R+37192366853 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (44079842304*R+37192366853) = 66119763456*R+55788550280 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (66119763456*R+55788550280) = 33059881728*R+27894275140 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (33059881728*R+27894275140) = 16529940864*R+13947137570 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (16529940864*R+13947137570) = 8264970432*R+6973568785 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (8264970432*R+6973568785) = 12397455648*R+10460353178 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (12397455648*R+10460353178) = 6198727824*R+5230176589 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (6198727824*R+5230176589) = 9298091736*R+7845264884 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (9298091736*R+7845264884) = 4649045868*R+3922632442 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (4649045868*R+3922632442) = 2324522934*R+1961316221 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (2324522934*R+1961316221) = 3486784401*R+2941974332 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- The caller on cell (L ≡ 24 mod 88, w ≡ 27 mod 32): `B = 3*2^(24+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 1610612736*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(24+88*j)*w := by
  have pw : 2^(24+88*j) = 16777216*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 1610612736*P*w = 1610612736*(P*w) := by ring
  have e2 : 16777216*P*w = 16777216*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(16777216*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 27) :
    shortcutStep^[34+88*j] (caller j w) = shortcutStep^[34+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+27 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 27 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+2)*(192*w)-55 := by
    unfold caller
    rw [show 1610612736*2048^(8*j)*w = 1610612736*(2048^(8*j)*w) by ring,
      show 2048^(8*j+2)*(192*w) = 805306368*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[34+88*j] (caller j w) = 3486784401*R+2941974332 := by
    rw [show 34+88*j = 11+(11*(8*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+2)*(192*w) = 918330048*(2187^(8*j)*w) by ring, hR,
      show 918330048*(32*R+27)-55 = 29386561536*R+24794911241 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(27648*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 1610612736*2048^(8*j)*w = 1610612736*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[34+88*j] (9*caller j w-1) = 3486784401*R+2941974332 := by
    have pm : 1 ≤ 27648*(2048^(8*j)*w) := by omega
    rw [show 34+88*j = 15+(11*(8*j+0)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(27648*(2048^(8*j)*w)) = 2048^(8*j+0)*(544195584*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+0)*(544195584*w) = 544195584*(2187^(8*j)*w) by ring, hR,
      show 544195584*(32*R+27)-37 = 17414258688*R+14693280731 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 59 ∧ 3*h+2 = 2^(24+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (34+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (34+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C24_27

namespace C28_3

private theorem btail (R : ℕ) :
    shortcutStep^[15] (470184984576*R+44079842249) = 31381059609*R+2941974335 := by
  have h1 : shortcutStep (470184984576*R+44079842249) = 705277476864*R+66119763374 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (705277476864*R+66119763374) = 352638738432*R+33059881687 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (352638738432*R+33059881687) = 528958107648*R+49589822531 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (528958107648*R+49589822531) = 793437161472*R+74384733797 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (793437161472*R+74384733797) = 1190155742208*R+111577100696 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (1190155742208*R+111577100696) = 595077871104*R+55788550348 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (595077871104*R+55788550348) = 297538935552*R+27894275174 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (297538935552*R+27894275174) = 148769467776*R+13947137587 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h9 : shortcutStep (148769467776*R+13947137587) = 223154201664*R+20920706381 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h10 : shortcutStep (223154201664*R+20920706381) = 334731302496*R+31381059572 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h11 : shortcutStep (334731302496*R+31381059572) = 167365651248*R+15690529786 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h12 : shortcutStep (167365651248*R+15690529786) = 83682825624*R+7845264893 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h13 : shortcutStep (83682825624*R+7845264893) = 125524238436*R+11767897340 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h14 : shortcutStep (125524238436*R+11767897340) = 62762119218*R+5883948670 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h15 : shortcutStep (62762119218*R+5883948670) = 31381059609*R+2941974335 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem ytail (R : ℕ) :
    shortcutStep^[8] (297538935552*R+27894275171) = 31381059609*R+2941974335 := by
  have h1 : shortcutStep (297538935552*R+27894275171) = 446308403328*R+41841412757 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h2 : shortcutStep (446308403328*R+41841412757) = 669462604992*R+62762119136 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h3 : shortcutStep (669462604992*R+62762119136) = 334731302496*R+31381059568 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h4 : shortcutStep (334731302496*R+31381059568) = 167365651248*R+15690529784 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h5 : shortcutStep (167365651248*R+15690529784) = 83682825624*R+7845264892 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h6 : shortcutStep (83682825624*R+7845264892) = 41841412812*R+3922632446 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h7 : shortcutStep (41841412812*R+3922632446) = 20920706406*R+1961316223 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have h8 : shortcutStep (20920706406*R+1961316223) = 31381059609*R+2941974335 := by
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The caller on cell (L ≡ 28 mod 88, w ≡ 3 mod 32): `B = 3*2^(28+88j+5)*w - 110`. -/
def caller (j w : ℕ) : ℕ := 25769803776*2048^(8*j)*w-110

theorem caller_row {j w : ℕ} (hw : w % 3 = 2) :
    ∃ h, caller j w = 82+288*h ∧ 3*h+2 = 2^(28+88*j)*w := by
  have pw : 2^(28+88*j) = 268435456*2048^(8*j) := by
    rw [pow_add, show 88*j = 11*(8*j) by ring, pow_mul]; norm_num
  have m3 : 2048^(8*j) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have q1 : 1 ≤ 2048^(8*j) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold caller
  rw [pw]
  generalize 2048^(8*j) = P at m3 q1 ⊢
  have hm : (P*w) % 3 = 2 := by rw [Nat.mul_mod, m3, hw]
  have pos : 0 < P*w := Nat.mul_pos (by omega) (by omega)
  have e1 : 25769803776*P*w = 25769803776*(P*w) := by ring
  have e2 : 268435456*P*w = 268435456*(P*w) := by ring
  rw [e1, e2]
  generalize P*w = X at hm pos
  exact ⟨(268435456*X-2)/3, by omega, by omega⟩

theorem fusion (j w : ℕ) (hw : w % 32 = 3) :
    shortcutStep^[38+88*j] (caller j w) = shortcutStep^[38+88*j] (9*caller j w-1) := by
  have w1 : 1 ≤ w := by omega
  obtain ⟨R, hR⟩ : ∃ R, 2187^(8*j)*w = 32*R+3 := ⟨(2187^(8*j)*w)/32, by
    have := Row314DriftZeroLaps.key_mod j w 3 hw; omega⟩
  have p : 1 ≤ 2048^(8*j)*w := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have b1 : shortcutStep (caller j w) = 2048^(8*j+2)*(3072*w)-55 := by
    unfold caller
    rw [show 25769803776*2048^(8*j)*w = 25769803776*(2048^(8*j)*w) by ring,
      show 2048^(8*j+2)*(3072*w) = 12884901888*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    simp only [shortcutStep, Nat.even_iff]; split <;> omega
  have bside : shortcutStep^[38+88*j] (caller j w) = 31381059609*R+2941974335 := by
    rw [show 38+88*j = 15+(11*(8*j+2)+1) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one, b1,
      Row314DriftZeroLaps.laps55 _ _ (by omega),
      show 2187^(8*j+2)*(3072*w) = 14693280768*(2187^(8*j)*w) by ring, hR,
      show 14693280768*(32*R+3)-55 = 470184984576*R+44079842249 by omega]
    exact btail R
  have y0 : 9*caller j w-1 = 524288*(442368*(2048^(8*j)*w))-991 := by
    unfold caller
    rw [show 25769803776*2048^(8*j)*w = 25769803776*(2048^(8*j)*w) by ring]
    generalize 2048^(8*j)*w = X at p
    omega
  have yside : shortcutStep^[38+88*j] (9*caller j w-1) = 31381059609*R+2941974335 := by
    have pm : 1 ≤ 442368*(2048^(8*j)*w) := by omega
    rw [show 38+88*j = 8+(11*(8*j+1)+19) by ring, Function.iterate_add_apply,
      Function.iterate_add_apply, y0, Row314DriftZeroLaps.yhead _ pm,
      show 19683*(442368*(2048^(8*j)*w)) = 2048^(8*j+1)*(4251528*w) by ring,
      Row314DriftZeroLaps.laps37 _ _ (by omega),
      show 2187^(8*j+1)*(4251528*w) = 9298091736*(2187^(8*j)*w) by ring, hR,
      show 9298091736*(32*R+3)-37 = 297538935552*R+27894275171 by omega]
    exact ytail R
  rw [bside, yside]

/-- The cell written on `h`. -/
def Cell (h : ℕ) : Prop := ∃ j w, w % 96 = 35 ∧ 3*h+2 = 2^(28+88*j)*w

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ} (hit : Cell h) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  obtain ⟨j, w, hw, eq⟩ := hit
  obtain ⟨h', e1, e2⟩ := caller_row (j := j) (w := w) (by omega)
  have same : h' = h := by
    have : 3*h'+2 = 3*h+2 := e2.trans eq.symm
    omega
  subst same
  rw [← e1, Row314DriftZeroLaps.labels inv (38+88*j) (caller j w),
    Row314DriftZeroLaps.labels inv (38+88*j) (9*caller j w-1), fusion j w (by omega)]

#print axioms fusion
#print axioms goal
end C28_3

end CollatzConjecture.Row314DriftZeroCellsA
