import Collatz.Community.Ledger.TriplingAlternativeLowTailRank

namespace CollatzConjecture.TriplingAlternativeDiscountRank
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private rank weight Bottom bottom_data rank_eq_W Free tier bottom_left target1 target2
  step5 step4 step3 charged_step from Collatz.Community.Ledger.TriplingAlternativeThreeRank
open private cheap_rank own_rank old_below from Collatz.Community.Ledger.TriplingAlternative235CoveredRank
open private prior_below q224_from13 q303_from12 preserved235 from Collatz.Community.Ledger.TriplingAlternativeLowTailRank
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private inductive RateTree where
  | leaf : ℕ → RateTree
  | two : RateTree → RateTree → RateTree
  | three : RateTree → RateTree → RateTree → RateTree

private def rate : RateTree → ℕ → ℕ
  | .leaf w, _ => w
  | .two x y, n => if n % 2 = 0 then rate x (n / 2) else rate y (n / 2)
  | .three x y z, n =>
    if n % 3 = 0 then rate x (n / 3)
    else if n % 3 = 1 then rate y (n / 3) else rate z (n / 3)

private def paid : RateTree → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf w, _, _, h, hs, p, ps, wp => decide (w*h < wp*p ∧ w*hs ≤ wp*ps)
  | .two x y, a, s, h, hs, p, ps, wp =>
    if s % 2 = 0 then
      if a % 2 = 0 then paid x (a/2) (s/2) h hs p ps wp
      else paid y (a/2) (s/2) h hs p ps wp
    else
      (if a % 2 = 0 then paid x (a/2) s h (2*hs) p (2*ps) wp
        else paid y (a/2) s h (2*hs) p (2*ps) wp) &&
      (if (a+s) % 2 = 0 then paid x ((a+s)/2) s (h+hs) (2*hs) (p+ps) (2*ps) wp
        else paid y ((a+s)/2) s (h+hs) (2*hs) (p+ps) (2*ps) wp)
  | .three x y z, a, s, h, hs, p, ps, wp =>
    if s % 3 = 0 then
      if a % 3 = 0 then paid x (a/3) (s/3) h hs p ps wp
      else if a % 3 = 1 then paid y (a/3) (s/3) h hs p ps wp
      else paid z (a/3) (s/3) h hs p ps wp
    else
      (if a % 3 = 0 then paid x (a/3) s h (3*hs) p (3*ps) wp
        else if a % 3 = 1 then paid y (a/3) s h (3*hs) p (3*ps) wp
        else paid z (a/3) s h (3*hs) p (3*ps) wp) &&
      (if (a+s) % 3 = 0 then paid x ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp
        else if (a+s) % 3 = 1 then paid y ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp
        else paid z ((a+s)/3) s (h+hs) (3*hs) (p+ps) (3*ps) wp) &&
      (if (a+2*s) % 3 = 0 then paid x ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp
        else if (a+2*s) % 3 = 1 then paid y ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp
        else paid z ((a+2*s)/3) s (h+2*hs) (3*hs) (p+2*ps) (3*ps) wp)

private theorem radix_split (a s q r m : ℕ) (hm : 0 < m) :
    (a+s*(r+m*q))%m=(a+s*r)%m ∧
    (a+s*(r+m*q))/m=(a+s*r)/m+s*q := by
  rw [show a+s*(r+m*q) = (a+s*r)+(s*q)*m by ring]
  constructor
  · simp
  · exact Nat.add_mul_div_right _ _ hm

private theorem radix_fixed (a s t m : ℕ) (hm : 0 < m) (hs : s%m=0) :
    (a+s*t)%m=a%m ∧ (a+s*t)/m=a/m+(s/m)*t := by
  have e : s = m*(s/m) := by have := Nat.mod_add_div s m; omega
  have split := radix_split a (s/m) t 0 m hm
  have ea : a+(s/m)*(m*t)=a+s*t := by
    calc a+(s/m)*(m*t) = a+(m*(s/m))*t := by ring
         _ = a+s*t := by rw [←e]
  simpa only [mul_zero,add_zero,zero_add,ea] using split

private theorem paid_sound (tree : RateTree) (a s h hs p ps wp : ℕ)
    (ok : paid tree a s h hs p ps wp = true) (t : ℕ) :
    rate tree (a+s*t) * (h+hs*t) < wp*(p+ps*t) := by
  induction tree generalizing a s h hs p ps wp t with
  | leaf w =>
    simp only [paid, decide_eq_true_eq] at ok
    simp only [rate]
    nlinarith only [ok.1, Nat.mul_le_mul_right t ok.2]
  | two x y ix iy =>
    by_cases hz : s%2=0
    · simp only [paid, ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 2 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢ with ha
      · exact ix _ _ _ _ _ _ _ ok t
      · exact iy _ _ _ _ _ _ _ ok t
    · simp only [paid, ite_eq_right hz, Bool.and_eq_true] at ok
      rcases (show t%2=0 ∨ t%2=1 by omega) with ht | ht
      · have et : t=0+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 0 2 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢ with ha
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1 (t/2) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1 (t/2) using 1 <;> ring)
      · have et : t=1+2*(t/2) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/2) 1 2 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢ with ha
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.2 (t/2) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.2 (t/2) using 1 <;> ring)
  | three x y z ix iy iz =>
    by_cases hz : s%3=0
    · simp only [paid, ite_eq_left hz] at ok
      obtain ⟨hr,hd⟩ := radix_fixed a s t 3 (by decide) hz
      simp only [rate,hr,hd]
      split_ifs at ok ⊢ with ha hb
      · exact ix _ _ _ _ _ _ _ ok t
      · exact iy _ _ _ _ _ _ _ ok t
      · exact iz _ _ _ _ _ _ _ ok t
    · simp only [paid, ite_eq_right hz, Bool.and_eq_true] at ok
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with ht | ht | ht
      · have et : t=0+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 0 3 (by decide)
        simp only [rate,hr,hd,mul_zero,add_zero]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.1.1 (t/3) using 1 <;> ring)
      · have et : t=1+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 1 3 (by decide)
        simp only [rate,hr,hd,mul_one]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.1.2 (t/3) using 1 <;> ring)
      · have et : t=2+3*(t/3) := by omega
        rw [et]
        obtain ⟨hr,hd⟩ := radix_split a s (t/3) 2 3 (by decide)
        simp only [rate,hr,hd,show s*2=2*s by ring]
        split_ifs at ok ⊢ with ha hb
        all_goals first
          | (convert ix _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
          | (convert iy _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
          | (convert iz _ _ _ _ _ _ _ ok.2 (t/3) using 1 <;> ring)
private def bounded : RateTree → ℕ → Bool
  | .leaf w, cap => decide (w ≤ cap)
  | .two x y, cap => bounded x cap && bounded y cap
  | .three x y z, cap => bounded x cap && bounded y cap && bounded z cap

private theorem rate_bounded (tree : RateTree) (cap : ℕ)
    (ok : bounded tree cap = true) (k : ℕ) : rate tree k ≤ cap := by
  induction tree generalizing k with
  | leaf w => exact of_decide_eq_true ok
  | two x y ix iy =>
    simp only [bounded, Bool.and_eq_true] at ok
    simp only [rate]
    split_ifs
    · exact ix ok.1 _
    · exact iy ok.2 _
  | three x y z ix iy iz =>
    simp only [bounded, Bool.and_eq_true] at ok
    simp only [rate]
    split_ifs
    · exact ix ok.1.1 _
    · exact iy ok.1.2 _
    · exact iz ok.2 _

private def constant : RateTree → ℕ → ℕ → ℕ → Bool
  | .leaf w, _, _, want => decide (w=want)
  | .two x y, a, s, want =>
    decide (s%2=0) &&
    (if a%2=0 then constant x (a/2) (s/2) want else constant y (a/2) (s/2) want)
  | .three x y z, a, s, want =>
    decide (s%3=0) &&
    (if a%3=0 then constant x (a/3) (s/3) want
     else if a%3=1 then constant y (a/3) (s/3) want else constant z (a/3) (s/3) want)

private theorem constant_sound (tree : RateTree) (a s want : ℕ)
    (ok : constant tree a s want = true) (t : ℕ) : rate tree (a+s*t)=want := by
  induction tree generalizing a s want t with
  | leaf w => exact of_decide_eq_true ok
  | two x y ix iy =>
    simp only [constant,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hr,hd⟩ := radix_fixed a s t 2 (by decide) ok.1
    simp only [rate,hr,hd]
    have h := ok.2
    split_ifs at h ⊢
    · exact ix _ _ _ h t
    · exact iy _ _ _ h t
  | three x y z ix iy iz =>
    simp only [constant,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hr,hd⟩ := radix_fixed a s t 3 (by decide) ok.1
    simp only [rate,hr,hd]
    have h := ok.2
    split_ifs at h ⊢
    · exact ix _ _ _ h t
    · exact iy _ _ _ h t
    · exact iz _ _ _ h t

private def heightTree : ℕ → RateTree
  | 0 => .leaf 77460406272
  | n+1 => .two (heightTree n) (.leaf 1)

private theorem height_rate (n k : ℕ) :
    rate (heightTree n) k = if 2^n ∣ k then 77460406272 else 1 := by
  induction n generalizing k with
  | zero => simp [heightTree,rate]
  | succ n ih =>
    simp only [heightTree,rate]
    by_cases h : k%2=0
    · rw [ite_eq_left h, ih]
      have ek : k=2*(k/2) := by omega
      have dd : 2^(n+1) ∣ k ↔ 2^n ∣ k/2 := by
        conv_lhs => rw [ek,pow_succ,Nat.mul_comm (2^n) 2]
        exact Nat.mul_dvd_mul_iff_left (by decide : 0<2)
      simp only [dd]
    · rw [ite_eq_right h]
      have nh : ¬2^(n+1) ∣ k := by
        intro d
        have even : 2 ∣ k := (dvd_pow_self 2 (Nat.succ_ne_zero n)).trans d
        exact h (Nat.mod_eq_zero_of_dvd even)
      rw [ite_eq_right nh]

private def tariff314 : RateTree := (.two (.two (.two (.two (.two (.three (.three (.three (.three (.leaf 102) (.three (.leaf 513) (.leaf 9507889362239488) (.three (.leaf 45) (.leaf 3039114971175094899) (.three (.leaf 131437062543598682112) (.leaf 11539163986163663423) (.two (.leaf 16902914421759090) (.two (.leaf 23078304302261592016) (.leaf 23078304302261592016)))))) (.leaf 4855)) (.leaf 5711377236748623) (.leaf 280715679475439763456)) (.two (.two (.leaf 64178253195116544) (.two (.leaf 16044748454968751) (.three (.leaf 64178253195116544) (.leaf 64178253195116544) (.two (.three (.leaf 64178253195116544) (.two (.leaf 5769528122627102645) (.leaf 5769528122627102645)) (.leaf 10587873392581)) (.leaf 540893262035186299))))) (.two (.leaf 7797657882233320754) (.two (.two (.leaf 64178253195116544) (.two (.three (.three (.leaf 14261834043359232) (.leaf 9507889362239488) (.leaf 64178253195116544)) (.three (.leaf 5769528122627102645) (.leaf 3846352084045809053) (.leaf 1903725249352216)) (.leaf 513)) (.leaf 64178253195116544))) (.leaf 64178253195116544)))) (.three (.leaf 5848278853715888642) (.two (.leaf 152) (.two (.leaf 304) (.leaf 2924121661202497536))) (.leaf 20514026053288956815))) (.leaf 48134094332186317) (.leaf 6932097164116532331)) (.three (.three (.two (.leaf 513) (.two (.three (.three (.leaf 144401069689012224) (.two (.two (.leaf 38031557448957952) (.leaf 7797657763206660096)) (.leaf 25700288575093060)) (.leaf 1299610305564355357)) (.leaf 24067969804769466) (.leaf 513)) (.three (.leaf 907739150) (.two (.leaf 25700291772349358) (.two (.leaf 25700289420756070) (.leaf 25700288649950041))) (.leaf 907739160)))) (.leaf 228) (.two (.two (.three (.leaf 10) (.three (.three (.leaf 34) (.two (.two (.leaf 25700288685018185) (.leaf 13675918512893872935)) (.leaf 166352477625001330269)) (.leaf 25700288381383839)) (.leaf 25700289613699569) (.three (.leaf 202836677982302207) (.leaf 25700288445065092) (.three (.leaf 12981438283654605553) (.leaf 45) (.leaf 85571004260155392)))) (.three (.three (.leaf 9507889362239488) (.three (.three (.leaf 120) (.leaf 41587508230140700144) (.leaf 360595507664193916)) (.leaf 7302062588368060534) (.two (.leaf 25700288138986117) (.leaf 25700288082980427))) (.three (.leaf 1026860538729233621) (.leaf 24312957204407516417) (.leaf 540))) (.leaf 25700289309540719) (.leaf 25700288843219190))) (.three (.three (.leaf 25700297714804911) (.three (.leaf 1442382042202687043) (.three (.leaf 25700288557442347) (.leaf 180) (.leaf 120198503033868720)) (.leaf 270)) (.leaf 1026860538729233621)) (.leaf 3080556165949180208) (.two (.leaf 912758176028430501) (.leaf 25700289197617439)))) (.three (.three (.three (.leaf 202836519871885997) (.leaf 385070111308043932) (.three (.leaf 34617168735762615865) (.leaf 608505120391571216) (.leaf 6425072009478144))) (.leaf 25700291449993206) (.leaf 216601607116573011)) (.leaf 34617304693697127146) (.leaf 46785946579239960576)))) (.three (.three (.leaf 152) (.leaf 38550477557859320) (.three (.leaf 294107480064) (.leaf 46156406162723175437) (.two (.leaf 810) (.three (.leaf 96267379792674816) (.leaf 4753944681119744) (.leaf 2376977656903712))))) (.three (.two (.three (.three (.three (.leaf 51925753134618422209) (.three (.leaf 49289330633802547195) (.leaf 49289330633802547195) (.leaf 49289330633802547195)) (.leaf 38944333804629656182)) (.three (.leaf 1709489814234887223) (.leaf 3565458510839808) (.leaf 19015781857989766)) (.leaf 2674093883129856)) (.three (.leaf 11422416665330436) (.leaf 405) (.leaf 585484992471844618)) (.leaf 228)) (.leaf 10696375532519424)) (.leaf 7302133087861397816) (.three (.leaf 13) (.leaf 152) (.two (.three (.three (.leaf 106843115198512997) (.leaf 243676932293316624) (.leaf 270)) (.two (.three (.leaf 405) (.leaf 135224449309651119) (.three (.leaf 51925778406172874909) (.leaf 6338592908159659) (.leaf 405))) (.leaf 10696381702551221)) (.leaf 64182122002830551)) (.leaf 891374893955362)))) (.two (.leaf 64178253195116544) (.three (.leaf 64178253195116544) (.three (.three (.leaf 54704164957372934097) (.three (.leaf 23) (.leaf 42785502130077696) (.leaf 60099251488460909)) (.leaf 297121542569984)) (.leaf 42785502130077696) (.leaf 14261834043359232)) (.three (.three (.leaf 17) (.two (.leaf 348578200199) (.leaf 203)) (.leaf 135)) (.leaf 5769528122627102645) (.two (.three (.leaf 76840279955907677252) (.leaf 68) (.three (.leaf 23) (.leaf 64178253195116544) (.leaf 96267379792674816))) (.leaf 160265852779293682)))))) (.three (.leaf 15) (.two (.two (.two (.leaf 513) (.leaf 48133699726382745)) (.leaf 48133707252929471)) (.three (.leaf 48133718019380045) (.leaf 48133702447804098) (.three (.three (.leaf 67611658056735416) (.leaf 48133691816418636) (.leaf 48133690985855835)) (.three (.leaf 50708743265277270) (.leaf 152) (.leaf 203)) (.leaf 2878)))) (.two (.two (.leaf 48133737850181209) (.three (.two (.three (.two (.two (.three (.leaf 297223284131983) (.two (.leaf 14261899300814114) (.leaf 594243085139968)) (.leaf 25700305164284107)) (.leaf 16044563298779136)) (.leaf 16044563298779136)) (.three (.leaf 480794011809929870) (.leaf 16044563298779136) (.three (.leaf 5198441222257421426) (.three (.leaf 721197062984805964) (.three (.leaf 80) (.leaf 16044563298779136) (.leaf 40)) (.leaf 120)) (.leaf 16044563298779136))) (.two (.two (.leaf 16044563298779136) (.three (.leaf 11871658685971006) (.three (.leaf 10256944136877854033) (.leaf 171142098188514079) (.leaf 5769545526086706677)) (.leaf 1155209160501649206))) (.two (.three (.leaf 16044563298779136) (.leaf 11539056252137427158) (.leaf 1709489815668138541)) (.leaf 16044563298779136)))) (.leaf 5348187766259712)) (.three (.leaf 1709502173802499680) (.three (.three (.leaf 3169296546650041) (.leaf 811340204164643196) (.three (.leaf 43) (.leaf 15) (.leaf 192534759768905895))) (.three (.leaf 51) (.leaf 51) (.leaf 45)) (.leaf 68)) (.leaf 76)) (.two (.three (.leaf 16044563298779136) (.leaf 16044563298779136) (.two (.leaf 16044563298779136) (.leaf 1369136882917008857))) (.leaf 16044563298779136)))) (.three (.two (.two (.leaf 48133713200736977) (.leaf 513)) (.leaf 48133695602401393)) (.two (.three (.leaf 76) (.leaf 1709502174780304554) (.three (.leaf 907739140) (.leaf 68) (.three (.leaf 3169296471627232) (.leaf 405670469994861037) (.two (.leaf 76) (.leaf 19))))) (.two (.two (.two (.leaf 1299616541670076134) (.three (.leaf 188029815545141) (.two (.leaf 51) (.leaf 752088904630272)) (.three (.leaf 76) (.three (.leaf 76) (.three (.leaf 76) (.leaf 11268609614506060) (.two (.leaf 10257037140432600876) (.leaf 76))) (.leaf 45)) (.leaf 297121554090363)))) (.leaf 19)) (.three (.three (.leaf 2310417115024195584) (.three (.leaf 792324113519958) (.leaf 32859625466692527134) (.leaf 90)) (.leaf 32416996788590472225)) (.two (.leaf 752088904630272) (.leaf 120198510386909689)) (.three (.leaf 297121678607518) (.leaf 2674096019550512) (.two (.leaf 1622695265834737217) (.leaf 76)))))) (.leaf 21392751912321291)))))) (.three (.three (.three (.leaf 15) (.leaf 43) (.two (.leaf 4107445810401671354) (.leaf 34617448154789601641))) (.leaf 39500532090544573361) (.two (.two (.leaf 974707332048781651) (.two (.leaf 432) (.leaf 974707246019256658))) (.leaf 974707262075198164))) (.two (.three (.two (.two (.three (.leaf 42785502130077696) (.leaf 64178253195116544) (.three (.leaf 203) (.two (.leaf 256) (.leaf 64178253195116544)) (.leaf 5769528122627102645))) (.leaf 64178253195116544)) (.two (.two (.leaf 64178253195116544) (.leaf 16044648307982342)) (.leaf 7797658143324804625))) (.leaf 231302592341213184) (.two (.leaf 911) (.two (.leaf 1903753197738287) (.leaf 1903738184153458)))) (.three (.leaf 231302592341213184) (.leaf 64178253195116544) (.leaf 3072))) (.three (.leaf 7302074918725051136) (.leaf 911) (.three (.leaf 7302164040901545404) (.three (.leaf 5462) (.two (.leaf 8654292405035166392) (.three (.leaf 487584836284520970) (.leaf 456379613638320264) (.leaf 34))) (.three (.three (.leaf 101417509361362426) (.leaf 608505975398258406) (.leaf 608505515035861882)) (.leaf 2731) (.leaf 1176429920256))) (.two (.leaf 171142008520310784) (.leaf 10)))))) (.two (.three (.three (.leaf 7302074918725051136) (.leaf 288815175319325319) (.three (.three (.leaf 3419004343984566594) (.leaf 138469889078227183340) (.leaf 3237)) (.leaf 7302071943266410060) (.three (.leaf 405) (.three (.leaf 58416501293735761238) (.three (.leaf 77888667609259312363) (.leaf 3237) (.leaf 101417489171495979)) (.two (.leaf 270) (.leaf 202836541334746215))) (.two (.leaf 17308584684349198699) (.leaf 1296))))) (.three (.leaf 3072) (.leaf 974707299039221677) (.leaf 15)) (.three (.leaf 29208237330912051819) (.leaf 553874718153856498292) (.three (.leaf 1366) (.leaf 433203861249196023) (.leaf 607)))) (.three (.three (.leaf 3072) (.three (.three (.leaf 540893281706345317) (.leaf 5769528122627102645) (.two (.leaf 7797657944493504830) (.three (.leaf 34617168892542152365) (.leaf 243676805100208128) (.three (.leaf 64178253195116544) (.leaf 76063114897915904) (.leaf 23))))) (.leaf 911) (.leaf 42785502130077696)) (.two (.three (.three (.leaf 140357839737719881728) (.leaf 1923176040875700882) (.three (.leaf 513) (.leaf 9507889362239488) (.leaf 1079))) (.leaf 21906243819938071370) (.three (.leaf 228) (.two (.leaf 57047336173436928) (.leaf 57047575774282752)) (.two (.two (.two (.three (.leaf 7302062717919754630) (.leaf 105268811401100677702) (.three (.leaf 891364627709952) (.two (.leaf 105268473973653338448) (.leaf 342284034296464469)) (.leaf 1188486170279936))) (.leaf 332702981778167193564)) (.leaf 577)) (.two (.two (.leaf 304) (.two (.leaf 97) (.two (.leaf 577606019688859624) (.leaf 97)))) (.two (.leaf 2049) (.two (.leaf 10696375532519424) (.leaf 683))))))) (.three (.three (.three (.leaf 342) (.leaf 3080556153365594112) (.leaf 342)) (.two (.two (.leaf 3080556153365594112) (.three (.leaf 7302063138133409014) (.leaf 171) (.leaf 822458815294451095))) (.leaf 55450020140688869288)) (.leaf 228)) (.leaf 21906179892651079885) (.two (.leaf 513) (.leaf 342))))) (.three (.three (.leaf 7302090122594719642) (.three (.three (.three (.leaf 3237) (.leaf 608506228247746395) (.leaf 77888667609259312363)) (.leaf 256) (.three (.three (.leaf 67611657687036360) (.leaf 385069752289796727) (.leaf 5760)) (.leaf 138203) (.leaf 45))) (.leaf 228189344693747712) (.two (.leaf 13862502791719696336) (.leaf 456379302489338614))) (.leaf 10)) (.leaf 228) (.three (.leaf 17544739125118796914) (.leaf 9714) (.two (.leaf 513) (.leaf 12850227386477520)))) (.three (.leaf 456) (.two (.two (.two (.three (.leaf 21392766785829323) (.leaf 193) (.three (.leaf 256713012780466176) (.leaf 405) (.three (.leaf 456) (.three (.leaf 27351837044416775172) (.leaf 50710178160149155) (.three (.leaf 1825624803636068993) (.leaf 7687) (.two (.leaf 32859265635899670528) (.leaf 1709502171107413059)))) (.leaf 456)))) (.two (.leaf 992612761673) (.leaf 456))) (.leaf 432)) (.leaf 256)) (.two (.leaf 974707269818065087) (.leaf 974707412818981948)))))) (.two (.two (.two (.three (.three (.leaf 2738284981275355645) (.leaf 15) (.leaf 974707265617556336)) (.two (.two (.two (.two (.two (.leaf 171) (.leaf 24508956672)) (.leaf 769)) (.leaf 69234339769232062287)) (.leaf 9736081269969264562)) (.leaf 7302067925442254241)) (.leaf 210536759606579822592)) (.leaf 350501906729262557828)) (.three (.three (.three (.leaf 233666858460074298027) (.leaf 623114500852022325026) (.leaf 46785946579239960576)) (.leaf 7302074918725051136) (.three (.leaf 9714) (.two (.leaf 1214) (.leaf 513)) (.leaf 17544739125118796914))) (.three (.leaf 15) (.three (.leaf 864) (.leaf 76) (.three (.leaf 203) (.leaf 5348187766259712) (.leaf 21392752248115467))) (.three (.three (.leaf 51) (.leaf 683) (.three (.three (.leaf 1859049797291) (.leaf 8215660823980355433) (.leaf 46156225141926916773)) (.leaf 25962876551821961899) (.leaf 97250979319195654022))) (.leaf 65719527485565704344) (.three (.leaf 405) (.leaf 456379982828569858) (.leaf 14604118060399853568)))) (.three (.three (.leaf 64178253195116544) (.leaf 42785502130077696) (.leaf 64178253195116544)) (.three (.three (.leaf 2081723331070918656) (.leaf 228) (.three (.leaf 76063114897915904) (.three (.leaf 2081723331070918656) (.leaf 683) (.leaf 360)) (.three (.leaf 38944333804629656182) (.leaf 2081723331070918656) (.three (.leaf 12981444793223738188) (.leaf 16902919707401948) (.leaf 513))))) (.three (.leaf 13) (.leaf 2081723331070918656) (.two (.leaf 256) (.leaf 203))) (.leaf 32859281780752670260)) (.leaf 3641)))) (.two (.three (.three (.two (.leaf 2731) (.three (.two (.leaf 64178253195116544) (.three (.leaf 19275216028434432) (.three (.leaf 64178253195116544) (.leaf 15385519558888478059) (.leaf 135)) (.leaf 203))) (.leaf 7797658604899751124) (.three (.leaf 64178253195116544) (.three (.leaf 961591884809526372) (.leaf 152126742883282801) (.two (.leaf 3080556153365594112) (.leaf 96267424903479945))) (.leaf 64178253195116544)))) (.three (.leaf 7302122296031078239) (.three (.leaf 228) (.three (.leaf 1782729255419904) (.three (.leaf 6963573642582) (.leaf 7302067678294597105) (.three (.leaf 721191017461231818) (.leaf 3846353549635625138) (.leaf 1217066724220678061))) (.leaf 38031572386789946)) (.two (.leaf 1337046941564928) (.leaf 607))) (.three (.two (.leaf 608505262682914639) (.leaf 29184)) (.leaf 304) (.leaf 13))) (.leaf 392143306752)) (.three (.leaf 392143306752) (.three (.leaf 1923189942495839702) (.leaf 1214) (.leaf 649)) (.three (.three (.leaf 392143306752) (.leaf 13862502828265040264) (.two (.leaf 608506406242885886) (.leaf 608505631455032130))) (.leaf 392143306752) (.leaf 392143306752))) (.three (.leaf 621910) (.two (.leaf 974707274878929857) (.three (.two (.leaf 4327146146529352613) (.leaf 607)) (.two (.two (.leaf 811339924921726230) (.leaf 342)) (.leaf 811339946130612229)) (.leaf 2053706861202023759))) (.leaf 57))) (.three (.three (.two (.two (.two (.leaf 2194538884748251357) (.three (.three (.leaf 33805828865271249) (.leaf 38944315042207690480) (.leaf 13)) (.three (.leaf 2194125636360049390) (.three (.leaf 1622) (.leaf 1622) (.leaf 7692704163707008045)) (.leaf 432)) (.three (.leaf 811339921994425665) (.leaf 456378860946048111) (.leaf 46156406372616533386)))) (.two (.leaf 974707259047546214) (.leaf 974707232024578549))) (.three (.three (.leaf 38944315822658248761) (.leaf 13) (.leaf 33805828941577666)) (.leaf 2194135556829214544) (.three (.leaf 7801323449571463168) (.leaf 811340177810784055) (.leaf 456379131840655393)))) (.leaf 57) (.leaf 3072)) (.three (.leaf 9736080674155812293) (.three (.three (.leaf 6016711237042176) (.leaf 14261834043359232) (.three (.leaf 42785502130077696) (.leaf 540) (.three (.leaf 1584651678197168) (.three (.leaf 18483336920498010715) (.leaf 240) (.leaf 810)) (.leaf 49288898453849505792)))) (.leaf 540893438760067421) (.leaf 342284017040621568)) (.three (.leaf 3529289760768) (.leaf 4855) (.three (.leaf 6016711237042176) (.leaf 228) (.leaf 4620872424281551294)))) (.three (.three (.leaf 256) (.leaf 607) (.three (.two (.leaf 6490723534996156767) (.leaf 1233613825819803648)) (.leaf 102) (.leaf 13862502746771310933))) (.leaf 1821) (.two (.leaf 649) (.leaf 9736082892494468892))))))) (.two (.two (.two (.three (.three (.three (.leaf 7302075569674082413) (.three (.leaf 34617168735762615865) (.two (.two (.two (.leaf 38944318788043963582) (.leaf 811339892244436310)) (.leaf 38944328504866905143)) (.leaf 2053)) (.three (.leaf 374287572633919684608) (.leaf 2158) (.three (.leaf 101417486530554539) (.two (.leaf 720) (.leaf 577)) (.leaf 1439)))) (.three (.two (.leaf 456) (.leaf 85571510343501333)) (.leaf 456) (.leaf 3419004344136513858))) (.leaf 7302074918725051136) (.three (.leaf 1923189942495839702) (.three (.leaf 17544739125118797312) (.two (.leaf 21392784248841342) (.leaf 21392762410349657)) (.three (.leaf 9) (.leaf 7130917948076548) (.leaf 5769528597889911882))) (.three (.two (.leaf 87626261795088763144) (.two (.leaf 2) (.two (.two (.leaf 577604278756048896) (.leaf 27351949098306002367)) (.leaf 17544739125118797312)))) (.leaf 912757378774990848) (.leaf 92312812325446350874)))) (.three (.leaf 4013507784552667) (.leaf 3072) (.two (.two (.leaf 974707455303221889) (.two (.three (.two (.leaf 1462062119804375275) (.three (.leaf 26) (.three (.leaf 7401686818409492616) (.leaf 8169652224) (.three (.two (.leaf 65719250933385054268) (.leaf 3)) (.leaf 3169296454079830) (.leaf 23))) (.three (.leaf 7401686818409492616) (.leaf 98035826688) (.two (.leaf 98035826688) (.leaf 7692771615457065742))))) (.two (.three (.leaf 171) (.three (.three (.two (.leaf 152126229795831808) (.leaf 8654292183940653967)) (.three (.leaf 4) (.leaf 15) (.leaf 94011264556225)) (.leaf 6338592908159659)) (.leaf 33) (.leaf 34)) (.three (.leaf 222841502863651) (.leaf 222841304229483) (.leaf 891365415424591))) (.two (.three (.leaf 4) (.leaf 29) (.two (.leaf 1) (.leaf 121895678899554112))) (.leaf 155778625213005581257))) (.three (.leaf 891364627709952) (.three (.leaf 147053740072) (.three (.leaf 120198504953767949) (.three (.three (.leaf 53421556690991692) (.leaf 5634304807253030) (.leaf 3601902737818446185)) (.leaf 216601763565271236) (.leaf 1056432151359944)) (.leaf 23)) (.leaf 98035826688)) (.leaf 102))) (.leaf 2194124034096572407))) (.leaf 65719077485737111638))) (.two (.leaf 32859572444973869668) (.three (.three (.three (.leaf 2924127461253990535) (.leaf 304) (.leaf 140357839737719881728)) (.leaf 2053) (.three (.leaf 171142008520310784) (.three (.leaf 38031589089286098) (.two (.leaf 668523470782464) (.two (.leaf 342284441882514222) (.leaf 21889))) (.leaf 34617168735762615865)) (.leaf 228))) (.two (.leaf 7797657952755919688) (.three (.leaf 11) (.two (.two (.two (.leaf 308403708583231146) (.leaf 38)) (.leaf 806895430)) (.leaf 38)) (.leaf 7131021462862510))) (.three (.two (.three (.leaf 55710289231872) (.leaf 320) (.three (.leaf 12981559484434121351) (.two (.leaf 25963092340044291018) (.leaf 25963092340044291018)) (.leaf 147866695361548517376))) (.leaf 13537676057556905)) (.three (.leaf 304) (.three (.two (.leaf 6490719137955490475) (.leaf 114)) (.leaf 152) (.leaf 5711175119536128)) (.leaf 152)) (.leaf 20514026053288956815))))) (.three (.three (.three (.three (.leaf 57047336173436928) (.leaf 228) (.two (.leaf 21889) (.three (.three (.leaf 45) (.three (.leaf 683) (.leaf 36966673843112369224) (.leaf 540)) (.leaf 540)) (.leaf 607) (.leaf 38031563994869016)))) (.three (.leaf 13) (.three (.leaf 7797708883864031691) (.leaf 1024) (.leaf 135)) (.leaf 2796658)) (.leaf 7302120287417995376)) (.leaf 187145835665772283441) (.three (.leaf 2731) (.three (.leaf 5769528122627102645) (.three (.three (.leaf 64178253195116544) (.leaf 36966673840387129344) (.leaf 2731)) (.leaf 2162) (.leaf 32859265635899670528)) (.leaf 540893361244808674)) (.three (.leaf 62381347779004954124) (.leaf 32859265635899670528) (.leaf 32859265635899670528)))) (.three (.three (.leaf 21393634687451137) (.two (.three (.leaf 9736259878308251516) (.two (.two (.leaf 73526870110) (.leaf 608507443906443485)) (.leaf 9793)) (.leaf 92312812325446350874)) (.leaf 513)) (.leaf 17544739125118797312)) (.three (.three (.two (.leaf 405) (.leaf 456)) (.leaf 3419004348351815595) (.leaf 114095214615042683)) (.leaf 7302124894721620204) (.three (.leaf 4105) (.leaf 34617168735762615865) (.leaf 1619))) (.leaf 2049)) (.three (.three (.two (.leaf 2194268310471563474) (.leaf 2194134795999235069)) (.two (.leaf 65719542210955780458) (.leaf 65719499856949453847)) (.leaf 607)) (.leaf 57) (.leaf 3072)))) (.two (.three (.three (.three (.leaf 811340212201677109) (.two (.leaf 2194162089894363303) (.leaf 4105)) (.leaf 2310767230210619079)) (.three (.three (.leaf 1217009838366654464) (.three (.leaf 105762502213632) (.leaf 26) (.leaf 51)) (.leaf 57)) (.leaf 15) (.three (.leaf 4011260701855966) (.leaf 4011193731783828) (.three (.leaf 211527035653600) (.leaf 594243085139968) (.leaf 540893261496290873)))) (.leaf 3072)) (.three (.leaf 3072) (.two (.two (.leaf 64178253195116544) (.leaf 3651211141442958504)) (.leaf 294107481216)) (.three (.three (.leaf 228) (.leaf 55450074086776438958) (.three (.leaf 405) (.leaf 5128469442335202351) (.leaf 73933347724876620683))) (.two (.leaf 60919710996435902) (.leaf 158643753320448)) (.leaf 7302123224656520328))) (.three (.leaf 2305) (.leaf 7302074918725051136) (.leaf 513))) (.three (.three (.leaf 7302074918725051136) (.two (.leaf 911) (.leaf 17544739125118797312)) (.three (.leaf 7302085469805023525) (.three (.leaf 1619) (.leaf 17308584793209036716) (.leaf 34617168735762615865)) (.three (.leaf 456) (.leaf 3419004343645255703) (.three (.leaf 12981454089675118650) (.leaf 456) (.leaf 304))))) (.three (.leaf 3072) (.three (.two (.leaf 3651080914310042562) (.leaf 1462069147713235175)) (.leaf 811348644734251437) (.three (.three (.leaf 911) (.two (.leaf 1903776029256692) (.leaf 2163582022778465723)) (.leaf 10696395646355478)) (.leaf 1619) (.three (.two (.leaf 211526995996854) (.leaf 3245359804972276616)) (.leaf 3846417414254605647) (.leaf 911)))) (.two (.leaf 4011467378826278) (.two (.leaf 4011292754010778) (.leaf 4011214238233723)))) (.three (.three (.three (.leaf 911) (.leaf 13) (.three (.leaf 3846352103142778399) (.leaf 135) (.three (.two (.leaf 513426066983622941) (.leaf 1081786618381566758)) (.leaf 8451476737786397) (.leaf 405)))) (.leaf 7302159265285520952) (.three (.three (.two (.leaf 114) (.leaf 540)) (.leaf 57047336173436928) (.leaf 405)) (.leaf 228) (.leaf 55450039813078561515))) (.leaf 3072) (.two (.three (.three (.leaf 203) (.three (.leaf 2162) (.leaf 64178253195116544) (.leaf 64178253195116544)) (.leaf 5769528122627102645)) (.three (.leaf 64178253195116544) (.leaf 182759784565285258) (.three (.three (.two (.three (.leaf 64178253195116544) (.leaf 21392751065038848) (.two (.leaf 304) (.leaf 5402853470367267174))) (.leaf 171142354023097924)) (.leaf 23) (.two (.leaf 304252607848669189) (.leaf 1732813800176713930))) (.leaf 64178253195116544) (.leaf 64178253195116544))) (.leaf 152)) (.two (.leaf 911) (.two (.leaf 7797657797312685856) (.leaf 147053740448)))))))) (.two (.two (.leaf 43571478528) (.two (.three (.leaf 10397945730350137344) (.three (.three (.leaf 17544739125118796914) (.leaf 17544739125118797312) (.leaf 21392787142381696)) (.leaf 1024) (.leaf 123083270700856999621)) (.three (.leaf 456) (.three (.two (.leaf 668523470782464) (.leaf 4868122039915985271)) (.leaf 2049) (.two (.leaf 1214) (.leaf 294107480155))) (.leaf 64178253195116544))) (.three (.two (.leaf 3080556153365594112) (.three (.three (.leaf 19) (.leaf 961592184813631544) (.leaf 540893270888516496)) (.three (.leaf 304) (.two (.three (.leaf 19365101568) (.leaf 3898832554259026440) (.two (.leaf 19365101568) (.leaf 26))) (.three (.leaf 107202337773743) (.leaf 38) (.three (.two (.leaf 38) (.leaf 68)) (.leaf 5848243322404995072) (.leaf 228190025238757695)))) (.two (.leaf 668523470782464) (.leaf 4868043534312888188))) (.three (.leaf 152) (.three (.three (.leaf 17) (.leaf 38944314850963816657) (.leaf 173476973196455529)) (.leaf 1782729255419904) (.three (.three (.leaf 90) (.three (.leaf 114) (.three (.two (.leaf 528216075679972) (.two (.leaf 2817152403626515) (.three (.two (.two (.leaf 2376996758435833) (.leaf 13538166010734794)) (.leaf 180297753832096958)) (.leaf 528216075679972) (.leaf 961597022784837622)))) (.leaf 528216075679972) (.three (.two (.two (.two (.leaf 528216075679972) (.leaf 2817177105269922)) (.two (.leaf 114) (.two (.leaf 15385559315478060361) (.leaf 208679464246511)))) (.two (.two (.two (.leaf 528216075679972) (.leaf 7336334384445)) (.two (.leaf 26) (.leaf 1652539097088))) (.two (.two (.leaf 107202179972613) (.leaf 107202179901487)) (.two (.leaf 811339892747551810) (.two (.leaf 8654292203387777206) (.leaf 4868092661732226243)))))) (.two (.two (.leaf 2026079767033959702) (.leaf 9736185323464452485)) (.two (.two (.two (.two (.leaf 1923192135898008611) (.two (.leaf 90) (.leaf 80132335036487537))) (.leaf 469526422243124)) (.two (.leaf 26) (.two (.leaf 108311934998282050) (.leaf 1923192031202977554)))) (.two (.two (.leaf 1923192074538295050) (.leaf 114)) (.leaf 114)))) (.leaf 27))) (.leaf 19365101568)) (.leaf 866813716619051464)) (.leaf 173476990899311155) (.leaf 114))) (.two (.leaf 34617186131574691512) (.leaf 24066844948168704))))) (.two (.three (.leaf 48133910140247632) (.leaf 15) (.two (.leaf 11102687042710298204) (.leaf 432))) (.leaf 16653786648567349248)) (.three (.three (.leaf 216601622008715929) (.leaf 7302096762682839896) (.two (.leaf 3085) (.leaf 30771086461828262965))) (.leaf 17544739125118797312) (.leaf 15385520218719412609))))) (.two (.three (.two (.three (.two (.leaf 973) (.leaf 973)) (.two (.leaf 57) (.leaf 17807314282368887)) (.three (.three (.two (.leaf 57047805489477693) (.leaf 1821)) (.three (.leaf 540) (.two (.leaf 540) (.leaf 540)) (.leaf 5293934641152)) (.leaf 216601615515125575)) (.leaf 7302069621124300531) (.three (.two (.leaf 138469889078227183340) (.leaf 1537)) (.leaf 3419004343854887446) (.leaf 114)))) (.three (.two (.leaf 31190631052826640384) (.three (.leaf 1387831844292496967) (.three (.leaf 1732812881339235102) (.leaf 26) (.leaf 405)) (.two (.three (.leaf 203) (.three (.leaf 58416500774573446796) (.leaf 540) (.leaf 2158)) (.two (.leaf 13862502694927119993) (.leaf 342))) (.leaf 912758572429958987)))) (.three (.leaf 17544739125118796914) (.three (.leaf 1825514757549981696) (.three (.leaf 4327147203256380387) (.leaf 4327155507392622896) (.leaf 202838964273087978)) (.leaf 15385408400126873630)) (.three (.three (.three (.leaf 4642701418361) (.three (.leaf 68) (.leaf 240) (.leaf 21392751470086654)) (.leaf 15595315579417511123)) (.leaf 21392757796051435) (.leaf 405)) (.three (.leaf 9) (.leaf 21392751065038848) (.leaf 7130917350011619)) (.leaf 21392760164654482))) (.three (.leaf 342) (.three (.leaf 348572003462) (.leaf 142458067267233468) (.three (.leaf 17) (.leaf 1282117360583800588) (.leaf 325055143732144299))) (.three (.leaf 1782729255419904) (.three (.three (.three (.leaf 132054018919993) (.leaf 76) (.leaf 2674093961156223)) (.leaf 57) (.two (.leaf 114096633894032355) (.two (.leaf 1949414440801665024) (.leaf 1070845538758782)))) (.three (.leaf 57) (.leaf 1584648227039915) (.leaf 22537219229012120)) (.leaf 57)) (.three (.two (.leaf 17) (.leaf 148563109515605)) (.three (.leaf 54703700707737678917) (.leaf 57) (.leaf 180)) (.leaf 9)))))) (.three (.two (.leaf 228) (.two (.leaf 228) (.two (.three (.leaf 67611658011971805) (.three (.leaf 228) (.leaf 2564234723494603056) (.leaf 121895678899554112)) (.three (.leaf 228) (.leaf 152) (.three (.two (.leaf 7302059102954424502) (.leaf 5076600958009323)) (.leaf 30049625638682827) (.three (.two (.leaf 2053704294345931436) (.leaf 99040514189995)) (.leaf 45) (.leaf 152))))) (.three (.three (.two (.leaf 51) (.leaf 152)) (.three (.leaf 30049625638682827) (.leaf 228) (.two (.leaf 9507892252191260) (.leaf 9507890656356127))) (.leaf 405670122285139754)) (.three (.three (.leaf 147053740077) (.leaf 147053740178) (.leaf 152)) (.leaf 2878) (.two (.leaf 50708743302599435) (.leaf 276939778156454366679))) (.three (.leaf 97250979319195654022) (.leaf 228) (.three (.leaf 1188486170279936) (.leaf 68) (.leaf 270))))))) (.leaf 15) (.leaf 3072)) (.three (.three (.leaf 20514026053288956815) (.leaf 152) (.three (.three (.leaf 68) (.three (.leaf 90) (.two (.leaf 6338592908159659) (.leaf 102)) (.three (.leaf 25963092340044291018) (.leaf 30) (.leaf 2855589407482913))) (.leaf 13537632523287469)) (.leaf 46156406162723175437) (.leaf 911))) (.leaf 64178253195116544) (.two (.two (.leaf 342291118368775938) (.two (.leaf 21906239563483634747) (.three (.leaf 9507898827577147) (.leaf 304) (.leaf 2674093883129856)))) (.three (.two (.three (.leaf 228) (.leaf 28523895853063616) (.three (.leaf 405) (.three (.leaf 27742486187049137944) (.two (.three (.three (.three (.two (.two (.leaf 36470404408479058014) (.leaf 36469440487914340091)) (.two (.leaf 36469445124185088042) (.leaf 396162058300521))) (.leaf 54) (.two (.leaf 12322332658450636799) (.leaf 3126638995601713))) (.leaf 2311874597618696309) (.leaf 160)) (.leaf 175251335822360144713) (.three (.leaf 1408576201813258) (.leaf 160) (.leaf 21104965075400162))) (.leaf 5128469445649295752)) (.leaf 405)) (.leaf 405))) (.leaf 2674093883129856)) (.three (.leaf 203) (.leaf 973) (.leaf 891364627709952)) (.leaf 1366))))) (.three (.two (.three (.two (.three (.leaf 304) (.leaf 76) (.two (.leaf 29) (.leaf 304))) (.leaf 9637637246540888)) (.three (.leaf 911) (.leaf 152) (.leaf 20514026053288956815)) (.two (.two (.three (.leaf 243694152857615008) (.two (.leaf 10696375532519424) (.leaf 2005570412347392)) (.three (.three (.leaf 1782748627888265) (.leaf 1299610681052682016) (.leaf 135)) (.leaf 2599219324081053715) (.leaf 2163573265928194411))) (.leaf 97)) (.three (.three (.three (.leaf 68) (.two (.leaf 2599230514809612818) (.leaf 171)) (.three (.leaf 45) (.three (.leaf 5476544539619067172) (.leaf 27742486187049137944) (.leaf 30)) (.leaf 342284137397853568))) (.leaf 228) (.three (.leaf 4283381339652096) (.leaf 101417759677019962) (.three (.two (.leaf 1782729255419904) (.two (.leaf 1782729255419904) (.leaf 5769528160124505223))) (.leaf 67611707033856100) (.leaf 4327177561514834797)))) (.leaf 9637631491552971) (.leaf 32859281654119320211)))) (.three (.leaf 144402113487799121) (.leaf 144402113487799121) (.three (.leaf 304) (.three (.leaf 114) (.leaf 2162) (.two (.leaf 114) (.three (.two (.leaf 1188493734212066) (.leaf 114)) (.leaf 68) (.two (.two (.leaf 22844700478144512) (.two (.two (.two (.leaf 684651571764595786) (.leaf 49)) (.leaf 114)) (.leaf 334261941227524))) (.leaf 114))))) (.leaf 152)))) (.three (.leaf 7302074918725051136) (.three (.leaf 24644589134554853294) (.three (.two (.leaf 17544739125118797312) (.leaf 810)) (.leaf 260215998101729939) (.leaf 513)) (.leaf 17544739125118796914)) (.two (.leaf 144402113487799121) (.two (.three (.three (.leaf 10953348213672259520) (.two (.leaf 683) (.leaf 1155)) (.leaf 12322226697930859842)) (.leaf 216601647293107100) (.three (.leaf 138469889078227183340) (.leaf 114) (.leaf 3419004342809348680))) (.two (.two (.leaf 17308592802057624970) (.leaf 17308592802057624970)) (.two (.leaf 36763435008) (.leaf 2434029231237354955)))))) (.three (.leaf 621910) (.two (.leaf 43812354181199560704) (.two (.leaf 365) (.three (.two (.leaf 2194133508092410773) (.leaf 1282126663081343387)) (.leaf 65719495769042448377) (.leaf 811341045588030677)))) (.leaf 15)))))))
private def rate314 (k : ℕ) : ℕ := rate tariff314 k

private def tariff325 : RateTree := (.two (.two (.two (.two (.three (.three (.three (.two (.leaf 40612800850034688) (.leaf 2646967320576)) (.leaf 40612800850034688) (.three (.leaf 3565459682997047) (.two (.leaf 152) (.leaf 86)) (.leaf 456))) (.two (.three (.three (.leaf 13) (.three (.leaf 68) (.leaf 18050133711126528) (.two (.leaf 846100017709056) (.leaf 304))) (.leaf 152)) (.leaf 21392908291906178) (.leaf 683)) (.leaf 2005570412347392)) (.leaf 64178253195116544)) (.three (.two (.leaf 51424739535749391) (.two (.three (.three (.leaf 51) (.two (.two (.leaf 15) (.leaf 15)) (.leaf 203)) (.two (.leaf 57) (.leaf 57))) (.three (.leaf 22) (.three (.leaf 26) (.leaf 17) (.leaf 68)) (.leaf 15)) (.leaf 15)) (.leaf 17))) (.two (.two (.three (.three (.three (.leaf 19015835692543466) (.leaf 48133691140155281) (.leaf 48133690522109051)) (.leaf 48133693537878337) (.leaf 34267068603747651)) (.leaf 152) (.leaf 48133695261686662)) (.three (.three (.leaf 48133708401369213) (.leaf 28523668086718464) (.three (.leaf 102) (.three (.leaf 12850150726405369) (.leaf 12850150726405369) (.leaf 23)) (.leaf 18050133711126528))) (.two (.leaf 48133696925363336) (.leaf 48133692353636766)) (.leaf 48133694234824613))) (.three (.three (.three (.leaf 19015778724478976) (.leaf 48133692227297405) (.leaf 34)) (.leaf 48133695981868702) (.leaf 203)) (.leaf 48133703037576883) (.leaf 1366))) (.leaf 2731)) (.two (.two (.two (.three (.three (.leaf 38) (.two (.leaf 5) (.leaf 1504181466869972)) (.leaf 304)) (.leaf 228) (.leaf 13537830185212721)) (.leaf 2592)) (.leaf 6145)) (.two (.two (.leaf 96267379792674816) (.three (.leaf 501403771239171) (.three (.three (.leaf 288) (.leaf 12254478353) (.leaf 456)) (.leaf 456) (.leaf 456)) (.leaf 456))) (.leaf 96267379792674816)))) (.three (.two (.two (.three (.leaf 1) (.three (.leaf 20308487754590112) (.three (.three (.three (.leaf 2005601228590576) (.leaf 2005571878347156) (.leaf 2005571163207344)) (.leaf 17) (.leaf 270)) (.leaf 51) (.three (.leaf 17) (.leaf 38) (.leaf 68))) (.leaf 86)) (.leaf 288)) (.leaf 171)) (.leaf 108302388467224369)) (.three (.leaf 64178253195116544) (.two (.three (.leaf 38) (.leaf 22) (.three (.leaf 1782729255419904) (.leaf 96) (.two (.leaf 111421046434146) (.leaf 111420802314918)))) (.leaf 228)) (.leaf 45689400956289024)) (.three (.leaf 228) (.three (.three (.leaf 1) (.leaf 203) (.leaf 15)) (.leaf 15) (.three (.leaf 228) (.two (.leaf 15) (.leaf 14261834043359232)) (.three (.leaf 9) (.leaf 152) (.leaf 34)))) (.two (.two (.leaf 34267068603747651) (.three (.leaf 9025610906648047) (.three (.leaf 180298491385092357) (.leaf 28523668086718464) (.leaf 18050133711126528)) (.three (.leaf 7) (.leaf 50709109811902024) (.leaf 24508956672)))) (.two (.leaf 34267068603747651) (.leaf 34267068603747651)))))) (.two (.three (.two (.three (.leaf 16044563298779136) (.three (.leaf 42785502130077696) (.three (.leaf 8022283839596148) (.leaf 19015916179463260) (.leaf 588214960128)) (.leaf 2674093883129856)) (.three (.leaf 16044563298779136) (.three (.leaf 43) (.leaf 40612800850034688) (.leaf 102)) (.leaf 15))) (.three (.three (.two (.leaf 152) (.leaf 26710883252766773)) (.leaf 15) (.leaf 18050398077870729)) (.two (.leaf 68534101434433536) (.leaf 32089133572526518)) (.three (.two (.leaf 2674093883129856) (.three (.leaf 28523668086718464) (.two (.leaf 18050133711126528) (.leaf 18050133711126528)) (.leaf 18050398077870729))) (.leaf 114095497076779552) (.three (.three (.three (.leaf 5711178100624609) (.leaf 30049625638682827) (.leaf 10587869283017)) (.leaf 18050398077870729) (.three (.leaf 1584652464074036) (.leaf 50708743265277270) (.leaf 23))) (.three (.leaf 50709109811902024) (.leaf 50709109811902024) (.leaf 12677185816319318)) (.leaf 5711178100624609))))) (.two (.three (.leaf 535422973200264) (.two (.two (.leaf 4084826112) (.leaf 43)) (.leaf 228)) (.leaf 228)) (.leaf 13355485711776665)) (.three (.three (.leaf 152) (.two (.two (.leaf 1025) (.leaf 171)) (.leaf 228)) (.three (.leaf 683) (.three (.three (.two (.leaf 111422048169665) (.leaf 193)) (.leaf 3169296454079830) (.leaf 40612800850034688)) (.leaf 1214) (.leaf 40612800850034688)) (.three (.leaf 1025) (.leaf 40612800850034688) (.leaf 40612800850034688)))) (.three (.leaf 8022281649389568) (.leaf 2428) (.three (.leaf 13) (.three (.three (.leaf 90) (.leaf 180) (.leaf 304)) (.leaf 40612800850034688) (.leaf 76)) (.leaf 304))) (.leaf 64178253195116544))) (.three (.three (.two (.three (.leaf 21396888528868806) (.two (.leaf 683) (.leaf 2005570412347392)) (.leaf 22844843512260440)) (.leaf 8022281649389568)) (.leaf 64178253195116544) (.three (.leaf 28912839134412080) (.leaf 40612800850034688) (.two (.leaf 28912839134412080) (.leaf 384)))) (.two (.leaf 77100904358432213) (.three (.leaf 228) (.two (.two (.leaf 769) (.three (.leaf 114095497076779553) (.leaf 114095497076779553) (.leaf 12850150726405370))) (.three (.leaf 11268655711568273) (.three (.leaf 1619) (.three (.leaf 48133692257648461) (.two (.leaf 203) (.leaf 2674113212737021)) (.leaf 2141691787734229)) (.leaf 19015916179463260)) (.three (.leaf 96268075658532748) (.leaf 96268075658532748) (.leaf 405)))) (.leaf 42785811403792333))) (.three (.two (.leaf 256714868422753992) (.leaf 20307624539958104)) (.three (.leaf 228) (.three (.leaf 102) (.leaf 607) (.two (.leaf 28912839134412080) (.leaf 228))) (.leaf 228)) (.leaf 228))))) (.two (.two (.three (.two (.three (.three (.two (.leaf 40612800850034688) (.leaf 907740684)) (.leaf 68534101434433536) (.leaf 1821)) (.three (.three (.three (.leaf 10696375532519424) (.leaf 540) (.leaf 135)) (.two (.leaf 203) (.leaf 14261856340382439)) (.leaf 810)) (.leaf 607) (.three (.leaf 154201728227475456) (.leaf 85571020570701652) (.leaf 405))) (.leaf 1024)) (.three (.leaf 228) (.leaf 1025) (.three (.leaf 228) (.two (.two (.leaf 513) (.leaf 228)) (.leaf 1)) (.leaf 607)))) (.three (.leaf 40612800850034688) (.three (.three (.leaf 3072) (.leaf 810) (.three (.three (.leaf 540) (.leaf 576) (.three (.leaf 540) (.leaf 480) (.three (.leaf 21392752718047228) (.leaf 640) (.leaf 1056432151359944)))) (.two (.leaf 1079) (.leaf 1024)) (.leaf 2005570412347392))) (.leaf 304) (.three (.three (.leaf 51400576075825152) (.leaf 135) (.three (.leaf 360) (.three (.leaf 51400576075825152) (.three (.leaf 160) (.leaf 320) (.three (.leaf 427) (.leaf 51400576075825152) (.leaf 107))) (.leaf 240)) (.leaf 911))) (.leaf 114094672346873856) (.leaf 51400576075825152))) (.leaf 64178253195116544)) (.three (.leaf 15) (.three (.leaf 2731) (.three (.three (.leaf 137068202868867072) (.leaf 12677185816319318) (.three (.leaf 288) (.three (.leaf 1214) (.leaf 50709109811902024) (.leaf 22537382138623122)) (.two (.leaf 108300810770364256) (.leaf 81225601700069376)))) (.three (.leaf 1584659873474532) (.leaf 2158) (.leaf 1214)) (.leaf 18050133711126528)) (.leaf 5935771427456296)) (.leaf 228))) (.three (.three (.three (.three (.three (.three (.three (.leaf 480) (.leaf 120) (.three (.three (.two (.two (.leaf 8253417700645) (.leaf 14261834447889393)) (.two (.leaf 14261834824508899) (.leaf 14261834316296712))) (.leaf 1279) (.leaf 1279)) (.leaf 25700288037912576) (.leaf 720))) (.three (.leaf 14261893216557270) (.leaf 1214) (.leaf 304)) (.leaf 14261893216557270)) (.leaf 1214) (.two (.three (.leaf 23) (.leaf 38550432056868864) (.leaf 50708743265277270)) (.leaf 38550432056868864))) (.leaf 18050133711126528) (.leaf 57047357788256103)) (.leaf 304) (.three (.leaf 28524374872088917) (.leaf 18050133711126528) (.three (.leaf 891364627709952) (.three (.three (.leaf 5348290197150730) (.two (.two (.leaf 5348205599618348) (.leaf 152)) (.leaf 720)) (.leaf 5348197533153865)) (.leaf 2674093883129856) (.leaf 90)) (.leaf 38550432056868864)))) (.leaf 228) (.three (.two (.two (.two (.leaf 43) (.leaf 330871163058)) (.two (.two (.two (.leaf 18050977353577099) (.two (.leaf 188022226157568) (.two (.leaf 15) (.leaf 18050977353577099)))) (.leaf 680804383)) (.leaf 15))) (.three (.three (.leaf 102) (.leaf 17) (.two (.leaf 68) (.leaf 98035826688))) (.leaf 228) (.two (.two (.leaf 29) (.leaf 15)) (.leaf 282044222842639)))) (.leaf 76) (.leaf 15))) (.two (.three (.three (.leaf 85571940825331323) (.three (.leaf 13538185117870678) (.leaf 810) (.three (.three (.leaf 1366) (.leaf 1439) (.leaf 45)) (.leaf 540) (.leaf 135))) (.leaf 607)) (.leaf 38550432056868864) (.three (.three (.two (.leaf 228) (.leaf 228)) (.leaf 40612800850034688) (.two (.leaf 304) (.leaf 304))) (.leaf 68534101434433536) (.leaf 171))) (.leaf 11911353319152)) (.three (.leaf 64178253195116544) (.three (.three (.three (.two (.two (.leaf 203) (.leaf 9507889362239488)) (.leaf 152)) (.leaf 152) (.three (.leaf 891366484368691) (.three (.two (.two (.leaf 891365385767196) (.leaf 891364692774998)) (.leaf 891364747553699)) (.leaf 30) (.leaf 891364794306663)) (.two (.three (.leaf 891365103963648) (.two (.three (.three (.two (.leaf 17) (.two (.leaf 17) (.two (.leaf 17) (.two (.leaf 17) (.two (.leaf 17) (.leaf 17)))))) (.leaf 3338873198495409) (.leaf 6677694586373962)) (.leaf 17807255464013571) (.leaf 104338996979227)) (.leaf 76066930995533583)) (.three (.three (.leaf 17) (.two (.leaf 352144061986348) (.leaf 17)) (.leaf 20306402533624944)) (.three (.leaf 17) (.leaf 3169487972104593) (.leaf 6016711781880862)) (.leaf 17))) (.two (.leaf 26) (.two (.leaf 38032133464762217) (.two (.leaf 23) (.leaf 2538700108782293))))))) (.three (.leaf 134479906) (.three (.leaf 38) (.three (.leaf 3169296454079830) (.leaf 2112864302719887) (.leaf 134479885)) (.leaf 68)) (.two (.leaf 102) (.three (.three (.two (.leaf 16902914421759090) (.two (.leaf 240) (.leaf 152))) (.leaf 25354371632638635) (.leaf 152)) (.leaf 90) (.leaf 2674094892998500)))) (.leaf 152)) (.leaf 4855) (.three (.leaf 1366) (.three (.three (.three (.leaf 38550432056868864) (.leaf 15) (.leaf 38550432056868864)) (.leaf 1439) (.leaf 38550432056868864)) (.leaf 38550432056868864) (.leaf 34)) (.leaf 40612800850034688))) (.three (.leaf 51400576075825152) (.three (.two (.leaf 1619) (.leaf 57825648085303296)) (.three (.leaf 1079) (.three (.leaf 1584648374011893) (.leaf 3) (.three (.leaf 4512543087707943) (.leaf 1878105688972493) (.three (.leaf 80) (.three (.leaf 556474548864497) (.two (.two (.leaf 86) (.two (.leaf 34) (.leaf 330870915073))) (.two (.two (.leaf 86) (.leaf 2112864328955220)) (.leaf 6677695243123829))) (.two (.two (.leaf 203) (.two (.leaf 2112864353222522) (.leaf 86))) (.two (.leaf 86) (.two (.leaf 330870915073) (.leaf 34))))) (.leaf 10)))) (.leaf 576)) (.leaf 38550432056868864)) (.leaf 433203420159530935))))) (.two (.three (.three (.leaf 64178253195116544) (.three (.three (.leaf 228190240428502027) (.leaf 5348187766259712) (.leaf 40612800850034688)) (.leaf 40612800850034688) (.leaf 4855)) (.three (.leaf 304) (.two (.three (.leaf 51400576075825152) (.leaf 114094672346873856) (.three (.leaf 540) (.leaf 135) (.leaf 51400576075825152))) (.leaf 10696375532519424)) (.three (.leaf 102801152151650304) (.three (.leaf 607) (.leaf 85571004260155392) (.leaf 810)) (.three (.three (.two (.leaf 2005570412347392) (.leaf 2005570412347392)) (.leaf 45) (.leaf 1079)) (.leaf 1188486170279936) (.leaf 22844722371229468))))) (.three (.leaf 456) (.two (.two (.leaf 114) (.leaf 342)) (.leaf 15)) (.two (.three (.three (.leaf 8022399145720324) (.three (.leaf 1214) (.leaf 4753944681119744) (.leaf 1214)) (.three (.three (.leaf 1214) (.leaf 1214) (.leaf 288)) (.leaf 12677185816319318) (.leaf 1214))) (.leaf 171) (.leaf 7914304695168798)) (.three (.leaf 237965765866784) (.three (.leaf 50709109811902024) (.leaf 8022399145720324) (.two (.two (.two (.leaf 14261837143345120) (.two (.leaf 14261837143345120) (.leaf 205602411622485901))) (.leaf 14261837143345120)) (.leaf 14261837143345120))) (.two (.two (.three (.leaf 24067350857111730) (.three (.leaf 68) (.leaf 171) (.leaf 18050133711126528)) (.three (.leaf 28523668086718464) (.leaf 270) (.leaf 28523668086718464))) (.two (.two (.leaf 28523668086718464) (.leaf 28523668086718464)) (.two (.leaf 28523668086718464) (.leaf 28523668086718464)))) (.three (.three (.leaf 18050133711126528) (.leaf 171) (.two (.leaf 68) (.two (.leaf 68) (.leaf 68)))) (.leaf 18050133711126528) (.three (.leaf 28523668086718464) (.three (.leaf 270) (.leaf 951862964280982) (.leaf 76)) (.leaf 28523668086718464))))))) (.three (.leaf 40612800850034688) (.leaf 228) (.three (.leaf 85571190453809193) (.leaf 607) (.two (.leaf 43) (.leaf 607))))) (.three (.two (.three (.leaf 911) (.three (.three (.leaf 1366) (.leaf 1504195222322645) (.three (.two (.leaf 43) (.leaf 86)) (.three (.leaf 24760128547499) (.leaf 228) (.leaf 180)) (.leaf 228))) (.leaf 1504220372670440) (.leaf 152)) (.two (.leaf 475949609791586) (.leaf 43))) (.three (.three (.leaf 441161220199) (.three (.leaf 405) (.leaf 43) (.leaf 28523670855046032)) (.three (.three (.three (.three (.leaf 67611761937086585) (.three (.leaf 80) (.three (.leaf 50708743265277270) (.leaf 50708743265277270) (.leaf 427)) (.leaf 45074438458024240)) (.leaf 240)) (.leaf 1439) (.leaf 405)) (.leaf 19015782740978060) (.two (.two (.leaf 1504180724392921) (.leaf 1504178603383991)) (.leaf 475931539009481))) (.leaf 810) (.leaf 810))) (.leaf 1504284700804693) (.three (.leaf 1504244427475912) (.leaf 40612800850034688) (.leaf 951876369932034)))) (.three (.three (.three (.leaf 405) (.leaf 114094672346873856) (.three (.leaf 51400576075825152) (.leaf 607) (.three (.two (.leaf 1584648227039915) (.leaf 1584648227039915)) (.leaf 540) (.leaf 540)))) (.three (.leaf 85571004260155392) (.three (.leaf 475937513633220) (.three (.leaf 576) (.leaf 51400576075825152) (.leaf 540)) (.leaf 475932446256535)) (.leaf 346953888511819776)) (.leaf 304)) (.leaf 64178253195116544) (.leaf 346953888511819776)) (.three (.three (.leaf 102801152151650304) (.leaf 475951148572619) (.three (.three (.leaf 1214) (.leaf 30459600637526016) (.three (.leaf 2877) (.three (.leaf 67611658527286860) (.leaf 720) (.leaf 8022399145720324)) (.three (.leaf 90) (.three (.leaf 8022399145720324) (.leaf 90) (.three (.two (.two (.two (.leaf 30459600637526016) (.leaf 30459600637526016)) (.two (.leaf 441161220097) (.leaf 30459600637526016))) (.leaf 475931269278597)) (.leaf 30459600637526016) (.leaf 90))) (.leaf 475931371469730)))) (.leaf 11871503667896344) (.three (.leaf 304) (.leaf 19015780204138072) (.three (.two (.leaf 392143307080) (.leaf 22537382138623122)) (.leaf 33805828843518180) (.leaf 8451518301983671))))) (.two (.leaf 1024) (.leaf 228)) (.leaf 54153665439888277)))))) (.two (.two (.two (.three (.three (.three (.three (.leaf 102) (.leaf 42785586742972359) (.three (.leaf 270) (.leaf 152) (.leaf 152))) (.three (.three (.three (.three (.leaf 12850215383667634) (.leaf 60099685702994991) (.leaf 22537382138623122)) (.leaf 1439) (.leaf 288)) (.leaf 152126229795831808) (.leaf 2731)) (.three (.leaf 810) (.leaf 1214) (.three (.three (.three (.leaf 40) (.leaf 360) (.two (.leaf 48133689985581571) (.leaf 3169321300798104))) (.leaf 2112864302719887) (.leaf 480)) (.leaf 90) (.leaf 101417486530554539))) (.leaf 8)) (.leaf 2732)) (.leaf 228) (.three (.leaf 15) (.three (.leaf 288) (.three (.leaf 29) (.two (.leaf 17) (.leaf 17)) (.leaf 152)) (.three (.leaf 16044563298779136) (.three (.leaf 76) (.leaf 12) (.leaf 45)) (.three (.leaf 34) (.leaf 1584648227039915) (.leaf 15)))) (.leaf 16044563298779136))) (.three (.leaf 108305864121462591) (.three (.three (.leaf 1214) (.three (.leaf 1214) (.leaf 43) (.three (.leaf 810) (.leaf 270) (.three (.leaf 158643753320448) (.leaf 90) (.leaf 90)))) (.leaf 7130918217929413)) (.three (.three (.two (.leaf 513) (.leaf 513)) (.leaf 4512572448235789) (.two (.leaf 270) (.leaf 270))) (.leaf 513) (.leaf 57047340812147981)) (.leaf 108301056914404857)) (.leaf 57)) (.two (.three (.leaf 64178253195116544) (.three (.leaf 108301496372671365) (.leaf 108301017906497959) (.three (.leaf 108300929915045732) (.leaf 911) (.leaf 891364627709952))) (.three (.leaf 152) (.three (.two (.leaf 40612800850034688) (.leaf 40612800850034688)) (.three (.leaf 40612800850034688) (.leaf 40612800850034688) (.leaf 34)) (.leaf 40612800850034688)) (.leaf 76))) (.three (.three (.three (.leaf 3227516928) (.three (.leaf 456) (.leaf 40612800850034688) (.leaf 270)) (.leaf 40612800850034688)) (.leaf 76) (.leaf 152)) (.two (.leaf 64178253195116544) (.leaf 769)) (.two (.three (.three (.leaf 911) (.two (.leaf 405) (.leaf 2005570412347392)) (.two (.leaf 661741842165) (.two (.leaf 222841156927488) (.leaf 2005570412347392)))) (.three (.three (.leaf 911) (.three (.leaf 769) (.leaf 576) (.leaf 911)) (.leaf 2005570412347392)) (.leaf 405) (.leaf 911)) (.leaf 769)) (.leaf 6016711237042176))))) (.three (.two (.three (.leaf 8030054833792492) (.leaf 64178253195116544) (.three (.three (.three (.three (.leaf 540) (.two (.leaf 769) (.three (.three (.leaf 49518745902801) (.leaf 7261913103) (.leaf 90148876920189931)) (.leaf 21392751744266258) (.leaf 911))) (.leaf 576)) (.leaf 911) (.leaf 540)) (.leaf 911) (.leaf 810)) (.leaf 57825648085303296) (.three (.leaf 13) (.three (.leaf 911) (.three (.three (.leaf 911) (.leaf 67611658044517603) (.three (.leaf 160) (.leaf 80) (.leaf 320))) (.leaf 360) (.leaf 50708744777125033)) (.leaf 588214960128)) (.leaf 203)))) (.three (.three (.leaf 2674093883129856) (.two (.leaf 513) (.leaf 8022281649389568)) (.two (.leaf 8022281649389568) (.two (.two (.leaf 247322021724025) (.two (.leaf 769) (.leaf 6016711237042176))) (.two (.leaf 6016711237042176) (.leaf 6016711237042176))))) (.three (.leaf 456) (.leaf 152) (.two (.two (.leaf 152) (.three (.leaf 111421031011563) (.leaf 6016711237042176) (.two (.leaf 2723217575) (.leaf 441161220096)))) (.leaf 6016711237042176))) (.leaf 64178253195116544))) (.three (.three (.leaf 342) (.two (.leaf 1337071719667885) (.two (.three (.three (.leaf 15) (.two (.leaf 35614628564737773) (.leaf 34)) (.leaf 1337047325098630)) (.leaf 15) (.three (.leaf 17) (.leaf 29) (.leaf 1337047233215157))) (.leaf 1337049811868827))) (.leaf 15)) (.three (.leaf 8568112867140237) (.leaf 85571359299343615) (.two (.leaf 57825648085303296) (.three (.leaf 1821) (.leaf 31) (.three (.leaf 1079) (.leaf 1079) (.leaf 1214))))) (.leaf 228)) (.two (.three (.three (.leaf 456) (.leaf 43) (.leaf 304)) (.two (.three (.leaf 1985225501292) (.three (.leaf 304) (.leaf 6768800141672448) (.leaf 7130917288424249)) (.three (.leaf 51) (.leaf 607) (.three (.three (.leaf 1619) (.leaf 50708743976587659) (.leaf 1323483660297)) (.leaf 135) (.leaf 501392804667968)))) (.two (.two (.leaf 342) (.leaf 487)) (.two (.three (.leaf 342) (.three (.two (.leaf 222841156927488) (.leaf 21392751529691007)) (.leaf 304) (.leaf 7130917086611577)) (.leaf 77100878733674917)) (.leaf 129)))) (.three (.three (.leaf 203) (.leaf 810) (.three (.three (.three (.three (.leaf 288) (.leaf 160) (.leaf 101417486622589281)) (.leaf 480) (.leaf 607)) (.leaf 90) (.leaf 57825648085303296)) (.leaf 135) (.leaf 304))) (.leaf 588214960128) (.three (.leaf 43) (.leaf 405) (.leaf 405)))) (.leaf 96267379792674816)))) (.two (.three (.two (.leaf 40612800850034688) (.two (.leaf 6) (.leaf 1025))) (.two (.three (.leaf 8022281649389568) (.leaf 6016711237042176) (.three (.leaf 6016711237042176) (.two (.leaf 304) (.leaf 1025)) (.leaf 1025))) (.three (.leaf 40612800850034688) (.two (.leaf 8022281649389568) (.leaf 8022281649389568)) (.leaf 5446436195))) (.three (.three (.leaf 22855439793666396) (.leaf 42785502130077696) (.two (.leaf 5446434978) (.two (.two (.three (.leaf 9507959240847191) (.three (.leaf 18050133711126528) (.leaf 1176429920256) (.leaf 1584648747998688)) (.leaf 28523668086718464)) (.three (.three (.leaf 171) (.leaf 171) (.leaf 28523668086718464)) (.three (.leaf 4753955329496594) (.leaf 9507891596910747) (.leaf 171)) (.leaf 128))) (.two (.three (.three (.leaf 68) (.leaf 171) (.three (.leaf 1584650922361956) (.leaf 49520276291859) (.leaf 171))) (.leaf 171) (.leaf 171)) (.leaf 171))))) (.leaf 228) (.three (.leaf 342) (.two (.three (.three (.leaf 68) (.leaf 135) (.leaf 17)) (.two (.leaf 1337050626354371) (.leaf 384)) (.leaf 15)) (.leaf 5446434953)) (.leaf 15)))) (.three (.three (.leaf 228) (.three (.leaf 1337115022180211) (.leaf 15) (.three (.leaf 102) (.leaf 114) (.leaf 288))) (.two (.two (.two (.two (.leaf 228) (.two (.three (.leaf 42785502130077696) (.three (.leaf 22855439793666396) (.leaf 8451457210879545) (.leaf 171)) (.three (.leaf 9507959240847191) (.three (.leaf 1070846431738984) (.leaf 68) (.leaf 171)) (.three (.leaf 28523668086718464) (.leaf 270) (.leaf 171)))) (.leaf 228))) (.leaf 12033523382169881)) (.three (.three (.leaf 102) (.three (.leaf 171) (.leaf 42785502130077696) (.leaf 42785502130077696)) (.leaf 171)) (.leaf 40612800850034688) (.three (.leaf 1214) (.leaf 22855439793666396) (.three (.leaf 21392756905589726) (.leaf 68) (.leaf 171))))) (.three (.three (.two (.leaf 1025) (.leaf 228)) (.leaf 607) (.leaf 22855439793666396)) (.three (.three (.leaf 882322440192) (.leaf 28523668086718464) (.three (.two (.two (.three (.three (.leaf 2376974787060813) (.leaf 1504178807121220) (.leaf 76)) (.leaf 76) (.leaf 76)) (.leaf 28523668086718464)) (.leaf 76)) (.leaf 882322440192) (.leaf 882322440192))) (.leaf 9507959240847191) (.leaf 18050133711126528)) (.leaf 1025)))) (.three (.three (.leaf 2428) (.leaf 607) (.three (.two (.leaf 102) (.leaf 193)) (.leaf 607) (.three (.leaf 135) (.leaf 65) (.leaf 1079)))) (.leaf 228) (.two (.leaf 86) (.two (.two (.leaf 1537) (.leaf 257)) (.leaf 228)))) (.two (.three (.three (.leaf 1025) (.leaf 152) (.three (.leaf 513) (.leaf 203) (.leaf 405))) (.two (.leaf 1025) (.leaf 1025)) (.two (.two (.three (.three (.leaf 203) (.leaf 13) (.three (.two (.leaf 203) (.leaf 270)) (.leaf 540) (.leaf 256))) (.three (.leaf 577) (.leaf 45074440222574205) (.two (.leaf 577) (.two (.leaf 769) (.two (.leaf 8566871516445714) (.leaf 8566869097227361))))) (.three (.leaf 356950913116213) (.three (.leaf 4753958326227307) (.leaf 405) (.leaf 594243085139968)) (.leaf 57047336173436928))) (.two (.leaf 911) (.leaf 2005570412347392))) (.two (.three (.two (.leaf 45074439067819105) (.leaf 9915305674478)) (.three (.leaf 57047336173436928) (.leaf 911) (.leaf 3565458510839808)) (.two (.leaf 6677721903151569) (.leaf 9915279616397))) (.three (.leaf 911) (.leaf 911) (.three (.leaf 3565458510839808) (.leaf 57047336173436928) (.leaf 911)))))) (.three (.three (.three (.leaf 911) (.two (.leaf 2005570412347392) (.leaf 203)) (.three (.leaf 911) (.three (.leaf 45) (.leaf 720) (.leaf 911)) (.leaf 9507889362239488))) (.three (.leaf 57047336173436928) (.leaf 911) (.three (.leaf 4753983471839747) (.leaf 911) (.leaf 882322440192))) (.leaf 607)) (.three (.leaf 22845144202618083) (.leaf 1025) (.leaf 304)) (.leaf 1025)))))) (.two (.two (.three (.three (.two (.three (.three (.three (.leaf 40612800850034688) (.two (.leaf 40612800850034688) (.leaf 228)) (.three (.leaf 294107480067) (.leaf 25354372769569238) (.three (.leaf 294107480066) (.leaf 939051254692642) (.three (.two (.leaf 222841156927488) (.leaf 704288699101914)) (.leaf 294107480065) (.leaf 294107480065))))) (.leaf 40612800850034688) (.leaf 294107480107)) (.leaf 304) (.three (.leaf 294107480094) (.leaf 40612800850034688) (.three (.leaf 294107480074) (.three (.leaf 270) (.two (.leaf 540) (.leaf 270)) (.leaf 45)) (.leaf 9507889362239488)))) (.two (.three (.three (.leaf 40612800850034688) (.leaf 683) (.three (.two (.leaf 3970450981734) (.leaf 911)) (.leaf 540) (.leaf 911))) (.leaf 304) (.three (.two (.two (.leaf 911) (.leaf 222841156927488)) (.leaf 911)) (.leaf 911) (.leaf 911))) (.three (.three (.leaf 1568573227932) (.leaf 911) (.three (.leaf 40612800850034688) (.leaf 540) (.leaf 222841156927488))) (.three (.leaf 130714435584) (.three (.leaf 40612800850034688) (.leaf 40612800850034688) (.leaf 40612800850034688)) (.leaf 405)) (.leaf 911)))) (.leaf 64178253195116544) (.three (.leaf 40612800850034688) (.three (.leaf 683) (.leaf 40612800850034688) (.three (.three (.leaf 90) (.leaf 40612800850034688) (.leaf 40612800850034688)) (.leaf 40612800850034688) (.leaf 40612800850034688))) (.leaf 40612800850034688))) (.three (.three (.leaf 68534101434433536) (.two (.leaf 28523668086718464) (.two (.three (.leaf 171) (.two (.leaf 171) (.leaf 171)) (.leaf 171)) (.leaf 10153245829215382))) (.three (.three (.two (.leaf 152) (.leaf 19015779604276078)) (.leaf 135224292831738729) (.leaf 21392751065038848)) (.leaf 7130917021679616) (.leaf 102))) (.leaf 2731) (.three (.leaf 257) (.leaf 15) (.two (.leaf 257) (.three (.leaf 19365101568) (.three (.leaf 294107480073) (.leaf 294107480097) (.two (.three (.leaf 211530623658460) (.leaf 294107480067) (.three (.three (.leaf 47485828171012785) (.leaf 3481894571622) (.three (.leaf 3481893913602) (.two (.leaf 99040514189995) (.leaf 24760128547499)) (.leaf 1172494380800276))) (.leaf 66027009459997) (.leaf 294107480069))) (.three (.leaf 1002785206173696) (.three (.leaf 10445964953563) (.leaf 3481896537192) (.leaf 3481895230245)) (.three (.leaf 60) (.leaf 15) (.leaf 43))))) (.leaf 294107481011))))) (.two (.two (.leaf 294107482065) (.leaf 40612800850034688)) (.leaf 683))) (.three (.two (.three (.leaf 911) (.two (.leaf 577) (.leaf 456)) (.leaf 342)) (.two (.leaf 342) (.leaf 28913175445066885))) (.three (.leaf 2731) (.two (.two (.two (.leaf 193) (.two (.leaf 1) (.two (.leaf 256) (.leaf 911)))) (.two (.leaf 576) (.three (.three (.leaf 13) (.three (.leaf 540) (.three (.leaf 180) (.leaf 911) (.three (.three (.leaf 640) (.two (.leaf 911) (.leaf 22537219229012120)) (.leaf 640)) (.leaf 911) (.leaf 911))) (.leaf 911)) (.leaf 203)) (.three (.leaf 256) (.leaf 475935121277267) (.leaf 405)) (.three (.three (.leaf 540) (.leaf 270) (.leaf 237965994968588)) (.leaf 57047336173436928) (.leaf 911))))) (.three (.three (.leaf 57047336173436928) (.leaf 911) (.two (.leaf 2005570412347392) (.three (.three (.leaf 911) (.leaf 911) (.leaf 23)) (.leaf 810) (.three (.three (.leaf 810) (.leaf 480) (.leaf 911)) (.leaf 911) (.leaf 911))))) (.leaf 304) (.leaf 911))) (.leaf 64178253195116544)) (.three (.three (.leaf 15) (.three (.three (.leaf 10892869632) (.leaf 15) (.leaf 152)) (.leaf 10892869632) (.three (.leaf 10892869632) (.leaf 10892869632) (.leaf 10892869632))) (.leaf 196071751947)) (.three (.three (.three (.leaf 40612800850034688) (.leaf 540) (.three (.leaf 90) (.leaf 2877) (.three (.three (.three (.leaf 769) (.leaf 12677185816319318) (.leaf 769)) (.leaf 90148876916048479) (.leaf 40612800850034688)) (.leaf 480) (.leaf 769)))) (.leaf 102) (.three (.leaf 152126229795831808) (.leaf 171) (.three (.leaf 288) (.three (.leaf 60099685702994991) (.leaf 22537382138623122) (.three (.leaf 40612800850034688) (.leaf 160) (.leaf 769))) (.leaf 769)))) (.three (.leaf 3565489479230598) (.two (.two (.leaf 769) (.leaf 456)) (.two (.two (.leaf 203) (.leaf 203)) (.two (.leaf 193) (.leaf 118983063209380)))) (.three (.leaf 456) (.leaf 19015778724478976) (.leaf 76))) (.leaf 28523668086718464)) (.leaf 228)))) (.two (.three (.three (.three (.leaf 257) (.leaf 15) (.three (.leaf 171) (.leaf 288) (.two (.leaf 2855593681346013) (.leaf 29)))) (.leaf 48134394874321942) (.leaf 456)) (.three (.leaf 456) (.leaf 43) (.two (.leaf 43) (.leaf 114))) (.leaf 1025)) (.three (.three (.leaf 64178253195116544) (.leaf 2731) (.leaf 40612800850034688)) (.three (.leaf 456) (.three (.leaf 304) (.three (.leaf 51) (.three (.leaf 405) (.leaf 1427794595200703) (.leaf 1427794269857130)) (.leaf 203)) (.leaf 15)) (.two (.two (.two (.leaf 8933514706944) (.leaf 48134394874321942)) (.two (.leaf 48134394874321942) (.three (.three (.leaf 356948444971008) (.leaf 48134394874321942) (.three (.leaf 48134394874321942) (.leaf 34) (.three (.two (.two (.two (.leaf 29) (.leaf 29)) (.leaf 48134394874321942)) (.leaf 48134394874321942)) (.leaf 48134394874321942) (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 48134394874321942))))) (.three (.leaf 6338592908159659) (.three (.three (.leaf 1878101602417677) (.leaf 102) (.leaf 47486171458981051)) (.three (.leaf 102) (.leaf 23) (.three (.leaf 40612800850034688) (.three (.leaf 25700288037912576) (.leaf 26440628671805) (.leaf 102)) (.leaf 102))) (.leaf 29)) (.three (.three (.three (.three (.three (.leaf 12677185816319318) (.leaf 12677185816319318) (.leaf 12677185816319318)) (.three (.leaf 12677185816319318) (.leaf 15229808268332290) (.leaf 29)) (.leaf 12677185816319318)) (.leaf 12677185816319318) (.three (.leaf 12677185816319318) (.leaf 12677185816319318) (.leaf 40))) (.leaf 1584648227039915) (.three (.leaf 8022281649389568) (.leaf 5711178100624609) (.leaf 76))) (.leaf 15229808268332290) (.three (.leaf 15229808268332289) (.leaf 15229808268332289) (.leaf 22537382138623122)))) (.two (.leaf 29) (.two (.leaf 28523668086718464) (.three (.leaf 28523668086718464) (.three (.three (.three (.leaf 20306400425017344) (.three (.three (.leaf 20306400425017344) (.two (.two (.leaf 22537230228500223) (.leaf 26440625612271)) (.leaf 26440625655139)) (.leaf 20306400425017344)) (.leaf 20306400425017344) (.two (.three (.leaf 20306400425017344) (.two (.leaf 20306400425017344) (.leaf 29)) (.leaf 40066167518243769)) (.leaf 20306400425017344))) (.leaf 20306400425017344)) (.three (.leaf 20306400425017344) (.three (.two (.leaf 20306400425017344) (.leaf 20306400425017344)) (.leaf 1031672022813) (.leaf 29)) (.leaf 29)) (.leaf 20306400425017344)) (.three (.leaf 45) (.leaf 20306400425017344) (.leaf 29)) (.leaf 20306400425017344)) (.leaf 26440659628867))))))) (.two (.two (.three (.three (.leaf 20306400425017344) (.three (.three (.leaf 1070845392378047) (.two (.leaf 23743085709825182) (.leaf 1070845336584725)) (.leaf 1070845338161913)) (.three (.leaf 1070845350110321) (.leaf 1070845339652383) (.three (.leaf 1070845337720460) (.leaf 1070845336175985) (.two (.leaf 38031575981083649) (.leaf 1070845335307632)))) (.leaf 1070845343669556)) (.two (.two (.two (.two (.leaf 28523668086718464) (.three (.leaf 28523668086718464) (.leaf 28523668086718464) (.leaf 28523668086718464))) (.three (.leaf 28523668086718464) (.leaf 28523668086718464) (.two (.three (.three (.leaf 1070845335911506) (.leaf 28523668086718464) (.three (.leaf 28523668086718464) (.leaf 28523668086718464) (.leaf 28523668086718464))) (.leaf 28523668086718464) (.leaf 28523668086718464)) (.leaf 28523668086718464)))) (.leaf 28523668086718464)) (.two (.leaf 28523668086718464) (.leaf 28523668086718464)))) (.three (.three (.three (.leaf 48134394874321942) (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 48134394874321942))) (.two (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.leaf 10552482537700081))) (.two (.leaf 48134394874321942) (.two (.two (.two (.three (.two (.leaf 48134394874321942) (.leaf 1070845334936055)) (.leaf 6677694588399254) (.leaf 1070845334946944)) (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.three (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942) (.leaf 48134394874321942)))) (.two (.leaf 48134394874321942) (.leaf 48134394874321942))) (.leaf 54150405529172658))))) (.leaf 48134394874321942) (.three (.three (.leaf 48134394874321942) (.three (.three (.leaf 1070845336768179) (.two (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.leaf 48134394874321942))) (.two (.leaf 1070845334974675) (.two (.leaf 48134394874321942) (.leaf 1070845334924547)))) (.leaf 48134394874321942)) (.three (.leaf 48134394874321942) (.two (.two (.two (.leaf 8026052963136908) (.two (.two (.two (.two (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 1)) (.two (.two (.leaf 48134394874321942) (.leaf 1)) (.leaf 48134394874321942))) (.leaf 48134394874321942))) (.leaf 106843885837425939)) (.leaf 48134394874321942)) (.two (.two (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.two (.two (.two (.leaf 1070845334919655) (.leaf 48134394874321942)) (.leaf 48134394874321942)) (.two (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.leaf 48134394874321942))) (.leaf 48134394874321942))))) (.two (.two (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942))) (.two (.leaf 1070845334959650) (.leaf 48134394874321942)))) (.leaf 48134394874321942)) (.leaf 48134394874321942)) (.three (.leaf 50708767974778199) (.three (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 48134394874321942))) (.leaf 48134394874321942))) (.three (.three (.three (.leaf 10153200212508672) (.leaf 1070845337094653) (.three (.three (.two (.leaf 1070845336031634) (.leaf 1070845334992045)) (.leaf 1070845335120739) (.leaf 6677695790887698)) (.leaf 71229022007378060) (.leaf 1070845335198126))) (.three (.leaf 60099252628779575) (.leaf 1070845336569830) (.three (.leaf 48133715020902050) (.leaf 52881264503791) (.three (.two (.two (.leaf 1070845335186793) (.leaf 1070845334949823)) (.two (.two (.leaf 1070845334977902) (.two (.leaf 1070845334929035) (.two (.two (.leaf 1070845334919412) (.leaf 1070845334914901)) (.two (.two (.leaf 1070845334915925) (.leaf 1070845334913936)) (.leaf 1070845334914411))))) (.two (.leaf 26710889684202508) (.leaf 1070845334924655)))) (.leaf 1070845335045071) (.leaf 1070845335000031)))) (.leaf 1070845338106124)) (.leaf 1070845348962137) (.leaf 1070845343275755)) (.leaf 48134394874321942)) (.three (.three (.leaf 15229808268332289) (.three (.three (.three (.leaf 4225790496511117) (.leaf 1070845335644444) (.leaf 1070845335286998)) (.leaf 15229808268332290) (.leaf 15229808268332290)) (.three (.leaf 12677185816319318) (.leaf 12677185816319318) (.leaf 15229808268332290)) (.leaf 80132654706117572)) (.leaf 15229808268332290)) (.leaf 1070845370427810) (.three (.three (.three (.leaf 47486171767548193) (.three (.two (.leaf 33806329715145283) (.three (.leaf 1070845335140286) (.leaf 1070845334994718) (.two (.leaf 1070845334962821) (.two (.leaf 1070845334935958) (.leaf 1070845334924056))))) (.leaf 22537220319998906) (.three (.two (.two (.leaf 1070845335236289) (.leaf 1070845334950597)) (.two (.leaf 1070845334980344) (.leaf 3756203623530494))) (.leaf 14261834219226487) (.two (.two (.two (.leaf 6677694586373962) (.leaf 1070845334930272)) (.leaf 1070845334942047)) (.two (.leaf 1070845334957087) (.two (.leaf 1070845334934661) (.two (.leaf 1070845334923747) (.leaf 1070845334918362))))))) (.three (.leaf 14261835390738629) (.leaf 14261834598423236) (.three (.leaf 1070845335196388) (.leaf 1070845335047264) (.leaf 1070845335000977)))) (.leaf 1070845340190397) (.leaf 1070845337900899)) (.three (.two (.three (.two (.leaf 1408576373639415) (.leaf 1070845335282539)) (.two (.leaf 1070845335950501) (.leaf 1070845335192554)) (.leaf 13355389191378675)) (.leaf 1070845336805948)) (.leaf 8451457210879545) (.leaf 1070845337523409)) (.leaf 1070845342000751)))) (.three (.three (.leaf 1070845587588634) (.two (.two (.leaf 1070845384687201) (.leaf 1070845343468126)) (.leaf 1070845349513690)) (.three (.leaf 15229808268332290) (.three (.three (.leaf 15229808268332289) (.two (.two (.leaf 15229808268332289) (.two (.two (.leaf 15229808268332289) (.leaf 15229808268332289)) (.two (.leaf 15229808268332289) (.two (.leaf 15229808268332289) (.leaf 15229808268332289))))) (.leaf 15229808268332289)) (.leaf 15229808268332289)) (.leaf 15229808268332289) (.leaf 22537382138623122)) (.three (.leaf 15229808268332290) (.three (.leaf 5711178100624609) (.leaf 2504143145864113) (.leaf 8022281649389568)) (.three (.leaf 15229808268332290) (.leaf 12677185816319318) (.leaf 12677185816319318))))) (.three (.leaf 28523668086718464) (.three (.two (.two (.leaf 20306400425017344) (.leaf 20306400425017344)) (.leaf 20306400425017344)) (.leaf 182757603825156096) (.three (.leaf 20306400425017344) (.three (.leaf 20306400425017344) (.leaf 20306400425017344) (.three (.three (.leaf 20306400425017344) (.two (.leaf 1070845335110692) (.two (.leaf 20306400425017344) (.two (.leaf 20306400425017344) (.leaf 20306400425017344)))) (.leaf 20306400425017344)) (.three (.leaf 20306400425017344) (.leaf 20306400425017344) (.two (.two (.two (.two (.two (.two (.two (.two (.leaf 20306400425017344) (.two (.two (.leaf 20306400425017344) (.leaf 3582194524)) (.leaf 20306400425017344))) (.two (.leaf 20306400425017344) (.leaf 20306400425017344))) (.leaf 20306400425017344)) (.two (.leaf 20306400425017344) (.leaf 20306400425017344))) (.two (.leaf 20306400425017344) (.two (.leaf 20306400425017344) (.two (.leaf 20306400425017344) (.leaf 20306400425017344))))) (.leaf 20306400425017344)) (.leaf 20306400425017344)) (.two (.leaf 20306400425017344) (.leaf 90148920844050131)))) (.leaf 67611690633037598))) (.leaf 20306400425017344))) (.two (.two (.leaf 1070845358950600) (.leaf 1070845342138452)) (.two (.three (.leaf 1070845346024034) (.three (.leaf 1070845338439143) (.leaf 1070845336069910) (.three (.three (.three (.leaf 1070845335604979) (.two (.two (.leaf 1070845334971413) (.leaf 1070845334922016)) (.leaf 1070845334928608)) (.leaf 1070845334943505)) (.leaf 1070845335062898) (.three (.leaf 5008272837377765) (.two (.two (.leaf 1070845334949282) (.two (.two (.leaf 1070845334921244) (.leaf 1070845334915032)) (.two (.two (.leaf 3384400070836224) (.leaf 1070845334913966)) (.leaf 3384400070836224)))) (.two (.leaf 1070845334926425) (.leaf 1070845334918952))) (.leaf 7914304824295816))) (.three (.leaf 5634304807253030) (.leaf 38031575981083649) (.leaf 3565458510839808)) (.leaf 1070845335115867))) (.leaf 1070845337008603)) (.leaf 1070845340266361)))) (.three (.leaf 48134394874321942) (.three (.two (.two (.three (.three (.leaf 48134394874321942) (.leaf 48134394874321942) (.leaf 50708767974778199)) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942)) (.leaf 1070845340593423)) (.three (.two (.three (.three (.two (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942) (.three (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.leaf 48134394874321942))) (.two (.two (.leaf 48134394874321942) (.leaf 48134394874321942)) (.two (.leaf 48134394874321942) (.two (.leaf 48134394874321942) (.leaf 48134394874321942)))))) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.two (.leaf 48134394874321942) (.three (.leaf 1070845335634512) (.leaf 48134394874321942) (.leaf 48134394874321942)))) (.leaf 48134394874321942) (.leaf 48134394874321942)) (.leaf 48134394874321942)) (.three (.leaf 1070845356199026) (.three (.leaf 1070845345397566) (.leaf 1070845339069709) (.three (.leaf 1070845337505214) (.leaf 60099256363014928) (.three (.leaf 1070845335708594) (.two (.two (.two (.leaf 1070845335303079) (.leaf 1070845334967834)) (.leaf 4451828570592222)) (.leaf 1070845335067248)) (.leaf 1070845335171388)))) (.leaf 1070845341868201))))) (.leaf 48134394874321942)))) (.three (.three (.two (.two (.leaf 86) (.two (.two (.two (.three (.three (.leaf 1070845569853096) (.three (.three (.leaf 5634304807253030) (.three (.two (.two (.leaf 1070845335428428) (.leaf 1070845334943052)) (.leaf 1070845334969773)) (.leaf 1070845335052546) (.leaf 1070845334993706)) (.leaf 1070845335184572)) (.leaf 1070845336197307) (.leaf 1070845335648623)) (.leaf 1070845337467625)) (.three (.leaf 1070845349450277) (.leaf 1070845338724204) (.three (.two (.leaf 20033083759121885) (.two (.leaf 1070845335367910) (.two (.leaf 1070845335088985) (.leaf 20033083759121885)))) (.leaf 1070845335877554) (.leaf 1070845335531237))) (.two (.three (.leaf 1070845342413709) (.two (.leaf 1070845336834197) (.leaf 1070845335507520)) (.three (.leaf 45074438458024240) (.leaf 1070845335396281) (.leaf 1070845335222538))) (.leaf 1070845337971893))) (.leaf 1070845362293334)) (.three (.two (.leaf 1070845383957875) (.three (.leaf 1070845343446316) (.three (.leaf 2638112092526831) (.two (.leaf 20033083759121885) (.three (.leaf 20033083759121885) (.two (.leaf 1070845335076458) (.leaf 1070845334973364)) (.two (.two (.leaf 1070845335017154) (.leaf 1070845334945799)) (.leaf 1070845334962881)))) (.leaf 1070845335592202)) (.leaf 1070845336895647))) (.three (.leaf 1070845353904324) (.three (.two (.two (.leaf 1070845341604035) (.two (.leaf 1070845335441614) (.leaf 1070845335099016))) (.leaf 38031603099044495)) (.three (.three (.leaf 23742914084885197) (.leaf 5935728521221300) (.leaf 101417536107691016)) (.leaf 1070845335675779) (.three (.leaf 1070845335371273) (.leaf 1070845335121541) (.leaf 270446762532150391))) (.leaf 1070845336282427)) (.leaf 1070845338973891)) (.three (.two (.two (.two (.leaf 1070845346688552) (.two (.three (.leaf 1070845335715268) (.leaf 1070845335082722) (.leaf 1070845335007909)) (.leaf 1070845335193162))) (.three (.leaf 1070845336415173) (.leaf 1070845335460281) (.leaf 1070845335247598))) (.three (.two (.leaf 1070845337577435) (.leaf 1070845335385237)) (.leaf 1070845335958930) (.leaf 1070845335563685))) (.two (.three (.leaf 1070845340415982) (.two (.leaf 1070845336224479) (.leaf 1070845335312244)) (.three (.leaf 1070845335657458) (.leaf 1070845335237102) (.leaf 1070845335120147))) (.leaf 1070845337031147)) (.leaf 1070845338503443)))) (.three (.leaf 1070845416062408) (.three (.leaf 1070845370054939) (.three (.three (.leaf 10016546019429387) (.leaf 1070845336864439) (.leaf 1070845335967830)) (.three (.three (.leaf 1070845339416450) (.leaf 1070845335567118) (.leaf 1070845335265682)) (.leaf 1070845336433598) (.leaf 1070845335827736)) (.leaf 1070845337635957)) (.leaf 1070845342896762)) (.three (.leaf 1070845357340008) (.leaf 1070845345667050) (.leaf 1070845341985775))))) (.two (.two (.two (.leaf 43) (.three (.leaf 152) (.three (.leaf 68) (.leaf 43) (.leaf 43)) (.three (.leaf 43) (.leaf 17) (.leaf 26440649319671)))) (.leaf 54)) (.leaf 13220312776704))) (.three (.three (.leaf 43) (.three (.leaf 6768800141672448) (.two (.leaf 2674117551087939) (.leaf 2674101350012482)) (.three (.leaf 264108037839986) (.leaf 43) (.leaf 17627083702272))) (.leaf 6768800141672448)) (.leaf 6768800141672448) (.leaf 51)) (.leaf 43)) (.leaf 171) (.leaf 43)))))))
private def rate325 (k : ℕ) : ℕ := rate tariff325 k

private def discountRank (b : ℕ) : ℕ :=
  if b % 288 = 82 then rate314 (b / 288) * b
  else if b % 576 = 460 then rate325 (b / 576) * b
  else TriplingAlternativeLowTailRank.W b

private theorem bounded314 : bounded tariff314 6310198420240481648640 = true := by decide +kernel
private theorem bounded325 : bounded tariff325 1733094869607383040 = true := by decide +kernel
private theorem old314 (c : ℕ) (hc : c%288=82) :
    TriplingAlternativeLowTailRank.W c = 77460406272*3641*22373945*c := by
  have ⟨fc,_,tc⟩ := target2 c hc
  have low : TriplingAlternativeThreeRank.W c=22373945*c := by
    rw [←rank_eq_W]
    simp only [rank,ite_eq_left fc,tc,weight]
  change (if _ then _ else _) = _
  rw [ite_eq_right (by omega)]
  change 77460406272*(if _ then _ else _) = _
  rw [ite_eq_right (by omega),low]
  ring

private theorem old325 (c : ℕ) (hc : c%576=460) :
    TriplingAlternativeLowTailRank.W c = 77460406272*3641*6145*c := by
  have ⟨fc,_,tc⟩ := target1 c hc
  have low : TriplingAlternativeThreeRank.W c=6145*c := by
    rw [←rank_eq_W]
    simp only [rank,ite_eq_left fc,tc,weight]
  change (if _ then _ else _) = _
  rw [ite_eq_right (by omega)]
  change 77460406272*(if _ then _ else _) = _
  rw [ite_eq_right (by omega),low]
  ring

private theorem rank_cap (c : ℕ) : discountRank c ≤ TriplingAlternativeLowTailRank.W c := by
  unfold discountRank
  split_ifs with h314 h325
  · rw [old314 c h314]
    exact Nat.mul_le_mul_right c (rate_bounded tariff314 _ bounded314 _)
  · rw [old325 c h325]
    exact Nat.mul_le_mul_right c (rate_bounded tariff325 _ bounded325 _)
  · exact le_rfl

private theorem unchanged (c : ℕ) (h314 : c%288≠82) (h325 : c%576≠460) :
    discountRank c = TriplingAlternativeLowTailRank.W c := by
  unfold discountRank
  rw [ite_eq_right h314,ite_eq_right h325]

private theorem old_at_same {P : ℕ → Prop} {b : ℕ}
    (same : discountRank b=TriplingAlternativeLowTailRank.W b)
    (below : TriplingAgreementBelowWith discountRank P b) :
    TriplingAgreementBelowWith TriplingAlternativeLowTailRank.W P b := by
  intro c pc ac lt
  exact below c pc ac (lt_of_le_of_lt (rank_cap c) (lt.trans_eq same.symm))

private theorem rank224 (c : ℕ) (hc : c%288=244) :
    discountRank c = rate (heightTree 13) (56+72*(c/288))*c := by
  rw [unchanged c (by omega) (by omega),height_rate]
  change (if _ then _ else _) = _
  have small := cheap_rank c (Or.inl hc)
  by_cases hi : 2^13 ∣ 56+72*(c/288)
  · rw [ite_eq_right (by omega),ite_eq_left hi,small]
  · rw [ite_eq_left (Or.inl ⟨hc,hi⟩),ite_eq_right hi,small,one_mul]

private theorem rank303 (c : ℕ) (hc : c%144=91) :
    discountRank c = rate (heightTree 12) (3*c-1)*c := by
  rw [unchanged c (by omega) (by omega),height_rate]
  change (if _ then _ else _) = _
  have small := cheap_rank c (Or.inr hc)
  by_cases hi : 2^12 ∣ 3*c-1
  · rw [ite_eq_right (by omega),ite_eq_left hi,small]
  · rw [ite_eq_left (Or.inr ⟨hc,hi⟩),ite_eq_right hi,small,one_mul]

private theorem rank235 (c : ℕ) (hc : c%576=568) :
    discountRank c=77460406272*3641*c := by
  rw [unchanged c (by omega) (by omega)]
  change (if _ then _ else _) = _
  rw [ite_eq_right (by omega),own_rank c hc]
  ring

private theorem rank314 (c : ℕ) (hc : c%288=82) :
    discountRank c=rate tariff314 (c/288)*c := by
  change (if _ then _ else _) = _
  rw [ite_eq_left hc]
  rfl

private theorem rank325 (c : ℕ) (hc : c%576=460) :
    discountRank c=rate tariff325 (c/576)*c := by
  change (if _ then _ else _) = _
  rw [ite_eq_right (by omega),ite_eq_left hc]
  rfl
private def gate (p ps wp : ℕ) (x : Form) : Bool :=
  if x.1%288=244 ∧ x.2%288=0 then
    paid (heightTree 13) (56+72*(x.1/288)) (72*(x.2/288)) x.1 x.2 p ps wp
  else if x.1%144=91 ∧ x.2%144=0 then
    paid (heightTree 12) (3*x.1-1) (3*x.2) x.1 x.2 p ps wp
  else if x.1%576=568 ∧ x.2%576=0 then
    paid (.leaf (77460406272*3641)) 0 0 x.1 x.2 p ps wp
  else if x.1%288=82 ∧ x.2%288=0 then
    paid tariff314 (x.1/288) (x.2/288) x.1 x.2 p ps wp
  else if x.1%576=460 ∧ x.2%576=0 then
    paid tariff325 (x.1/576) (x.2/576) x.1 x.2 p ps wp
  else false

private theorem gate_price (p ps wp : ℕ) (x : Form)
    (ok : gate p ps wp x = true) (t : ℕ) :
    discountRank (value x t) < wp*(p+ps*t) := by
  obtain ⟨a,s⟩ := x
  change discountRank (a+s*t) < _
  simp only [gate] at ok
  split_ifs at ok with h224 h303 h235 h314 h325
  · obtain ⟨hr,hd⟩ := radix_fixed a s t 288 (by decide) h224.2
    rw [rank224 _ (hr.trans h224.1),hd,
      show 56+72*(a/288+(s/288)*t)=(56+72*(a/288))+(72*(s/288))*t by ring]
    exact paid_sound _ _ _ _ _ _ _ _ ok t
  · obtain ⟨hr,_⟩ := radix_fixed a s t 144 (by decide) h303.2
    have pa : 0<a := by omega
    rw [rank303 _ (hr.trans h303.1),
      show 3*(a+s*t)-1=(3*a-1)+(3*s)*t by
        rw [show 3*(a+s*t)=3*a+(3*s)*t by ring]; omega]
    exact paid_sound _ _ _ _ _ _ _ _ ok t
  · obtain ⟨hr,_⟩ := radix_fixed a s t 576 (by decide) h235.2
    rw [rank235 _ (hr.trans h235.1)]
    exact paid_sound _ _ _ _ _ _ _ _ ok t
  · obtain ⟨hr,hd⟩ := radix_fixed a s t 288 (by decide) h314.2
    rw [rank314 _ (hr.trans h314.1),hd]
    exact paid_sound _ _ _ _ _ _ _ _ ok t
  · obtain ⟨hr,hd⟩ := radix_fixed a s t 576 (by decide) h325.2
    rw [rank325 _ (hr.trans h325.1),hd]
    exact paid_sound _ _ _ _ _ _ _ _ ok t

private theorem gate_sound {P : ℕ → Prop} {p ps wp t : ℕ}
    (caller : discountRank (p+ps*t)=wp*(p+ps*t))
    (below : TriplingAgreementBelowWith discountRank P (p+ps*t))
    (x : Form) (pos : 0 < value x t) (adm : value x t%9=1)
    (ok : gate p ps wp x=true) : P (value x t) ↔ P (9*value x t-1) :=
  below _ pos adm ((gate_price p ps wp x ok t).trans_eq caller.symm)
open private target325 target314 word from Collatz.Community.Ledger.TriplingAlternativeThreeRank
open private target from Collatz.Community.Ledger.TriplingAlternative235CoveredRank

private inductive Row where
  | row314 | row325 | row235

private def p0 : Row → ℕ | .row314 => 82 | .row325 => 460 | .row235 => 568
private def ps : Row → ℕ | .row314 => 288 | .row325 => 576 | .row235 => 576
private def u0 : Row → ℕ | .row314 => 41 | .row325 => 115 | .row235 => 71
private def us : Row → ℕ | .row314 => 144 | .row325 => 144 | .row235 => 72
private def v0 : Row → ℕ | .row314 => 415 | .row325 => 3493 | .row235 => 4313
private def vs : Row → ℕ | .row314 => 1458 | .row325 => 4374 | .row235 => 4374
private def callerTree : Row → RateTree
  | .row314 => tariff314 | .row325 => tariff325 | .row235 => .leaf (77460406272*3641)

private theorem caller_rank (r : Row) (k : ℕ) :
    discountRank (p0 r+ps r*k)=rate (callerTree r) k*(p0 r+ps r*k) := by
  cases r
  · change discountRank (82+288*k)=rate tariff314 k*(82+288*k)
    rw [rank314 _ (by omega),show (82+288*k)/288=k by omega]
  · change discountRank (460+576*k)=rate tariff325 k*(460+576*k)
    rw [rank325 _ (by omega),show (460+576*k)/576=k by omega]
  · exact rank235 _ (by change (568+576*k)%576=568; omega)

private theorem target_rows {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (r : Row) (k : ℕ) :
    (P (p0 r+ps r*k) ↔ P (9*(p0 r+ps r*k)-1)) ↔
      (P (u0 r+us r*k) ↔ P (v0 r+vs r*k)) := by
  cases r
  · exact target314 hp k
  · exact target325 hp k
  · exact target hp k

private inductive ProofTree where
  | leaf (w : ℕ) (left right : List ℕ)
  | two (x y : ProofTree)
  | three (x y z : ProofTree)

private def leafCheck (r : Row) (a s w : ℕ) (left right : List ℕ) : Bool :=
  constant (callerTree r) a s w &&
  match follow (gate (p0 r+ps r*a) (ps r*s) w) (u0 r+us r*a,us r*s) left,
        follow (gate (p0 r+ps r*a) (ps r*s) w) (v0 r+vs r*a,vs r*s) right with
  | some x,some y => decide (x=y)
  | _,_ => false

private def check (r : Row) : ProofTree → ℕ → ℕ → Bool
  | .leaf w left right,a,s => leafCheck r a s w left right
  | .two x y,a,s => check r x a (2*s) && check r y (a+s) (2*s)
  | .three x y z,a,s => check r x a (3*s) && check r y (a+s) (3*s) && check r z (a+2*s) (3*s)

private theorem leaf_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r : Row} {a s w k : ℕ} {left right : List ℕ}
    (ok : leafCheck r a s w left right=true) (hk : k%s=a)
    (below : TriplingAgreementBelowWith discountRank P (p0 r+ps r*k)) :
    P (p0 r+ps r*k) ↔ P (9*(p0 r+ps r*k)-1) := by
  have e : k=a+s*(k/s) := by have := Nat.div_add_mod k s; omega
  generalize k/s=t at e
  subst k
  apply (target_rows hp r _).mpr
  have H : TriplingAgreementBelowWith discountRank P (p0 r+ps r*a+ps r*s*t) := by
    convert below using 1; ring
  simp only [leafCheck,Bool.and_eq_true] at ok
  have caller : discountRank (p0 r+ps r*a+ps r*s*t)=w*(p0 r+ps r*a+ps r*s*t) := by
    rw [show p0 r+ps r*a+ps r*s*t=p0 r+ps r*(a+s*t) by ring,
      caller_rank,constant_sound _ _ _ _ ok.1 t]
  have g : ∀ c : Form, 0 < value c t → value c t%9=1 →
      gate (p0 r+ps r*a) (ps r*s) w c=true → (P (value c t) ↔ P (9*value c t-1)) :=
    fun c pc ac pay => gate_sound caller H c pc ac pay
  have joins := ok.2
  split at joins
  · rename_i x y hx hy
    have same : x=y := of_decide_eq_true joins
    have lu := walk_label hp g _ _ _ hx
    have lv := walk_label hp g _ _ _ hy
    have eu : value (u0 r+us r*a,us r*s) t=u0 r+us r*(a+s*t) := by dsimp [value]; ring
    have ev : value (v0 r+vs r*a,vs r*s) t=v0 r+vs r*(a+s*t) := by dsimp [value]; ring
    rw [eu] at lu
    rw [ev,←same] at lv
    exact lu.trans lv.symm
  · cases joins

private theorem childMod {k s a p : ℕ} (hk : k%s=a) :
    k%(p*s)=a+s*((k/s)%p) := by
  rw [Nat.mul_comm p s,Nat.mod_mul,hk]

private theorem check_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) :
    ∀ (tree : ProofTree) (a s k : ℕ),check r tree a s=true → 0 < s → k%s=a →
      TriplingAgreementBelowWith discountRank P (p0 r+ps r*k) →
      (P (p0 r+ps r*k) ↔ P (9*(p0 r+ps r*k)-1))
  | .leaf w left right,a,s,k,h,_,hk,below => leaf_sound hp h hk below
  | .two x y,a,s,k,h,hs,hk,below => by
    simp only [check,Bool.and_eq_true] at h
    have c := childMod (p:=2) hk
    rcases Nat.mod_two_eq_zero_or_one (k/s) with e|e
    · exact check_sound hp r x a (2*s) k h.1 (by omega) (by rw[c,e];simp) below
    · exact check_sound hp r y (a+s) (2*s) k h.2 (by omega) (by rw[c,e];ring) below
  | .three x y z,a,s,k,h,hs,hk,below => by
    simp only [check,Bool.and_eq_true] at h
    have c := childMod (p:=3) hk
    have e3 := Nat.mod_lt (k/s) (by decide : 0 < 3)
    rcases (show (k/s)%3=0∨(k/s)%3=1∨(k/s)%3=2 by omega) with e|e|e
    · exact check_sound hp r x a (3*s) k h.1.1 (by omega) (by rw[c,e];simp) below
    · exact check_sound hp r y (a+s) (3*s) k h.1.2 (by omega) (by rw[c,e];ring) below
    · exact check_sound hp r z (a+2*s) (3*s) k h.2 (by omega) (by rw[c,e];ring) below

private theorem checked_two {r : Row} {x y : ProofTree} {a s : ℕ}
    (hx : check r x a (2*s)=true) (hy : check r y (a+s) (2*s)=true) :
    check r (.two x y) a s=true := by simp only [check,Bool.and_eq_true]; exact ⟨hx,hy⟩

private theorem checked_three {r : Row} {x y z : ProofTree} {a s : ℕ}
    (hx : check r x a (3*s)=true) (hy : check r y (a+s) (3*s)=true)
    (hz : check r z (a+2*s) (3*s)=true) : check r (.three x y z) a s=true := by
  simp only [check,Bool.and_eq_true]; exact ⟨⟨hx,hy⟩,hz⟩

private abbrev certLeaf := ProofTree.leaf
private abbrev certTwo := ProofTree.two
private abbrev certThree := ProofTree.three
private abbrev tag314 := Row.row314
private abbrev tag325 := Row.row325
private abbrev tag235 := Row.row235
#print axioms discountRank
#print axioms rank_cap
#print axioms gate_sound
#print axioms check_sound

/-- The fixed discount rank never exceeds the admitted predecessor rank. -/
theorem discount_rank_le_predecessor (c : ℕ) :
    discountRank c ≤ TriplingAlternativeLowTailRank.W c := rank_cap c
#print axioms discount_rank_le_predecessor
end CollatzConjecture.TriplingAlternativeDiscountRank
