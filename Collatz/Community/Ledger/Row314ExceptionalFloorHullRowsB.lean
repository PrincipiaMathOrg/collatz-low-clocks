import Collatz.Community.Ledger.Row314ExceptionalFloorHullRowsA

/-!
Part B helper for the exact Floor hull (rows 11-20): on donor line `D j`, the 127-clause equation
`D j w = 36658+82944*t` with `Foot (65170+147456*t)` forces `ReceiptClass j w` (see `Row314ExceptionalFloorHullB`).
-/

namespace CollatzConjecture.Row314ExceptionalFloorHull
open ThreeHeightSixGateCertificates (Form value)
open Row314ExceptionalBatchRefined (rim)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem dropB {A B s gs gc : ℕ} (hB : 309237645312 ∣ B) (cong : (A+B*s) % gs = gc % gs)
    (bad : A % Nat.gcd 309237645312 gs ≠ gc % Nat.gcd 309237645312 gs) : False := by
  have d1 : Nat.gcd 309237645312 gs ∣ gs := Nat.gcd_dvd_right _ _
  have d2 : Nat.gcd 309237645312 gs ∣ B := (Nat.gcd_dvd_left _ _).trans hB
  obtain ⟨k,hk⟩ := d2
  have e1 : (A+B*s) % Nat.gcd 309237645312 gs = A % Nat.gcd 309237645312 gs := by
    rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have e2 : ((A+B*s) % gs) % Nat.gcd 309237645312 gs = (A+B*s) % Nat.gcd 309237645312 gs :=
    Nat.mod_mod_of_dvd _ d1
  have e3 : (gc % gs) % Nat.gcd 309237645312 gs = gc % Nat.gcd 309237645312 gs := Nat.mod_mod_of_dvd _ d1
  rw [cong,e3,e1] at e2
  exact bad e2.symm

theorem tower_row_11 {w t : ℕ} (eq : D 11 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 11 w := by
  change 9383815759209620108082+9444732965739290427392*w = 36658+82944*t at eq
  have e2 : 42+56*w+81*(115849577274192840840+116601641552336918856*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 29 := by
    clear * - e2
    generalize 115849577274192840840+116601641552336918856*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 29+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 3415329279581995593+9223372036854775808*s := by
    have e3 : 36658+82944*t = 36658+82944*(3415329279581995593+9223372036854775808*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (503610794250042742226578+1360041547066457821544448*s) := by
    rw [show 503610794250042742226578+1360041547066457821544448*s = 65170+147456*(3415329279581995593+9223372036854775808*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 11 g mem with sel | bad
  swap
  · exact (dropB (A:=503610794250042742226578) (B:=1360041547066457821544448) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (503610794250042742226578+1360041547066457821544448*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (63236001122+2304*s+297538935552*(60478265226585183138+163326430532825083157*s)) % 297538935552 = (35731241*492454744210) % 297538935552 := by
      rw [show 63236001122+2304*s+297538935552*(60478265226585183138+163326430532825083157*s) = 35731241*(503610794250042742226578+1360041547066457821544448*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (35731241*492454744210) % 297538935552 = 12644683874 by norm_num] at h2
    have hs : s % 129140163 = 107182126 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 11 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 11 0).seed+(Row314ExceptionalBatchTernary.book 11 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 11 0 = (8681752235,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (503610794250042742226578+1360041547066457821544448*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (10367269294+1152*s+16529940864*(325723313146018930263+879642064436720096701*s)) % 16529940864 = (10691167*21625767442) % 16529940864 := by
      rw [show 10367269294+1152*s+16529940864*(325723313146018930263+879642064436720096701*s) = 10691167*(503610794250042742226578+1360041547066457821544448*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (10691167*21625767442) % 16529940864 = 11642236078 by norm_num] at h2
    have hs : s % 14348907 = 1106742 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 11 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 11 1).seed+(Row314ExceptionalBatchTernary.book 11 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 11 1 = (89646131,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (503610794250042742226578+1360041547066457821544448*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (1639454618+576*s+8264970432*(762885460932514366224+2060233685154131400125*s)) % 8264970432 = (12520037*15176431954) % 8264970432 := by
      rw [show 1639454618+576*s+8264970432*(762885460932514366224+2060233685154131400125*s) = 12520037*(503610794250042742226578+1360041547066457821544448*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (12520037*15176431954) % 8264970432 = 1312576346 by norm_num] at h2
    have hs : s % 14348907 = 13781410 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 11 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 11 2).seed+(Row314ExceptionalBatchTernary.book 11 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 11 2 = (1116294239,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (503610794250042742226578+1360041547066457821544448*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (4072882090+1152*s+5509980288*(102845643865065918869+277742951875337683255*s)) % 5509980288 = (1125229*6230707858) % 5509980288 := by
      rw [show 4072882090+1152*s+5509980288*(102845643865065918869+277742951875337683255*s) = 1125229*(503610794250042742226578+1360041547066457821544448*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (1125229*6230707858) % 5509980288 = 2624154538 by norm_num] at h2
    have hs : s % 4782969 = 3525393 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 11 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 11 3).seed+(Row314ExceptionalBatchTernary.book 11 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 11 3 = (285556862,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (503610794250042742226578+1360041547066457821544448*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (1103709244+73728*s+13060694016*(3585009336199387608+9681606708039491789*s)) % 13060694016 = (92974*14031830674) % 13060694016 := by
      rw [show 1103709244+73728*s+13060694016*(3585009336199387608+9681606708039491789*s) = 92974*(503610794250042742226578+1360041547066457821544448*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (92974*14031830674) % 13060694016 = 1881908284 by norm_num] at h2
    have hs : s % 177147 = 10555 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 11 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 11 4).seed+(Row314ExceptionalBatchTernary.book 11 4).period*(s/177147)
    rw [hseed,hper,show seedTable 11 4 = (854984,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_12 {w t : ℕ} (eq : D 12 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 12 w := by
  change 293244242475300628274+295147905179352825856*w = 36658+82944*t at eq
  have e2 : 80+22*w+81*(3620299289818526274+3643801298510528714*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 50 := by
    clear * - e2
    generalize 3620299289818526274+3643801298510528714*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 50+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 181455433804047814+288230376151711744*s := by
    have e3 : 36658+82944*t = 36658+82944*(181455433804047814+288230376151711744*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (26756692447009674526354+42501298345826806923264*s) := by
    rw [show 26756692447009674526354+42501298345826806923264*s = 65170+147456*(181455433804047814+288230376151711744*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 12 g mem with sel | bad
  swap
  · exact (dropB (A:=26756692447009674526354) (B:=42501298345826806923264) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (26756692447009674526354+42501298345826806923264*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (153952232080+2304*s+297538935552*(9916972516311797776+15752477943148670229*s)) % 297538935552 = (110278408*492454744210) % 297538935552 := by
      rw [show 153952232080+2304*s+297538935552*(9916972516311797776+15752477943148670229*s) = 110278408*(26756692447009674526354+42501298345826806923264*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (110278408*492454744210) % 297538935552 = 22375001488 by norm_num] at h2
    have hs : s % 129140163 = 72031990 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 12 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 12 0).seed+(Row314ExceptionalBatchTernary.book 12 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 12 0 = (5834591240,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (26756692447009674526354+42501298345826806923264*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (15591491894+1152*s+16529940864*(19573866066051819242+31091837046080722365*s)) % 16529940864 = (12092483*21625767442) % 16529940864 := by
      rw [show 15591491894+1152*s+16529940864*(19573866066051819242+31091837046080722365*s) = 12092483*(26756692447009674526354+42501298345826806923264*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (12092483*21625767442) % 16529940864 = 6625728182 by norm_num] at h2
    have hs : s % 14348907 = 6566126 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 12 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 12 1).seed+(Row314ExceptionalBatchTernary.book 12 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 12 1 = (531856256,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (26756692447009674526354+42501298345826806923264*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4251565918+576*s+8264970432*(42800161592969939491+67985325193499825597*s)) % 8264970432 = (13220695*15176431954) % 8264970432 := by
      rw [show 4251565918+576*s+8264970432*(42800161592969939491+67985325193499825597*s) = 13220695*(26756692447009674526354+42501298345826806923264*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13220695*15176431954) % 8264970432 = 1968992542 by norm_num] at h2
    have hs : s % 14348907 = 10386106 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 12 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 12 2).seed+(Row314ExceptionalBatchTernary.book 12 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 12 2 = (841274636,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (26756692447009674526354+42501298345826806923264*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (3787124402+1152*s+5509980288*(12269007144319217231+19488534843403960631*s)) % 5509980288 = (2526545*6230707858) % 5509980288 := by
      rw [show 3787124402+1152*s+5509980288*(12269007144319217231+19488534843403960631*s) = 2526545*(26756692447009674526354+42501298345826806923264*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2526545*6230707858) % 5509980288 = 1332806834 by norm_num] at h2
    have hs : s % 4782969 = 2652485 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 12 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 12 3).seed+(Row314ExceptionalBatchTernary.book 12 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 12 3 = (214851335,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (26756692447009674526354+42501298345826806923264*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (5463815456+73728*s+13060694016*(288481638035651713+458234671184715981*s)) % 13060694016 = (140816*14031830674) % 13060694016 := by
      rw [show 5463815456+73728*s+13060694016*(288481638035651713+458234671184715981*s) = 140816*(26756692447009674526354+42501298345826806923264*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (140816*14031830674) % 13060694016 = 6113285408 by norm_num] at h2
    have hs : s % 177147 = 8809 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 12 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 12 4).seed+(Row314ExceptionalBatchTernary.book 12 4).period*(s/177147)
    rw [hseed,hper,show seedTable 12 4 = (713579,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_13 {w t : ℕ} (eq : D 13 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 13 w := by
  change 4691907879604806657842+4722366482869645213696*w = 36658+82944*t at eq
  have e2 : 71+28*w+81*(57924788637096378491+58300820776168459428*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 2 := by
    clear * - e2
    generalize 57924788637096378491+58300820776168459428*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 2+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 170435966981868454+4611686018427387904*s := by
    have e3 : 36658+82944*t = 36658+82944*(170435966981868454+4611686018427387904*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (25131805947278394818194+680020773533228910772224*s) := by
    rw [show 25131805947278394818194+680020773533228910772224*s = 65170+147456*(170435966981868454+4611686018427387904*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 13 g mem with sel | bad
  swap
  · exact (dropB (A:=25131805947278394818194) (B:=680020773533228910772224) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (25131805947278394818194+680020773533228910772224*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (125773636804+2304*s+297538935552*(6036121715643487302+163326430532825083157*s)) % 297538935552 = (71462482*492454744210) % 297538935552 := by
      rw [show 125773636804+2304*s+297538935552*(6036121715643487302+163326430532825083157*s) = 71462482*(25131805947278394818194+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (71462482*492454744210) % 297538935552 = 25289367748 by norm_num] at h2
    have hs : s % 129140163 = 85527199 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 13 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 13 0).seed+(Row314ExceptionalBatchTernary.book 13 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 13 0 = (6927703121,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (25131805947278394818194+680020773533228910772224*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (10943775062+1152*s+16529940864*(10693487893433061384+289346254078014444989*s)) % 16529940864 = (7033427*21625767442) % 16529940864 := by
      rw [show 10943775062+1152*s+16529940864*(10693487893433061384+289346254078014444989*s) = 7033427*(25131805947278394818194+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (7033427*21625767442) % 16529940864 = 13842891350 by norm_num] at h2
    have hs : s % 14348907 = 2516594 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 13 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 13 1).seed+(Row314ExceptionalBatchTernary.book 13 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 13 1 = (203844116,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (25131805947278394818194+680020773533228910772224*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (1927707502+576*s+8264970432*(32509291667112223553+879642064436720096701*s)) % 8264970432 = (10691167*15176431954) % 8264970432 := by
      rw [show 1927707502+576*s+8264970432*(32509291667112223553+879642064436720096701*s) = 10691167*(25131805947278394818194+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (10691167*15176431954) % 8264970432 = 1448542318 by norm_num] at h2
    have hs : s % 14348907 = 13517023 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 13 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 13 2).seed+(Row314ExceptionalBatchTernary.book 13 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 13 2 = (1094878865,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (25131805947278394818194+680020773533228910772224*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2286601172+1152*s+5509980288*(10264659906620021985+277742951875337683255*s)) % 5509980288 = (2250458*6230707858) % 5509980288 := by
      rw [show 2286601172+1152*s+5509980288*(10264659906620021985+277742951875337683255*s) = 2250458*(25131805947278394818194+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2250458*6230707858) % 5509980288 = 5248309076 by norm_num] at h2
    have hs : s % 4782969 = 2570927 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 13 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 13 3).seed+(Row314ExceptionalBatchTernary.book 13 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 13 3 = (208245089,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (25131805947278394818194+680020773533228910772224*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (7497136466+73728*s+13060694016*(16935166222486683+458234671184715981*s)) % 13060694016 = (8801*14031830674) % 13060694016 := by
      rw [show 7497136466+73728*s+13060694016*(16935166222486683+458234671184715981*s) = 8801*(25131805947278394818194+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (8801*14031830674) % 13060694016 = 5279840594 by norm_num] at h2
    have hs : s % 177147 = 147073 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 13 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 13 4).seed+(Row314ExceptionalBatchTernary.book 13 4).period*(s/177147)
    rw [hseed,hper,show seedTable 13 4 = (11912915,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_14 {w t : ℕ} (eq : D 14 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 14 w := by
  change 75070526073676903666482+75557863725914323419136*w = 36658+82944*t at eq
  have e2 : 69+43*w+81*(926796618193542020573+932813132418695350853*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 7 := by
    clear * - e2
    generalize 926796618193542020573+932813132418695350853*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 7+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 7281727094848056129+73786976294838206464*s := by
    have e3 : 36658+82944*t = 36658+82944*(7281727094848056129+73786976294838206464*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (1073734350497914964622994+10880332376531662572355584*s) := by
    rw [show 1073734350497914964622994+10880332376531662572355584*s = 65170+147456*(7281727094848056129+73786976294838206464*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 14 g mem with sel | bad
  swap
  · exact (dropB (A:=1073734350497914964622994) (B:=10880332376531662572355584) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (1073734350497914964622994+10880332376531662572355584*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (232080524398+2304*s+297538935552*(307387083937517898030+3114805482326353341717*s)) % 297538935552 = (85179007*492454744210) % 297538935552 := by
      rw [show 232080524398+2304*s+297538935552*(307387083937517898030+3114805482326353341717*s) = 85179007*(1073734350497914964622994+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (85179007*492454744210) % 297538935552 = 240651312238 by norm_num] at h2
    have hs : s % 129140163 = 3719960 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 14 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 14 0).seed+(Row314ExceptionalBatchTernary.book 14 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 14 0 = (301316767,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1073734350497914964622994+10880332376531662572355584*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (9786605864+1152*s+16529940864*(436331085086283120855+4421416926588954006973*s)) % 16529940864 = (6717236*21625767442) % 16529940864 := by
      rw [show 9786605864+1152*s+16529940864*(436331085086283120855+4421416926588954006973*s) = 6717236*(1073734350497914964622994+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (6717236*21625767442) % 16529940864 = 15327085352 by norm_num] at h2
    have hs : s % 14348907 = 4809444 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 14 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 14 1).seed+(Row314ExceptionalBatchTernary.book 14 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 14 1 = (389564971,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1073734350497914964622994+10880332376531662572355584*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4893302932+576*s+8264970432*(436331085086283120855+4421416926588954006973*s)) % 8264970432 = (3358618*15176431954) % 8264970432 := by
      rw [show 4893302932+576*s+8264970432*(436331085086283120855+4421416926588954006973*s) = 3358618*(1073734350497914964622994+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (3358618*15176431954) % 8264970432 = 4443633556 by norm_num] at h2
    have hs : s % 14348907 = 13568231 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 14 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 14 2).seed+(Row314ExceptionalBatchTernary.book 14 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 14 2 = (1099026718,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1073734350497914964622994+10880332376531662572355584*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (1129431974+1152*s+5509980288*(376932187118298177998+3819517814027571593527*s)) % 5509980288 = (1934267*6230707858) % 5509980288 := by
      rw [show 1129431974+1152*s+5509980288*(376932187118298177998+3819517814027571593527*s) = 1934267*(1073734350497914964622994+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (1934267*6230707858) % 5509980288 = 4951954598 by norm_num] at h2
    have hs : s % 4782969 = 3318162 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 14 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 14 3).seed+(Row314ExceptionalBatchTernary.book 14 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 14 3 = (268771129,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1073734350497914964622994+10880332376531662572355584*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (7248731108+73728*s+13060694016*(11878027786164449250+120362071150296801485*s)) % 13060694016 = (144482*14031830674) % 13060694016 := by
      rw [show 7248731108+73728*s+13060694016*(11878027786164449250+120362071150296801485*s) = 144482*(1073734350497914964622994+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (144482*14031830674) % 13060694016 = 730807268 by norm_num] at h2
    have hs : s % 177147 = 88742 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 14 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 14 4).seed+(Row314ExceptionalBatchTernary.book 14 4).period*(s/177147)
    rw [hseed,hper,show seedTable 14 4 = (7188109,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_15 {w t : ℕ} (eq : D 15 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 15 w := by
  change 1172976969901204143922+1180591620717411303424*w = 36658+82944*t at eq
  have e2 : 49+7*w+81*(14481197159274125233+14575205194042114857*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 69 := by
    clear * - e2
    generalize 14481197159274125233+14575205194042114857*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 69+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 996260112840019580+1152921504606846976*s := by
    have e3 : 36658+82944*t = 36658+82944*(996260112840019580+1152921504606846976*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (146904531198937927253650+170005193383307227693056*s) := by
    rw [show 146904531198937927253650+170005193383307227693056*s = 65170+147456*(996260112840019580+1152921504606846976*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 15 g mem with sel | bad
  swap
  · exact (dropB (A:=146904531198937927253650) (B:=170005193383307227693056) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (146904531198937927253650+170005193383307227693056*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (24984714916+2304*s+297538935552*(13611998206680004642+15752477943148670229*s)) % 297538935552 = (27569602*492454744210) % 297538935552 := by
      rw [show 24984714916+2304*s+297538935552*(13611998206680004642+15752477943148670229*s) = 27569602*(146904531198937927253650+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (27569602*492454744210) % 297538935552 = 228747952036 by norm_num] at h2
    have hs : s % 129140163 = 88438905 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 15 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 15 0).seed+(Row314ExceptionalBatchTernary.book 15 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 15 0 = (7163551374,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (146904531198937927253650+170005193383307227693056*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (12492357458+1152*s+16529940864*(122507983860120041778+141772301488338032061*s)) % 16529940864 = (13784801*21625767442) % 16529940864 := by
      rw [show 12492357458+1152*s+16529940864*(122507983860120041778+141772301488338032061*s) = 13784801*(146904531198937927253650+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13784801*21625767442) % 16529940864 = 12870102866 by norm_num] at h2
    have hs : s % 14348907 = 327904 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 15 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 15 1).seed+(Row314ExceptionalBatchTernary.book 15 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 15 1 = (26560293,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (146904531198937927253650+170005193383307227693056*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (2701998700+576*s+8264970432*(250029278303642548075+289346254078014444989*s)) % 8264970432 = (14066854*15176431954) % 8264970432 := by
      rw [show 2701998700+576*s+8264970432*(250029278303642548075+289346254078014444989*s) = 14066854*(146904531198937927253650+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (14066854*15176431954) % 8264970432 = 3440948524 by norm_num] at h2
    have hs : s % 14348907 = 1282899 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 15 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 15 2).seed+(Row314ExceptionalBatchTernary.book 15 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 15 2 = (103914888,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (146904531198937927253650+170005193383307227693056*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (687989966+1152*s+5509980288*(112481362693315112743+130168999285661270327*s)) % 5509980288 = (4218863*6230707858) % 5509980288 := by
      rw [show 687989966+1152*s+5509980288*(112481362693315112743+130168999285661270327*s) = 4218863*(146904531198937927253650+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4218863*6230707858) % 5509980288 = 1316101838 by norm_num] at h2
    have hs : s % 4782969 = 545236 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 15 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 15 3).seed+(Row314ExceptionalBatchTernary.book 15 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 15 3 = (44164185,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (146904531198937927253650+170005193383307227693056*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (3527050568+73728*s+13060694016*(395968783128362877+458234671184715981*s)) % 13060694016 = (35204*14031830674) % 13060694016 := by
      rw [show 3527050568+73728*s+13060694016*(395968783128362877+458234671184715981*s) = 35204*(146904531198937927253650+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (35204*14031830674) % 13060694016 = 8058668360 by norm_num] at h2
    have hs : s % 177147 = 61464 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 15 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 15 4).seed+(Row314ExceptionalBatchTernary.book 15 4).period*(s/177147)
    rw [hseed,hper,show seedTable 15 4 = (4978653,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_16 {w t : ℕ} (eq : D 16 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 16 w := by
  change 18327765154706314034+18446744073709551616*w = 36658+82944*t at eq
  have e2 : 77+52*w+81*(226268705613658197+227737581156908044*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 29 := by
    clear * - e2
    generalize 226268705613658197+227737581156908044*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 29+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 6670564999183585+18014398509481984*s := by
    have e3 : 36658+82944*t = 36658+82944*(6670564999183585+18014398509481984*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (983614832519614774930+2656331146614175432704*s) := by
    rw [show 983614832519614774930+2656331146614175432704*s = 65170+147456*(6670564999183585+18014398509481984*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 16 g mem with sel | bad
  swap
  · exact (dropB (A:=983614832519614774930) (B:=2656331146614175432704) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (983614832519614774930+2656331146614175432704*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (138841775938+2304*s+297538935552*(283086673952510816+764498383259659541*s)) % 297538935552 = (85632409*492454744210) % 297538935552 := by
      rw [show 138841775938+2304*s+297538935552*(283086673952510816+764498383259659541*s) = 85632409*(983614832519614774930+2656331146614175432704*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (85632409*492454744210) % 297538935552 = 145951876162 by norm_num] at h2
    have hs : s % 129140163 = 3085981 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 16 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 16 0).seed+(Row314ExceptionalBatchTernary.book 16 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 16 0 = (249964490,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (983614832519614774930+2656331146614175432704*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (12757054226+1152*s+16529940864*(413199265833850006+1115877926302700989*s)) % 16529940864 = (6943937*21625767442) % 16529940864 := by
      rw [show 12757054226+1152*s+16529940864*(413199265833850006+1115877926302700989*s) = 6943937*(983614832519614774930+2656331146614175432704*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (6943937*21625767442) % 16529940864 = 16330982162 by norm_num] at h2
    have hs : s % 14348907 = 3102368 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 16 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 16 1).seed+(Row314ExceptionalBatchTernary.book 16 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 16 1 = (251291837,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (983614832519614774930+2656331146614175432704*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (2834347084+576*s+8264970432*(1267031585729348943+3421720935516394941*s)) % 8264970432 = (10646422*15176431954) % 8264970432 := by
      rw [show 2834347084+576*s+8264970432*(1267031585729348943+3421720935516394941*s) = 10646422*(983614832519614774930+2656331146614175432704*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (10646422*15176431954) % 8264970432 = 6766365004 by norm_num] at h2
    have hs : s % 14348907 = 6826420 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 16 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 16 2).seed+(Row314ExceptionalBatchTernary.book 16 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 16 2 = (552940049,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (983614832519614774930+2656331146614175432704*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (4099880336+1152*s+5509980288*(385765477606051083+1041790769694409015*s)) % 5509980288 = (2160968*6230707858) % 5509980288 := by
      rw [show 4099880336+1152*s+5509980288*(385765477606051083+1041790769694409015*s) = 2160968*(983614832519614774930+2656331146614175432704*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2160968*6230707858) % 5509980288 = 1657340816 by norm_num] at h2
    have hs : s % 4782969 = 2662709 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 16 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 16 3).seed+(Row314ExceptionalBatchTernary.book 16 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 16 3 = (215679458,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (983614832519614774930+2656331146614175432704*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (8214740024+73728*s+13060694016*(9586496636985971+25889106957148365*s)) % 13060694016 = (127292*14031830674) % 13060694016 := by
      rw [show 8214740024+73728*s+13060694016*(9586496636985971+25889106957148365*s) = 127292*(983614832519614774930+2656331146614175432704*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (127292*14031830674) % 13060694016 = 11519302712 by norm_num] at h2
    have hs : s % 177147 = 44821 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 16 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 16 4).seed+(Row314ExceptionalBatchTernary.book 16 4).period*(s/177147)
    rw [hseed,hper,show seedTable 16 4 = (3630530,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_17 {w t : ℕ} (eq : D 17 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 17 w := by
  change 9163882577353150258+9223372036854775808*w = 36658+82944*t at eq
  have e2 : 43+26*w+81*(113134352806829015+113868790578454022*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 78 := by
    clear * - e2
    generalize 113134352806829015+113868790578454022*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 78+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 8784082048756096+9007199254740992*s := by
    have e3 : 36658+82944*t = 36658+82944*(8784082048756096+9007199254740992*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (1295265602581378956946+1328165573307087716352*s) := by
    rw [show 1295265602581378956946+1328165573307087716352*s = 65170+147456*(8784082048756096+9007199254740992*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 17 g mem with sel | bad
  swap
  · exact (dropB (A:=1295265602581378956946) (B:=1328165573307087716352) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (1295265602581378956946+1328165573307087716352*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (196287321422+2304*s+297538935552*(183379753445988754+188037630956236053*s)) % 297538935552 = (42124655*492454744210) % 297538935552 := by
      rw [show 196287321422+2304*s+297538935552*(183379753445988754+188037630956236053*s) = 42124655*(1295265602581378956946+1328165573307087716352*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (42124655*492454744210) % 297538935552 = 206929525070 by norm_num] at h2
    have hs : s % 129140163 = 4619012 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 17 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 17 0).seed+(Row314ExceptionalBatchTernary.book 17 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 17 0 = (374140050,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1295265602581378956946+1328165573307087716352*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (10773165988+1152*s+16529940864*(1088236529893508619+1115877926302700989*s)) % 16529940864 = (13887874*21625767442) % 16529940864 := by
      rw [show 10773165988+1152*s+16529940864*(1088236529893508619+1115877926302700989*s) = 13887874*(1295265602581378956946+1328165573307087716352*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13887874*21625767442) % 16529940864 = 16132023460 by norm_num] at h2
    have hs : s % 14348907 = 4651786 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 17 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 17 1).seed+(Row314ExceptionalBatchTernary.book 17 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 17 1 = (376794744,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1295265602581378956946+1328165573307087716352*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (5386582994+576*s+8264970432*(1088236529893508619+1115877926302700989*s)) % 8264970432 = (6943937*15176431954) % 8264970432 := by
      rw [show 5386582994+576*s+8264970432*(1088236529893508619+1115877926302700989*s) = 6943937*(1295265602581378956946+1328165573307087716352*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (6943937*15176431954) % 8264970432 = 4091149202 by norm_num] at h2
    have hs : s % 14348907 = 12099890 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 17 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 17 2).seed+(Row314ExceptionalBatchTernary.book 17 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 17 2 = (980091168,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1295265602581378956946+1328165573307087716352*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (4478778784+1152*s+5509980288*(1015984585198965169+1041790769694409015*s)) % 5509980288 = (4321936*6230707858) % 5509980288 := by
      rw [show 4478778784+1152*s+5509980288*(1015984585198965169+1041790769694409015*s) = 4321936*(1295265602581378956946+1328165573307087716352*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4321936*6230707858) % 5509980288 = 3314681632 by norm_num] at h2
    have hs : s % 4782969 = 3772468 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 17 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 17 3).seed+(Row314ExceptionalBatchTernary.book 17 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 17 3 = (305569986,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (1295265602581378956946+1328165573307087716352*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (1834461514+73728*s+13060694016*(7679644155526493+7874708447666381*s)) % 13060694016 = (77437*14031830674) % 13060694016 := by
      rw [show 1834461514+73728*s+13060694016*(7679644155526493+7874708447666381*s) = 77437*(1295265602581378956946+1328165573307087716352*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (77437*14031830674) % 13060694016 = 11493935434 by norm_num] at h2
    have hs : s % 177147 = 131015 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 17 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 17 4).seed+(Row314ExceptionalBatchTernary.book 17 4).period*(s/177147)
    rw [hseed,hper,show seedTable 17 4 = (10612293,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_18 {w t : ℕ} (eq : D 18 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 18 w := by
  change 73311060618825174834+73786976294838206464*w = 36658+82944*t at eq
  have e2 : 6+46*w+81*(905074822454631788+910950324627632178*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 22 := by
    clear * - e2
    generalize 905074822454631788+910950324627632178*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 22+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 20455060511975136+72057594037927936*s := by
    have e3 : 36658+82944*t = 36658+82944*(20455060511975136+72057594037927936*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (3016221402853805719186+10625324586456701730816*s) := by
    rw [show 3016221402853805719186+10625324586456701730816*s = 65170+147456*(20455060511975136+72057594037927936*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 18 g mem with sel | bad
  swap
  · exact (dropB (A:=3016221402853805719186) (B:=10625324586456701730816) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (3016221402853805719186+10625324586456701730816*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (66913161118+2304*s+297538935552*(544299880627846115+1917419887866506517*s)) % 297538935552 = (53693143*492454744210) % 297538935552 := by
      rw [show 66913161118+2304*s+297538935552*(544299880627846115+1917419887866506517*s) = 53693143*(3016221402853805719186+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (53693143*492454744210) % 297538935552 = 132116259742 by norm_num] at h2
    have hs : s % 129140163 = 28299956 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 18 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 18 0).seed+(Row314ExceptionalBatchTernary.book 18 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 18 0 = (2292296458,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (3016221402853805719186+10625324586456701730816*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (2764268486+1152*s+16529940864*(971327307351388840+3421720935516394941*s)) % 16529940864 = (5323211*21625767442) % 16529940864 := by
      rw [show 2764268486+1152*s+16529940864*(971327307351388840+3421720935516394941*s) = 5323211*(3016221402853805719186+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (5323211*21625767442) % 16529940864 = 14708111174 by norm_num] at h2
    have hs : s % 14348907 = 10367919 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 18 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 18 1).seed+(Row314ExceptionalBatchTernary.book 18 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 18 1 = (839801461,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (3016221402853805719186+10625324586456701730816*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (6102924646+576*s+8264970432*(3589575052884206304+12645092972371170749*s)) % 8264970432 = (9836059*15176431954) % 8264970432 := by
      rw [show 6102924646+576*s+8264970432*(3589575052884206304+12645092972371170749*s) = 9836059*(3016221402853805719186+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (9836059*15176431954) % 8264970432 = 4346139046 by norm_num] at h2
    have hs : s % 14348907 = 11298932 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 18 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 18 2).seed+(Row314ExceptionalBatchTernary.book 18 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 18 2 = (915213514,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (3016221402853805719186+10625324586456701730816*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (5127055172+1152*s+5509980288*(295734176521349055+1041790769694409015*s)) % 5509980288 = (540242*6230707858) % 5509980288 := by
      rw [show 5127055172+1152*s+5509980288*(295734176521349055+1041790769694409015*s) = 540242*(3016221402853805719186+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (540242*6230707858) % 5509980288 = 4546820420 by norm_num] at h2
    have hs : s % 4782969 = 4279293 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 18 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 18 3).seed+(Row314ExceptionalBatchTernary.book 18 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 18 3 = (346622755,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (3016221402853805719186+10625324586456701730816*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (9903597326+73728*s+13060694016*(7349166406121297+25889106957148365*s)) % 13060694016 = (31823*14031830674) % 13060694016 := by
      rw [show 9903597326+73728*s+13060694016*(7349166406121297+25889106957148365*s) = 31823*(3016221402853805719186+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (31823*14031830674) % 13060694016 = 2879825678 by norm_num] at h2
    have hs : s % 177147 = 81881 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 18 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 18 4).seed+(Row314ExceptionalBatchTernary.book 18 4).period*(s/177147)
    rw [hseed,hper,show seedTable 18 4 = (6632383,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_19 {w t : ℕ} (eq : D 19 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 19 w := by
  change 73311060618825173810+73786976294838206464*w = 36658+82944*t at eq
  have e2 : 35+46*w+81*(905074822454631775+910950324627632178*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 2 := by
    clear * - e2
    generalize 905074822454631775+910950324627632178*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 2+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 2663061984091695+72057594037927936*s := by
    have e3 : 36658+82944*t = 36658+82944*(2663061984091695+72057594037927936*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (392684467926225043090+10625324586456701730816*s) := by
    rw [show 392684467926225043090+10625324586456701730816*s = 65170+147456*(2663061984091695+72057594037927936*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 19 g mem with sel | bad
  swap
  · exact (dropB (A:=392684467926225043090) (B:=10625324586456701730816) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (392684467926225043090+10625324586456701730816*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (101407303582+2304*s+297538935552*(70862871278091419+1917419887866506517*s)) % 297538935552 = (53693143*492454744210) % 297538935552 := by
      rw [show 101407303582+2304*s+297538935552*(70862871278091419+1917419887866506517*s) = 53693143*(392684467926225043090+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (53693143*492454744210) % 297538935552 = 132116259742 by norm_num] at h2
    have hs : s % 129140163 = 13328540 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 19 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 19 0).seed+(Row314ExceptionalBatchTernary.book 19 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 19 0 = (1079611742,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (392684467926225043090+10625324586456701730816*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (3481398854+1152*s+16529940864*(126457940557217249+3421720935516394941*s)) % 16529940864 = (5323211*21625767442) % 16529940864 := by
      rw [show 3481398854+1152*s+16529940864*(126457940557217249+3421720935516394941*s) = 5323211*(392684467926225043090+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (5323211*21625767442) % 16529940864 = 14708111174 by norm_num] at h2
    have hs : s % 14348907 = 9745410 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 19 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 19 1).seed+(Row314ExceptionalBatchTernary.book 19 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 19 1 = (789378212,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (392684467926225043090+10625324586456701730816*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (6461489830+576*s+8264970432*(467329874520954265+12645092972371170749*s)) % 8264970432 = (9836059*15176431954) % 8264970432 := by
      rw [show 6461489830+576*s+8264970432*(467329874520954265+12645092972371170749*s) = 9836059*(392684467926225043090+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (9836059*15176431954) % 8264970432 = 4346139046 by norm_num] at h2
    have hs : s % 14348907 = 10676423 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 19 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 19 2).seed+(Row314ExceptionalBatchTernary.book 19 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 19 2 = (864790265,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (392684467926225043090+10625324586456701730816*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (334205252+1152*s+5509980288*(38501887707914731+1041790769694409015*s)) % 5509980288 = (540242*6230707858) % 5509980288 := by
      rw [show 334205252+1152*s+5509980288*(38501887707914731+1041790769694409015*s) = 540242*(392684467926225043090+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (540242*6230707858) % 5509980288 = 4546820420 by norm_num] at h2
    have hs : s % 4782969 = 3656784 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 19 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 19 3).seed+(Row314ExceptionalBatchTernary.book 19 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 19 3 = (296199506,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (392684467926225043090+10625324586456701730816*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (3557164814+73728*s+13060694016*(956794317936516+25889106957148365*s)) % 13060694016 = (31823*14031830674) % 13060694016 := by
      rw [show 3557164814+73728*s+13060694016*(956794317936516+25889106957148365*s) = 31823*(392684467926225043090+10625324586456701730816*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (31823*14031830674) % 13060694016 = 2879825678 by norm_num] at h2
    have hs : s % 177147 = 167960 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 19 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 19 4).seed+(Row314ExceptionalBatchTernary.book 19 4).period*(s/177147)
    rw [hseed,hper,show seedTable 19 4 = (13604762,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_20 {w t : ℕ} (eq : D 20 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 20 w := by
  change 146622121237650313010+147573952589676412928*w = 36658+82944*t at eq
  have e2 : 47+11*w+81*(1810149644909263123+1821900649255264357*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 22 := by
    clear * - e2
    generalize 1810149644909263123+1821900649255264357*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 22+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 40910121023950272+144115188075855872*s := by
    have e3 : 36658+82944*t = 36658+82944*(40910121023950272+144115188075855872*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (6032442805707611373202+21250649172913403461632*s) := by
    rw [show 6032442805707611373202+21250649172913403461632*s = 65170+147456*(40910121023950272+144115188075855872*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 20 g mem with sel | bad
  swap
  · exact (dropB (A:=6032442805707611373202) (B:=21250649172913403461632) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (6032442805707611373202+21250649172913403461632*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (145042823402+2304*s+297538935552*(1853423753394254827+6529105906293894421*s)) % 297538935552 = (91416653*492454744210) % 297538935552 := by
      rw [show 145042823402+2304*s+297538935552*(1853423753394254827+6529105906293894421*s) = 91416653*(6032442805707611373202+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (91416653*492454744210) % 297538935552 = 257314711274 by norm_num] at h2
    have hs : s % 129140163 = 48729118 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 20 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 20 0).seed+(Row314ExceptionalBatchTernary.book 20 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 20 0 = (3947058580,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (6032442805707611373202+21250649172913403461632*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (15857577958+1152*s+16529940864*(3589575052884206265+12645092972371170749*s)) % 16529940864 = (9836059*21625767442) % 16529940864 := by
      rw [show 15857577958+1152*s+16529940864*(3589575052884206265+12645092972371170749*s) = 9836059*(6032442805707611373202+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (9836059*21625767442) % 16529940864 = 3809875558 by norm_num] at h2
    have hs : s % 14348907 = 3890832 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 20 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 20 1).seed+(Row314ExceptionalBatchTernary.book 20 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 20 1 = (315157414,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (6032442805707611373202+21250649172913403461632*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4384608950+576*s+8264970432*(8826070543949841138+31091837046080722365*s)) % 8264970432 = (12092483*15176431954) % 8264970432 := by
      rw [show 4384608950+576*s+8264970432*(8826070543949841138+31091837046080722365*s) = 12092483*(6032442805707611373202+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (12092483*15176431954) % 8264970432 = 2761374710 by norm_num] at h2
    have hs : s % 14348907 = 11530792 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 20 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 20 2).seed+(Row314ExceptionalBatchTernary.book 20 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 20 2 = (933994174,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (6032442805707611373202+21250649172913403461632*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (4053210466+1152*s+5509980288*(295734176521349052+1041790769694409015*s)) % 5509980288 = (270121*6230707858) % 5509980288 := by
      rw [show 4053210466+1152*s+5509980288*(295734176521349052+1041790769694409015*s) = 270121*(6032442805707611373202+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (270121*6230707858) % 5509980288 = 5028400354 by norm_num] at h2
    have hs : s % 4782969 = 846519 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 20 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 20 3).seed+(Row314ExceptionalBatchTernary.book 20 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 20 3 = (68568061,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (6032442805707611373202+21250649172913403461632*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (1578285850+73728*s+13060694016*(48259287430071570+170004295033004237*s)) % 13060694016 = (104485*14031830674) % 13060694016 := by
      rw [show 1578285850+73728*s+13060694016*(48259287430071570+170004295033004237*s) = 104485*(6032442805707611373202+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (104485*14031830674) % 13060694016 = 681900826 by norm_num] at h2
    have hs : s % 177147 = 164989 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 20 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 20 4).seed+(Row314ExceptionalBatchTernary.book 20 4).period*(s/177147)
    rw [hseed,hper,show seedTable 20 4 = (13364131,14348907) from rfl]
    dsimp only
    clear * - hs
    omega


end CollatzConjecture.Row314ExceptionalFloorHull
