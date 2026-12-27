import Collatz.Community.Ledger.Row314ExceptionalFloorHull

/-!
Part B helper for the exact Floor hull (rows 0-10): on donor line `D j`, the 127-clause equation
`D j w = 36658+82944*t` with `Foot (65170+147456*t)` forces `ReceiptClass j w` (see `Row314ExceptionalFloorHullB`).
-/

namespace CollatzConjecture.Row314ExceptionalFloorHull
open ThreeHeightSixGateCertificates (Form value)
open Row314ExceptionalBatchRefined (rim)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem drop {A B s gs gc : ℕ} (hB : 309237645312 ∣ B) (cong : (A+B*s) % gs = gc % gs)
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

theorem tower_row_0 {w t : ℕ} (eq : D 0 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 0 w := by
  change 7037861819407215169330+7083549724304467820544*w = 36658+82944*t at eq
  have e2 : 10+42*w+81*(86887182955644631720+87451231164252689142*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 27 = 24 := by
    clear * - e2
    generalize 86887182955644631720+87451231164252689142*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 24+27*s := ⟨w/27,by rw [← hw]; exact (Nat.mod_add_div w 27).symm⟩
  have ht : t = 2134488995017294112+2305843009213693952*s := by
    have e3 : 36658+82944*t = 36658+82944*(2134488995017294112+2305843009213693952*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (314743209249270120644242+340010386766614455386112*s) := by
    rw [show 314743209249270120644242+340010386766614455386112*s = 65170+147456*(2134488995017294112+2305843009213693952*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 0 g mem with sel | bad
  swap
  · exact (drop (A:=314743209249270120644242) (B:=340010386766614455386112) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (314743209249270120644242+340010386766614455386112*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (239400910418+2304*s+297538935552*(14581864714792229412+15752477943148670229*s)) % 297538935552 = (13784801*492454744210) % 297538935552 := by
      rw [show 239400910418+2304*s+297538935552*(14581864714792229412+15752477943148670229*s) = 13784801*(314743209249270120644242+340010386766614455386112*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13784801*492454744210) % 297538935552 = 263143443794 by norm_num] at h2
    have hs : s % 129140163 = 10304919 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 0 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 0 0).seed+(Row314ExceptionalBatchTernary.book 0 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 0 0 = (278232837,3486784401) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (314743209249270120644242+340010386766614455386112*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (8711659564+1152*s+16529940864*(267844078114236887911+289346254078014444989*s)) % 16529940864 = (14066854*21625767442) % 16529940864 := by
      rw [show 8711659564+1152*s+16529940864*(267844078114236887911+289346254078014444989*s) = 14066854*(314743209249270120644242+340010386766614455386112*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (14066854*21625767442) % 16529940864 = 11155841836 by norm_num] at h2
    have hs : s % 14348907 = 2121686 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 0 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 0 1).seed+(Row314ExceptionalBatchTernary.book 0 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 0 1 = (57285546,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (314743209249270120644242+340010386766614455386112*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4355829782+576*s+8264970432*(267844078114236887911+289346254078014444989*s)) % 8264970432 = (7033427*15176431954) % 8264970432 := by
      rw [show 4355829782+576*s+8264970432*(267844078114236887911+289346254078014444989*s) = 7033427*(314743209249270120644242+340010386766614455386112*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (7033427*15176431954) % 8264970432 = 1720474262 by norm_num] at h2
    have hs : s % 14348907 = 9773637 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 0 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 0 2).seed+(Row314ExceptionalBatchTernary.book 0 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 0 2 = (263888223,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (314743209249270120644242+340010386766614455386112*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2417272360+1152*s+5509980288*(257103051618283370949+277742951875337683255*s)) % 5509980288 = (4500916*6230707858) % 5509980288 := by
      rw [show 2417272360+1152*s+5509980288*(257103051618283370949+277742951875337683255*s) = 4500916*(314743209249270120644242+340010386766614455386112*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4500916*6230707858) % 5509980288 = 4986637864 by norm_num] at h2
    have hs : s % 4782969 = 2230352 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 0 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 0 3).seed+(Row314ExceptionalBatchTernary.book 0 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 0 3 = (60219528,129140163) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (314743209249270120644242+340010386766614455386112*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (7621694116+73728*s+13060694016*(424181897410561973+458234671184715981*s)) % 13060694016 = (17602*14031830674) % 13060694016 := by
      rw [show 7621694116+73728*s+13060694016*(424181897410561973+458234671184715981*s) = 17602*(314743209249270120644242+340010386766614455386112*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (17602*14031830674) % 13060694016 = 10559681188 by norm_num] at h2
    have hs : s % 177147 = 39849 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 0 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 0 4).seed+(Row314ExceptionalBatchTernary.book 0 4).period*(s/177147)
    rw [hseed,hper,show seedTable 0 4 = (1075947,4782969) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_1 {w t : ℕ} (eq : D 1 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 1 w := by
  change 1759465454851806215986+1770887431076116955136*w = 36658+82944*t at eq
  have e2 : 55+51*w+81*(21721795738911187851+21862807791063172285*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 27 = 3 := by
    clear * - e2
    generalize 21721795738911187851+21862807791063172285*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 3+27*s := ⟨w/27,by rw [← hw]; exact (Nat.mod_add_div w 27).symm⟩
  have ht : t = 85263885851660844+576460752303423488*s := by
    have e3 : 36658+82944*t = 36658+82944*(85263885851660844+576460752303423488*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (12572671552142501478034+85002596691653613846528*s) := by
    rw [show 12572671552142501478034+85002596691653613846528*s = 65170+147456*(85263885851660844+576460752303423488*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 1 g mem with sel | bad
  swap
  · exact (drop (A:=12572671552142501478034) (B:=85002596691653613846528) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (12572671552142501478034+85002596691653613846528*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (283403903816+2304*s+297538935552*(2329937425676597810+15752477943148670229*s)) % 297538935552 = (55139204*492454744210) % 297538935552 := by
      rw [show 283403903816+2304*s+297538935552*(2329937425676597810+15752477943148670229*s) = 55139204*(12572671552142501478034+85002596691653613846528*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (55139204*492454744210) % 297538935552 = 159956968520 by norm_num] at h2
    have hs : s % 129140163 = 75560764 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 1 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 1 0).seed+(Row314ExceptionalBatchTernary.book 1 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 1 0 = (2040140631,3486784401) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (12572671552142501478034+85002596691653613846528*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (20844190+1152*s+16529940864*(10055659442076792210+67985325193499825597*s)) % 16529940864 = (13220695*21625767442) % 16529940864 := by
      rw [show 20844190+1152*s+16529940864*(10055659442076792210+67985325193499825597*s) = 13220695*(12572671552142501478034+85002596691653613846528*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13220695*21625767442) % 16529940864 = 16298624926 by norm_num] at h2
    have hs : s % 14348907 = 14130018 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 1 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 1 1).seed+(Row314ExceptionalBatchTernary.book 1 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 1 1 = (381510489,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (12572671552142501478034+85002596691653613846528*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4731212498+576*s+8264970432*(20969436831089380298+141772301488338032061*s)) % 8264970432 = (13784801*15176431954) % 8264970432 := by
      rw [show 4731212498+576*s+8264970432*(20969436831089380298+141772301488338032061*s) = 13784801*(12572671552142501478034+85002596691653613846528*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13784801*15176431954) % 8264970432 = 5705286674 by norm_num] at h2
    have hs : s % 14348907 = 1691101 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 1 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 1 2).seed+(Row314ExceptionalBatchTernary.book 1 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 1 2 = (45659730,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (12572671552142501478034+85002596691653613846528*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (4746417562+1152*s+5509980288*(8339423548205200452+56382022990823063863*s)) % 5509980288 = (3654757*6230707858) % 5509980288 := by
      rw [show 4746417562+1152*s+5509980288*(8339423548205200452+56382022990823063863*s) = 3654757*(12572671552142501478034+85002596691653613846528*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (3654757*6230707858) % 5509980288 = 4994990362 by norm_num] at h2
    have hs : s % 4782969 = 215775 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 1 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 1 3).seed+(Row314ExceptionalBatchTernary.book 1 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 1 3 = (5825928,129140163) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (12572671552142501478034+85002596691653613846528*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (6240291472+73728*s+13060694016*(67777153155782900+458234671184715981*s)) % 13060694016 = (70408*14031830674) % 13060694016 := by
      rw [show 6240291472+73728*s+13060694016*(67777153155782900+458234671184715981*s) = 70408*(12572671552142501478034+85002596691653613846528*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (70408*14031830674) % 13060694016 = 3056642704 by norm_num] at h2
    have hs : s % 177147 = 133966 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 1 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 1 4).seed+(Row314ExceptionalBatchTernary.book 1 4).period*(s/177147)
    rw [hseed,hper,show seedTable 1 4 = (3617085,4782969) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_2 {w t : ℕ} (eq : D 2 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 2 w := by
  change 1172976969901202530098+1180591620717411303424*w = 36658+82944*t at eq
  have e2 : 69+7*w+81*(14481197159274105309+14575205194042114857*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 43 := by
    clear * - e2
    generalize 14481197159274105309+14575205194042114857*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 43+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 626186543460043988+1152921504606846976*s := by
    have e3 : 36658+82944*t = 36658+82944*(626186543460043988+1152921504606846976*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (92334962952444246359698+170005193383307227693056*s) := by
    rw [show 92334962952444246359698+170005193383307227693056*s = 65170+147456*(626186543460043988+1152921504606846976*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 2 g mem with sel | bad
  swap
  · exact (drop (A:=92334962952444246359698) (B:=170005193383307227693056) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (92334962952444246359698+170005193383307227693056*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (149729511844+2304*s+297538935552*(8555647261965616401+15752477943148670229*s)) % 297538935552 = (27569602*492454744210) % 297538935552 := by
      rw [show 149729511844+2304*s+297538935552*(8555647261965616401+15752477943148670229*s) = 27569602*(92334962952444246359698+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (27569602*492454744210) % 297538935552 = 228747952036 by norm_num] at h2
    have hs : s % 129140163 = 34296198 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 2 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 2 0).seed+(Row314ExceptionalBatchTernary.book 2 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 2 0 = (2777992081,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (92334962952444246359698+170005193383307227693056*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (8744992466+1152*s+16529940864*(77000825357690547613+141772301488338032061*s)) % 16529940864 = (13784801*21625767442) % 16529940864 := by
      rw [show 8744992466+1152*s+16529940864*(77000825357690547613+141772301488338032061*s) = 13784801*(92334962952444246359698+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13784801*21625767442) % 16529940864 = 12870102866 by norm_num] at h2
    have hs : s % 14348907 = 3580825 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 2 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 2 1).seed+(Row314ExceptionalBatchTernary.book 2 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 2 1 = (290046868,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (92334962952444246359698+170005193383307227693056*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (828316204+576*s+8264970432*(157152702920576178134+289346254078014444989*s)) % 8264970432 = (14066854*15176431954) % 8264970432 := by
      rw [show 828316204+576*s+8264970432*(157152702920576178134+289346254078014444989*s) = 14066854*(92334962952444246359698+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (14066854*15176431954) % 8264970432 = 3440948524 by norm_num] at h2
    have hs : s % 14348907 = 4535820 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 2 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 2 2).seed+(Row314ExceptionalBatchTernary.book 2 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 2 2 = (367401463,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (92334962952444246359698+170005193383307227693056*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2450605262+1152*s+5509980288*(70698720947300381799+130168999285661270327*s)) % 5509980288 = (4218863*6230707858) % 5509980288 := by
      rw [show 2450605262+1152*s+5509980288*(70698720947300381799+130168999285661270327*s) = 4218863*(92334962952444246359698+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4218863*6230707858) % 5509980288 = 1316101838 by norm_num] at h2
    have hs : s % 4782969 = 3798157 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 2 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 2 3).seed+(Row314ExceptionalBatchTernary.book 2 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 2 3 = (307650760,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (92334962952444246359698+170005193383307227693056*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (11848877384+73728*s+13060694016*(248881110896231813+458234671184715981*s)) % 13060694016 = (35204*14031830674) % 13060694016 := by
      rw [show 11848877384+73728*s+13060694016*(248881110896231813+458234671184715981*s) = 35204*(92334962952444246359698+170005193383307227693056*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (35204*14031830674) % 13060694016 = 8058668360 by norm_num] at h2
    have hs : s % 177147 = 125739 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 2 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 2 4).seed+(Row314ExceptionalBatchTernary.book 2 4).period*(s/177147)
    rw [hseed,hper,show seedTable 2 4 = (10184902,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_3 {w t : ℕ} (eq : D 3 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 3 w := by
  change 600564208589415696924466+604462909807314587353088*w = 36658+82944*t at eq
  have e2 : 7+20*w+81*(7414372945548341937339+7462505059349562806828*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 6 := by
    clear * - e2
    generalize 7414372945548341937339+7462505059349562806828*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 6+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 50966214161763397244+590295810358705651712*s := by
    have e3 : 36658+82944*t = 36658+82944*(50966214161763397244+590295810358705651712*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (7515274075436983504076434+87042659012253300578844672*s) := by
    rw [show 7515274075436983504076434+87042659012253300578844672*s = 65170+147456*(50966214161763397244+590295810358705651712*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 3 g mem with sel | bad
  swap
  · exact (drop (A:=7515274075436983504076434) (B:=87042659012253300578844672) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (7515274075436983504076434+87042659012253300578844672*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (96761935106+2304*s+297538935552*(1492121835149143741376+17281904930935288982805*s)) % 297538935552 = (59074937*492454744210) % 297538935552 := by
      rw [show 96761935106+2304*s+297538935552*(1492121835149143741376+17281904930935288982805*s) = 59074937*(7515274075436983504076434+87042659012253300578844672*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (59074937*492454744210) % 297538935552 = 136331483138 by norm_num] at h2
    have hs : s % 129140163 = 17174283 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 3 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 3 0).seed+(Row314ExceptionalBatchTernary.book 3 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 3 0 = (1391116929,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (7515274075436983504076434+87042659012253300578844672*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (1158714616+1152*s+16529940864*(3643583397283721401454+42200348789546115716541*s)) % 16529940864 = (8014108*21625767442) % 16529940864 := by
      rw [show 1158714616+1152*s+16529940864*(3643583397283721401454+42200348789546115716541*s) = 8014108*(7515274075436983504076434+87042659012253300578844672*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (8014108*21625767442) % 16529940864 = 12835403896 by norm_num] at h2
    have hs : s % 14348907 = 10136015 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 3 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 3 1).seed+(Row314ExceptionalBatchTernary.book 3 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 3 1 = (821017221,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (7515274075436983504076434+87042659012253300578844672*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (579357308+576*s+8264970432*(3643583397283721401454+42200348789546115716541*s)) % 8264970432 = (4007054*15176431954) % 8264970432 := by
      rw [show 579357308+576*s+8264970432*(3643583397283721401454+42200348789546115716541*s) = 4007054*(7515274075436983504076434+87042659012253300578844672*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4007054*15176431954) % 8264970432 = 6015213308 by norm_num] at h2
    have hs : s % 14348907 = 9437250 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 3 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 3 2).seed+(Row314ExceptionalBatchTernary.book 3 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 3 2 = (764417256,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (7515274075436983504076434+87042659012253300578844672*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (3521501302+1152*s+5509980288*(4407074779145449357073+51043182642724023730487*s)) % 5509980288 = (3231139*6230707858) % 5509980288 := by
      rw [show 3521501302+1152*s+5509980288*(4407074779145449357073+51043182642724023730487*s) = 3231139*(7515274075436983504076434+87042659012253300578844672*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (3231139*6230707858) % 5509980288 = 5340980470 by norm_num] at h2
    have hs : s % 4782969 = 1579409 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 3 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 3 3).seed+(Row314ExceptionalBatchTernary.book 3 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 3 3 = (127932135,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (7515274075436983504076434+87042659012253300578844672*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (9350631238+73728*s+13060694016*(35875183371363472460+415509976329649627341*s)) % 13060694016 = (62347*14031830674) % 13060694016 := by
      rw [show 9350631238+73728*s+13060694016*(35875183371363472460+415509976329649627341*s) = 62347*(7515274075436983504076434+87042659012253300578844672*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (62347*14031830674) % 13060694016 = 11140452166 by norm_num] at h2
    have hs : s % 177147 = 24276 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 3 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 3 4).seed+(Row314ExceptionalBatchTernary.book 3 4).period*(s/177147)
    rw [hseed,hper,show seedTable 3 4 = (1966362,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_4 {w t : ℕ} (eq : D 4 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 4 w := by
  change 4691907879604810105650+4722366482869645213696*w = 36658+82944*t at eq
  have e2 : 33+28*w+81*(57924788637096421057+58300820776168459428*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 67 := by
    clear * - e2
    generalize 57924788637096421057+58300820776168459428*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 67+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 3871171660781624221+4611686018427387904*s := by
    have e3 : 36658+82944*t = 36658+82944*(3871171660781624221+4611686018427387904*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (570827488412215181196946+680020773533228910772224*s) := by
    rw [show 570827488412215181196946+680020773533228910772224*s = 65170+147456*(3871171660781624221+4611686018427387904*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 4 g mem with sel | bad
  swap
  · exact (drop (A:=570827488412215181196946) (B:=680020773533228910772224) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (570827488412215181196946+680020773533228910772224*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (77695762372+2304*s+297538935552*(137100541279021641925+163326430532825083157*s)) % 297538935552 = (71462482*492454744210) % 297538935552 := by
      rw [show 77695762372+2304*s+297538935552*(137100541279021641925+163326430532825083157*s) = 71462482*(570827488412215181196946+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (71462482*492454744210) % 297538935552 = 25289367748 by norm_num] at h2
    have hs : s % 129140163 = 106394332 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 4 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 4 0).seed+(Row314ExceptionalBatchTernary.book 4 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 4 0 = (8617940959,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (570827488412215181196946+680020773533228910772224*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (3434778710+1152*s+16529940864*(242884926351098976638+289346254078014444989*s)) % 16529940864 = (7033427*21625767442) % 16529940864 := by
      rw [show 3434778710+1152*s+16529940864*(242884926351098976638+289346254078014444989*s) = 7033427*(570827488412215181196946+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (7033427*21625767442) % 16529940864 = 13842891350 by norm_num] at h2
    have hs : s % 14348907 = 9034820 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 4 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 4 1).seed+(Row314ExceptionalBatchTernary.book 4 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 4 1 = (731820487,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (570827488412215181196946+680020773533228910772224*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (6438179758+576*s+8264970432*(738394898931146876982+879642064436720096701*s)) % 8264970432 = (10691167*15176431954) % 8264970432 := by
      rw [show 6438179758+576*s+8264970432*(738394898931146876982+879642064436720096701*s) = 10691167*(570827488412215181196946+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (10691167*15176431954) % 8264970432 = 1448542318 by norm_num] at h2
    have hs : s % 14348907 = 5686342 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 4 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 4 2).seed+(Row314ExceptionalBatchTernary.book 4 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 4 2 = (460593769,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (570827488412215181196946+680020773533228910772224*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (287585108+1152*s+5509980288*(233144806473249029570+277742951875337683255*s)) % 5509980288 = (2250458*6230707858) % 5509980288 := by
      rw [show 287585108+1152*s+5509980288*(233144806473249029570+277742951875337683255*s) = 2250458*(570827488412215181196946+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2250458*6230707858) % 5509980288 = 5248309076 by norm_num] at h2
    have hs : s % 4782969 = 4306184 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 4 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 4 3).seed+(Row314ExceptionalBatchTernary.book 4 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 4 3 = (348800971,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (570827488412215181196946+680020773533228910772224*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (10167048530+73728*s+13060694016*(384654346802814326+458234671184715981*s)) % 13060694016 = (8801*14031830674) % 13060694016 := by
      rw [show 10167048530+73728*s+13060694016*(384654346802814326+458234671184715981*s) = 8801*(570827488412215181196946+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (8801*14031830674) % 13060694016 = 5279840594 by norm_num] at h2
    have hs : s % 177147 = 110860 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 4 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 4 4).seed+(Row314ExceptionalBatchTernary.book 4 4).period*(s/177147)
    rw [hseed,hper,show seedTable 4 4 = (8979727,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_5 {w t : ℕ} (eq : D 5 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 5 w := by
  change 18767631518419240409906+18889465931478580854784*w = 36658+82944*t at eq
  have e2 : 74+31*w+81*(231699154548385684072+233203283104673837713*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 20 := by
    clear * - e2
    generalize 231699154548385684072+233203283104673837713*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 20+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 4781020328751818787+18446744073709551616*s := by
    have e3 : 36658+82944*t = 36658+82944*(4781020328751818787+18446744073709551616*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (704990133596428191121042+2720083094132915643088896*s) := by
    rw [show 704990133596428191121042+2720083094132915643088896*s = 65170+147456*(4781020328751818787+18446744073709551616*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 5 g mem with sel | bad
  swap
  · exact (drop (A:=704990133596428191121042) (B:=2720083094132915643088896) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (704990133596428191121042+2720083094132915643088896*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (143100663628+2304*s+297538935552*(195323534576329486228+753622240891530734869*s)) % 297538935552 = (82435702*492454744210) % 297538935552 := by
      rw [show 143100663628+2304*s+297538935552*(195323534576329486228+753622240891530734869*s) = 82435702*(704990133596428191121042+2720083094132915643088896*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (82435702*492454744210) % 297538935552 = 197578923340 by norm_num] at h2
    have hs : s % 129140163 = 23645078 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 5 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 5 0).seed+(Row314ExceptionalBatchTernary.book 5 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 5 0 = (1915251338,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (704990133596428191121042+2720083094132915643088896*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (3077347610+1152*s+16529940864*(533970607026499766471+2060233685154131400125*s)) % 16529940864 = (12520037*21625767442) % 16529940864 := by
      rw [show 3077347610+1152*s+16529940864*(533970607026499766471+2060233685154131400125*s) = 12520037*(704990133596428191121042+2720083094132915643088896*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (12520037*21625767442) % 16529940864 = 2276938010 by norm_num] at h2
    have hs : s % 14348907 = 13654107 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 5 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 5 1).seed+(Row314ExceptionalBatchTernary.book 5 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 5 1 = (1105982687,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (704990133596428191121042+2720083094132915643088896*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (6259464208+576*s+8264970432*(1145941209106732571263+4421416926588954006973*s)) % 8264970432 = (13434472*15176431954) % 8264970432 := by
      rw [show 6259464208+576*s+8264970432*(1145941209106732571263+4421416926588954006973*s) = 13434472*(704990133596428191121042+2720083094132915643088896*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (13434472*15176431954) % 8264970432 = 1244593360 by norm_num] at h2
    have hs : s % 14348907 = 5642534 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 5 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 5 2).seed+(Row314ExceptionalBatchTernary.book 5 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 5 2 = (457045274,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (704990133596428191121042+2720083094132915643088896*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2292940694+1152*s+5509980288*(377970616919033689828+1458334572592748986679*s)) % 5509980288 = (2954099*6230707858) % 5509980288 := by
      rw [show 2292940694+1152*s+5509980288*(377970616919033689828+1458334572592748986679*s) = 2954099*(704990133596428191121042+2720083094132915643088896*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2954099*6230707858) % 5509980288 = 130683926 by norm_num] at h2
    have hs : s % 4782969 = 2906010 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 5 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 5 3).seed+(Row314ExceptionalBatchTernary.book 5 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 5 3 = (235386830,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (704990133596428191121042+2720083094132915643088896*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (1152147998+73728*s+13060694016*(2509275257528332966+9681606708039491789*s)) % 13060694016 = (46487*14031830674) % 13060694016 := by
      rw [show 1152147998+73728*s+13060694016*(2509275257528332966+9681606708039491789*s) = 46487*(704990133596428191121042+2720083094132915643088896*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (46487*14031830674) % 13060694016 = 7471301150 by norm_num] at h2
    have hs : s % 177147 = 85709 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 5 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 5 4).seed+(Row314ExceptionalBatchTernary.book 5 4).period*(s/177147)
    rw [hseed,hper,show seedTable 5 4 = (6942449,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_6 {w t : ℕ} (eq : D 6 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 6 w := by
  change 4691907879604810101554+4722366482869645213696*w = 36658+82944*t at eq
  have e2 : 68+28*w+81*(57924788637096421006+58300820776168459428*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 5 := by
    clear * - e2
    generalize 57924788637096421006+58300820776168459428*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 5+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 341239152849549529+4611686018427387904*s := by
    have e3 : 36658+82944*t = 36658+82944*(341239152849549529+4611686018427387904*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (50317760522583175413394+680020773533228910772224*s) := by
    rw [show 50317760522583175413394+680020773533228910772224*s = 65170+147456*(341239152849549529+4611686018427387904*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 6 g mem with sel | bad
  swap
  · exact (drop (A:=50317760522583175413394) (B:=680020773533228910772224) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (50317760522583175413394+680020773533228910772224*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (5466910660+2304*s+297538935552*(12085248772414788149+163326430532825083157*s)) % 297538935552 = (71462482*492454744210) % 297538935552 := by
      rw [show 5466910660+2304*s+297538935552*(12085248772414788149+163326430532825083157*s) = 71462482*(50317760522583175413394+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (71462482*492454744210) % 297538935552 = 25289367748 by norm_num] at h2
    have hs : s % 129140163 = 8603497 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 6 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 6 0).seed+(Row314ExceptionalBatchTernary.book 6 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 6 0 = (696883262,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (50317760522583175413394+680020773533228910772224*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (380234582+1152*s+16529940864*(21410015822248413804+289346254078014444989*s)) % 16529940864 = (7033427*21625767442) % 16529940864 := by
      rw [show 380234582+1152*s+16529940864*(21410015822248413804+289346254078014444989*s) = 7033427*(50317760522583175413394+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (7033427*21625767442) % 16529940864 = 13842891350 by norm_num] at h2
    have hs : s % 14348907 = 11686334 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 6 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 6 1).seed+(Row314ExceptionalBatchTernary.book 6 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 6 1 = (946593059,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (50317760522583175413394+680020773533228910772224*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (4910907694+576*s+8264970432*(65088627386990753572+879642064436720096701*s)) % 8264970432 = (10691167*15176431954) % 8264970432 := by
      rw [show 4910907694+576*s+8264970432*(65088627386990753572+879642064436720096701*s) = 10691167*(50317760522583175413394+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (10691167*15176431954) % 8264970432 = 1448542318 by norm_num] at h2
    have hs : s % 14348907 = 8337856 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 6 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 6 2).seed+(Row314ExceptionalBatchTernary.book 6 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 6 2 = (675366341,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (50317760522583175413394+680020773533228910772224*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2743021268+1152*s+5509980288*(20551435902002901643+277742951875337683255*s)) % 5509980288 = (2250458*6230707858) % 5509980288 := by
      rw [show 2743021268+1152*s+5509980288*(20551435902002901643+277742951875337683255*s) = 2250458*(50317760522583175413394+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2250458*6230707858) % 5509980288 = 5248309076 by norm_num] at h2
    have hs : s % 4782969 = 2174729 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 6 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 6 3).seed+(Row314ExceptionalBatchTernary.book 6 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 6 3 = (176153054,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (50317760522583175413394+680020773533228910772224*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (10586634578+73728*s+13060694016*(33906820710809501+458234671184715981*s)) % 13060694016 = (8801*14031830674) % 13060694016 := by
      rw [show 10586634578+73728*s+13060694016*(33906820710809501+458234671184715981*s) = 8801*(50317760522583175413394+680020773533228910772224*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (8801*14031830674) % 13060694016 = 5279840594 by norm_num] at h2
    have hs : s % 177147 = 105169 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 6 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 6 4).seed+(Row314ExceptionalBatchTernary.book 6 4).period*(s/177147)
    rw [hseed,hper,show seedTable 6 4 = (8518694,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_7 {w t : ℕ} (eq : D 7 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 7 w := by
  change 2402256834357662668545842+2417851639229258349412352*w = 36658+82944*t at eq
  have e2 : 59+80*w+81*(29657491782193366278343+29850020237398251227312*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 13 := by
    clear * - e2
    generalize 29657491782193366278343+29850020237398251227312*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 13+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 407917729363643195540+2361183241434822606848*s := by
    have e3 : 36658+82944*t = 36658+82944*(407917729363643195540+2361183241434822606848*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (60149916701045371041611410+348170636049013202315378688*s) := by
    rw [show 60149916701045371041611410+348170636049013202315378688*s = 65170+147456*(407917729363643195540+2361183241434822606848*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 7 g mem with sel | bad
  swap
  · exact (drop (A:=60149916701045371041611410) (B:=348170636049013202315378688) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (60149916701045371041611410+348170636049013202315378688*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (54187079438+2304*s+297538935552*(9512303461961842549381+55060836793892450692373*s)) % 297538935552 = (47053775*492454744210) % 297538935552 := by
      rw [show 54187079438+2304*s+297538935552*(9512303461961842549381+55060836793892450692373*s) = 47053775*(60149916701045371041611410+348170636049013202315378688*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (47053775*492454744210) % 297538935552 = 278480629262 by norm_num] at h2
    have hs : s % 129140163 = 97349631 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 7 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 7 0).seed+(Row314ExceptionalBatchTernary.book 7 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 7 0 = (7885320124,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (60149916701045371041611410+348170636049013202315378688*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (12931168510+1152*s+16529940864*(7290527119837089400665+42200348789546115716541*s)) % 16529940864 = (2003527*21625767442) % 16529940864 := by
      rw [show 12931168510+1152*s+16529940864*(7290527119837089400665+42200348789546115716541*s) = 2003527*(60149916701045371041611410+348170636049013202315378688*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2003527*21625767442) % 16529940864 = 7341336190 by norm_num] at h2
    have hs : s % 14348907 = 9496622 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 7 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 7 1).seed+(Row314ExceptionalBatchTernary.book 7 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 7 1 = (769226395,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (60149916701045371041611410+348170636049013202315378688*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (2921404226+576*s+8264970432*(59503996478383418429842+344431803693203409393085*s)) % 8264970432 = (8176217*15176431954) % 8264970432 := by
      rw [show 2921404226+576*s+8264970432*(59503996478383418429842+344431803693203409393085*s) = 8176217*(60149916701045371041611410+348170636049013202315378688*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (8176217*15176431954) % 8264970432 = 6224593730 by norm_num] at h2
    have hs : s % 14348907 = 5734704 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 7 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 7 2).seed+(Row314ExceptionalBatchTernary.book 7 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 7 2 = (464511037,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (60149916701045371041611410+348170636049013202315378688*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (1911207934+1152*s+5509980288*(21871581359511268201997+126601046368638347149623*s)) % 5509980288 = (2003527*6230707858) % 5509980288 := by
      rw [show 1911207934+1152*s+5509980288*(21871581359511268201997+126601046368638347149623*s) = 2003527*(60149916701045371041611410+348170636049013202315378688*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2003527*6230707858) % 5509980288 = 2122043518 by norm_num] at h2
    have hs : s % 4782969 = 183017 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 7 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 7 3).seed+(Row314ExceptionalBatchTernary.book 7 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 7 3 = (14824390,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (60149916701045371041611410+348170636049013202315378688*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (3758135086+73728*s+13060694016*(683660046976180702449+3957284838481883537613*s)) % 13060694016 = (148447*14031830674) % 13060694016 := by
      rw [show 3758135086+73728*s+13060694016*(683660046976180702449+3957284838481883537613*s) = 148447*(60149916701045371041611410+348170636049013202315378688*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (148447*14031830674) % 13060694016 = 11443615534 by norm_num] at h2
    have hs : s % 177147 = 104241 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 7 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 7 4).seed+(Row314ExceptionalBatchTernary.book 7 4).period*(s/177147)
    rw [hseed,hper,show seedTable 7 4 = (8443534,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_8 {w t : ℕ} (eq : D 8 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 8 w := by
  change 75070526073676956143410+75557863725914323419136*w = 36658+82944*t at eq
  have e2 : 13+43*w+81*(926796618193542668437+932813132418695350853*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 78 := by
    clear * - e2
    generalize 926796618193542668437+932813132418695350853*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 78+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 71959200143409941440+73786976294838206464*s := by
    have e3 : 36658+82944*t = 36658+82944*(71959200143409941440+73786976294838206464*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (10610815816346656325041810+10880332376531662572355584*s) := by
    rw [show 10610815816346656325041810+10880332376531662572355584*s = 65170+147456*(71959200143409941440+73786976294838206464*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 8 g mem with sel | bad
  swap
  · exact (drop (A:=10610815816346656325041810) (B:=10880332376531662572355584) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (10610815816346656325041810+10880332376531662572355584*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (76005389422+2304*s+297538935552*(3037648679556914063774+3114805482326353341717*s)) % 297538935552 = (85179007*492454744210) % 297538935552 := by
      rw [show 76005389422+2304*s+297538935552*(3037648679556914063774+3114805482326353341717*s) = 85179007*(10610815816346656325041810+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (85179007*492454744210) % 297538935552 = 240651312238 by norm_num] at h2
    have hs : s % 129140163 = 71460904 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 8 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 8 0).seed+(Row314ExceptionalBatchTernary.book 8 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 8 0 = (5788333302,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (10610815816346656325041810+10880332376531662572355584*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (14398742696+1152*s+16529940864*(4311894070121045313026+4421416926588954006973*s)) % 16529940864 = (6717236*21625767442) % 16529940864 := by
      rw [show 14398742696+1152*s+16529940864*(4311894070121045313026+4421416926588954006973*s) = 6717236*(10610815816346656325041810+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (6717236*21625767442) % 16529940864 = 15327085352 by norm_num] at h2
    have hs : s % 14348907 = 805853 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 8 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 8 1).seed+(Row314ExceptionalBatchTernary.book 8 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 8 1 = (65274171,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (10610815816346656325041810+10880332376531662572355584*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (7199371348+576*s+8264970432*(4311894070121045313026+4421416926588954006973*s)) % 8264970432 = (3358618*15176431954) % 8264970432 := by
      rw [show 7199371348+576*s+8264970432*(4311894070121045313026+4421416926588954006973*s) = 3358618*(10610815816346656325041810+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (3358618*15176431954) % 8264970432 = 4443633556 by norm_num] at h2
    have hs : s % 14348907 = 9564640 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 8 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 8 2).seed+(Row314ExceptionalBatchTernary.book 8 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 8 2 = (774735918,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (10610815816346656325041810+10880332376531662572355584*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (231588518+1152*s+5509980288*(3724904592006663434704+3819517814027571593527*s)) % 5509980288 = (1934267*6230707858) % 5509980288 := by
      rw [show 231588518+1152*s+5509980288*(3724904592006663434704+3819517814027571593527*s) = 1934267*(10610815816346656325041810+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (1934267*6230707858) % 5509980288 = 4951954598 by norm_num] at h2
    have hs : s % 4782969 = 4097540 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 8 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 8 3).seed+(Row314ExceptionalBatchTernary.book 8 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 8 3 = (331900818,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (10610815816346656325041810+10880332376531662572355584*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (2029525988+73728*s+13060694016*(117380583979634486152+120362071150296801485*s)) % 13060694016 = (144482*14031830674) % 13060694016 := by
      rw [show 2029525988+73728*s+13060694016*(117380583979634486152+120362071150296801485*s) = 144482*(10610815816346656325041810+10880332376531662572355584*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (144482*14031830674) % 13060694016 = 730807268 by norm_num] at h2
    have hs : s % 177147 = 159532 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 8 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 8 4).seed+(Row314ExceptionalBatchTernary.book 8 4).period*(s/177147)
    rw [hseed,hper,show seedTable 8 4 = (12922170,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_9 {w t : ℕ} (eq : D 9 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 9 w := by
  change 1201128417178831373590322+1208925819614629174706176*w = 36658+82944*t at eq
  have e2 : 71+40*w+81*(14828745891096683624571+14925010118699125613656*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 50 := by
    clear * - e2
    generalize 14828745891096683624571+14925010118699125613656*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 50+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 743241456861379847956+1180591620717411303424*s := by
    have e3 : 36658+82944*t = 36658+82944*(743241456861379847956+1180591620717411303424*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (109595412262951626860265106+174085318024506601157689344*s) := by
    rw [show 109595412262951626860265106+174085318024506601157689344*s = 65170+147456*(743241456861379847956+1180591620717411303424*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 9 g mem with sel | bad
  swap
  · exact (drop (A:=109595412262951626860265106) (B:=174085318024506601157689344) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (109595412262951626860265106+174085318024506601157689344*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (194230348060+2304*s+297538935552*(34663549898678147208745+55060836793892450692373*s)) % 297538935552 = (94107550*492454744210) % 297538935552 := by
      rw [show 194230348060+2304*s+297538935552*(34663549898678147208745+55060836793892450692373*s) = 94107550*(109595412262951626860265106+174085318024506601157689344*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (94107550*492454744210) % 297538935552 = 259422322972 by norm_num] at h2
    have hs : s % 129140163 = 28295128 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 9 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 9 0).seed+(Row314ExceptionalBatchTernary.book 9 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 9 0 = (2291905418,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (109595412262951626860265106+174085318024506601157689344*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (2670668156+1152*s+16529940864*(26567229653333463263437+42200348789546115716541*s)) % 16529940864 = (4007054*21625767442) % 16529940864 := by
      rw [show 2670668156+1152*s+16529940864*(26567229653333463263437+42200348789546115716541*s) = 4007054*(109595412262951626860265106+174085318024506601157689344*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4007054*21625767442) % 16529940864 = 14682672380 by norm_num] at h2
    have hs : s % 14348907 = 10427087 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 9 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 9 1).seed+(Row314ExceptionalBatchTernary.book 9 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 9 1 = (844594097,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (109595412262951626860265106+174085318024506601157689344*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (1335334078+576*s+8264970432*(26567229653333463263437+42200348789546115716541*s)) % 8264970432 = (2003527*15176431954) % 8264970432 := by
      rw [show 1335334078+576*s+8264970432*(26567229653333463263437+42200348789546115716541*s) = 2003527*(109595412262951626860265106+174085318024506601157689344*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (2003527*15176431954) % 8264970432 = 3007606654 by norm_num] at h2
    have hs : s % 14348907 = 2903251 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 9 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 9 2).seed+(Row314ExceptionalBatchTernary.book 9 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 9 2 = (235163381,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (109595412262951626860265106+174085318024506601157689344*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (2670668156+1152*s+5509980288*(79701688960000389790311+126601046368638347149623*s)) % 5509980288 = (4007054*6230707858) % 5509980288 := by
      rw [show 2670668156+1152*s+5509980288*(79701688960000389790311+126601046368638347149623*s) = 4007054*(109595412262951626860265106+174085318024506601157689344*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (4007054*6230707858) % 5509980288 = 4244087036 by norm_num] at h2
    have hs : s % 4782969 = 1365815 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 9 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 9 3).seed+(Row314ExceptionalBatchTernary.book 9 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 9 3 = (110631065,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (109595412262951626860265106+174085318024506601157689344*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (623910710+73728*s+13060694016*(1004825763177244352467+1596101597047060930765*s)) % 13060694016 = (119747*14031830674) % 13060694016 := by
      rw [show 623910710+73728*s+13060694016*(1004825763177244352467+1596101597047060930765*s) = 119747*(109595412262951626860265106+174085318024506601157689344*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (119747*14031830674) % 13060694016 = 11342561078 by norm_num] at h2
    have hs : s % 177147 = 145381 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 9 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 9 4).seed+(Row314ExceptionalBatchTernary.book 9 4).period*(s/177147)
    rw [hseed,hper,show seedTable 9 4 = (11775911,14348907) from rfl]
    dsimp only
    clear * - hs
    omega

theorem tower_row_10 {w t : ℕ} (eq : D 10 w = 36658+82944*t)
    (foot : Row314FootRank.Foot (65170+147456*t)) : ReceiptClass 10 w := by
  change 146622121237650314034+147573952589676412928*w = 36658+82944*t at eq
  have e2 : 18+11*w+81*(1810149644909263136+1821900649255264357*w) = 36658+82944*t := by rw [← eq]; ring
  have hw : w % 81 = 32 := by
    clear * - e2
    generalize 1810149644909263136+1821900649255264357*w = X at e2
    omega
  obtain ⟨s,rfl⟩ : ∃ s, w = 32+81*s := ⟨w/81,by rw [← hw]; exact (Nat.mod_add_div w 81).symm⟩
  have ht : t = 58702119551833713+144115188075855872*s := by
    have e3 : 36658+82944*t = 36658+82944*(58702119551833713+144115188075855872*s) := by rw [← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e3)
  subst ht
  have foot' : Row314FootRank.Foot (8655979740635192049298+21250649172913403461632*s) := by
    rw [show 8655979740635192049298+21250649172913403461632*s = 65170+147456*(58702119551833713+144115188075855872*s) by ring]
    exact foot
  obtain ⟨g,mem,cong⟩ := foot_mem foot'
  rcases foot_check 10 g mem with sel | bad
  swap
  · exact (drop (A:=8655979740635192049298) (B:=21250649172913403461632) (by norm_num) cong bad).elim
  simp only [selectedGates,List.mem_cons,List.not_mem_nil,or_false] at sel
  rcases sel with rfl|rfl|rfl|rfl|rfl
  · change (8655979740635192049298+21250649172913403461632*s) % 297538935552 = 492454744210 % 297538935552 at cong
    have h2 : (127795752170+2304*s+297538935552*(2659486210961402287+6529105906293894421*s)) % 297538935552 = (91416653*492454744210) % 297538935552 := by
      rw [show 127795752170+2304*s+297538935552*(2659486210961402287+6529105906293894421*s) = 91416653*(8655979740635192049298+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (91416653*492454744210) % 297538935552 = 257314711274 by norm_num] at h2
    have hs : s % 129140163 = 56214826 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 10 0
    refine ⟨0,s/129140163,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 10 0).seed+(Row314ExceptionalBatchTernary.book 10 0).period*(s/129140163)
    rw [hseed,hper,show seedTable 10 0 = (4553400938,10460353203) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (8655979740635192049298+21250649172913403461632*s) % 16529940864 = 21625767442 % 16529940864 at cong
    have h2 : (7234042342+1152*s+16529940864*(5150697642065832285+12645092972371170749*s)) % 16529940864 = (9836059*21625767442) % 16529940864 := by
      rw [show 7234042342+1152*s+16529940864*(5150697642065832285+12645092972371170749*s) = 9836059*(8655979740635192049298+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (9836059*21625767442) % 16529940864 = 3809875558 by norm_num] at h2
    have hs : s % 14348907 = 11376540 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 10 1
    refine ⟨1,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 10 1).seed+(Row314ExceptionalBatchTernary.book 10 1).period*(s/14348907)
    rw [hseed,hper,show seedTable 10 1 = (921499772,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (8655979740635192049298+21250649172913403461632*s) % 8264970432 = 15176431954 % 8264970432 at cong
    have h2 : (72841142+576*s+8264970432*(12664568944700547606+31091837046080722365*s)) % 8264970432 = (12092483*15176431954) % 8264970432 := by
      rw [show 72841142+576*s+8264970432*(12664568944700547606+31091837046080722365*s) = 12092483*(8655979740635192049298+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (12092483*15176431954) % 8264970432 = 2761374710 by norm_num] at h2
    have hs : s % 14348907 = 4667593 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 10 2
    refine ⟨2,s/14348907,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 10 2).seed+(Row314ExceptionalBatchTernary.book 10 2).period*(s/14348907)
    rw [hseed,hper,show seedTable 10 2 = (378075065,1162261467) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (8655979740635192049298+21250649172913403461632*s) % 5509980288 = 6230707858 % 5509980288 at cong
    have h2 : (939655138+1152*s+5509980288*(424350320928066215+1041790769694409015*s)) % 5509980288 = (270121*6230707858) % 5509980288 := by
      rw [show 939655138+1152*s+5509980288*(424350320928066215+1041790769694409015*s) = 270121*(8655979740635192049298+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (270121*6230707858) % 5509980288 = 5028400354 by norm_num] at h2
    have hs : s % 4782969 = 3549258 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 10 3
    refine ⟨3,s/4782969,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 10 3).seed+(Row314ExceptionalBatchTernary.book 10 3).period*(s/4782969)
    rw [hseed,hper,show seedTable 10 3 = (287489930,387420489) from rfl]
    dsimp only
    clear * - hs
    omega
  · change (8655979740635192049298+21250649172913403461632*s) % 13060694016 = 14031830674 % 13060694016 at cong
    have h2 : (11281849114+73728*s+13060694016*(69247472002047401+170004295033004237*s)) % 13060694016 = (104485*14031830674) % 13060694016 := by
      rw [show 11281849114+73728*s+13060694016*(69247472002047401+170004295033004237*s) = 104485*(8655979740635192049298+21250649172913403461632*s) by ring,Nat.mul_mod,cong,← Nat.mul_mod]
    rw [Nat.add_mul_mod_self_left,show (104485*14031830674) % 13060694016 = 681900826 by norm_num] at h2
    have hs : s % 177147 = 33376 := by clear * - h2; omega
    obtain ⟨hseed,hper⟩ := receipt_data 10 4
    refine ⟨4,s/177147,?_⟩
    show _ = (Row314ExceptionalBatchTernary.book 10 4).seed+(Row314ExceptionalBatchTernary.book 10 4).period*(s/177147)
    rw [hseed,hper,show seedTable 10 4 = (2703488,14348907) from rfl]
    dsimp only
    clear * - hs
    omega


end CollatzConjecture.Row314ExceptionalFloorHull
