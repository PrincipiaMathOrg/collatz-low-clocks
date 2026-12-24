import Collatz.Community.Ledger.Row314Common13EvenFirstWalletsComplete
import Collatz.Community.Ledger.Row314Common34C13
import Collatz.Community.Ledger.Row314Common34C33
import Collatz.Community.Ledger.Row314Common34C34
import Collatz.Community.Ledger.Row314Common34C35
import Collatz.Community.Ledger.Row314Common34F23
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314Shared54Carry005
import Collatz.Community.Ledger.Row314Shared54Carry007
import Collatz.Community.Ledger.Row314Shared54Carry014
import Collatz.Community.Ledger.Row314Shared54Carry017
import Collatz.Community.Ledger.Row314Shared54Carry019
import Collatz.Community.Ledger.Row314Shared54Carry023
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor002
import Collatz.Community.Ledger.Row314Shared54Floor003
import Collatz.Community.Ledger.Row314Shared54Floor004
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Shared54Floor007

namespace CollatzConjecture.Row314Common13EvenFirstAllOriginal
open Row314Common13EvenFirstWallets (A B row entry active)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (issuer)
open Row314Common13Phases (modulus rawBuyer)
open Row314DirectAffineCoupons (Form cut val val_cut stock valid grant)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

abbrev Span (r m : ℕ) := ∀ k : ℕ, Witness (issuer (2*(r+m*k)))
abbrev Registered (chart : Form) (fee : ℕ) := ∀ k, stock (val chart k)=fee*val chart k

theorem buy {r m hs hd fee : ℕ} {chart : Form} {cross : Bool} (reg : Registered chart fee)
    (u v : ℕ) (ok : valid (cut (A,B) r m) (cut chart u v) hs hd fee cross=true) : Span r m := by
  intro k
  have price (j : ℕ) : stock (val (cut chart u v) j) ≤ fee*val (cut chart u v) j := by
    rw [val_cut]
    exact (reg _).le
  have funded := grant price ok k
  have addr : val (cut (A,B) r m) k=issuer (2*(r+m*k)) := by
    rw [val_cut]
    unfold val A B issuer
    ring
  rw [←addr]
  exact funded

private theorem wallet32 : Registered (11078111026,14495514624) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet20 k

private theorem wallet33 : Registered (363824434,603979776) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet36 k

private theorem wallet34 : Registered (1414434610,14495514624) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet22 k

private theorem wallet35 : Registered (6246272818,14495514624) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet37 k

private theorem wallet36 : Registered (63657547570,154618822656) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet29 k

private theorem wallet37 : Registered (454445362,603979776) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet0 k

private theorem wallet38 : Registered (456942477106,463856467968) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet64 k

private theorem wallet39 : Registered (152455474,603979776) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet93 k

private theorem wallet40 : Registered (198693347122,309237645312) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet50 k

private theorem wallet41 : Registered (825412402,1207959552) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet33 k

private theorem wallet42 : Registered (76687321906,77309411328) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet47 k

private theorem wallet43 : Registered (33142546738,38654705664) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet18 k

private theorem wallet44 : Registered (11485200178,19327352832) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 k

private theorem wallet45 : Registered (69384183346,154618822656) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet170 k

private theorem wallet46 : Registered (28010759986,38654705664) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet151 k

private theorem wallet47 : Registered (122253161266,154618822656) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet57 k

private theorem wallet48 : Registered (268571787058,309237645312) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet117 k

private theorem wallet49 : Registered (222758829874,309237645312) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet1 k

private theorem wallet50 : Registered (278866070578,309237645312) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet191 k

private theorem wallet51 : Registered (53090767666,1855425871872) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet149 k

private theorem wallet52 : Registered (1290041348914,1855425871872) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet148 k

private theorem wallet53 : Registered (1843185970,9663676416) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet26 k

private theorem wallet54 : Registered (1493970994,4831838208) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet9 k

private theorem wallet55 : Registered (29256033682,57982058496) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry421 k

private theorem wallet56 : Registered (16737844114,77309411328) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1110 k

private theorem wallet57 : Registered (67959305938,77309411328) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1122 k

private theorem wallet58 : Registered (22383350578,38654705664) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet186 k

private theorem wallet59 : Registered (71211150226,231928233984) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry1069 k

private theorem wallet60 : Registered (148520561554,231928233984) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry101 k

private theorem wallet61 : Registered (5539488300082,9895604649984) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.wallet739 k

private theorem wallet62 : Registered (6531993298,9663676416) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry11 k

private theorem wallet63 : Registered (7536119698,19327352832) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry143 k

private theorem wallet64 : Registered (33455322514,38654705664) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry399 k

private theorem wallet65 : Registered (2534644882,4831838208) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Common34Coupons.carry440 k

private theorem wallet66 : Registered (83484000658,86973087744) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry472 k

private theorem wallet67 : Registered (1011609298,2415919104) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry297 k

private theorem wallet68 : Registered (420628114,254803968) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry57 k

private theorem wallet69 : Registered (149900050,1358954496) (2^30) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry349 k

private theorem wallet70 : Registered (674009650,1207959552) (1) := by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet13 k

private theorem grant62 : Span (entry 62).first (entry 62).stride := by
  change Span 47108 177147
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet32 80371738129849916977934 302231454903657293676544 (by decide +kernel)

private theorem grant63 : Span (entry 63).first (entry 63).stride := by
  change Span 58610 177147
  exact buy (hs:=40) (hd:=105) (cross:=false) wallet32 49997681272588272549787 151115727451828646838272 (by decide +kernel)

private theorem grant67 : Span (entry 67).first (entry 67).stride := by
  change Span 117335 177147
  exact buy (hs:=40) (hd:=97) (cross:=false) wallet33 3127912542091425483314 4722366482869645213696 (by decide +kernel)

private theorem grant68 : Span (entry 68).first (entry 68).stride := by
  change Span 106157 177147
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet34 181115556431069014870116 302231454903657293676544 (by decide +kernel)

private theorem grant69 : Span (entry 69).first (entry 69).stride := by
  change Span 176708 177147
  exact buy (hs:=40) (hd:=105) (cross:=false) wallet34 150741499573807370441969 151115727451828646838272 (by decide +kernel)

private theorem grant70 : Span (entry 70).first (entry 70).stride := by
  change Span 117659 177147
  exact buy (hs:=40) (hd:=105) (cross:=false) wallet35 100369590423197821495878 151115727451828646838272 (by decide +kernel)

private theorem grant71 : Span (entry 71).first (entry 71).stride := by
  change Span 165206 177147
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet35 281859374732288112762297 302231454903657293676544 (by decide +kernel)

private theorem grant72 : Span (entry 72).first (entry 72).stride := by
  change Span 3449 177147
  exact buy (hs:=40) (hd:=105) (cross:=false) wallet36 91951282413912373821 4722366482869645213696 (by decide +kernel)

private theorem grant73 : Span (entry 73).first (entry 73).stride := by
  change Span 74324 177147
  exact buy (hs:=40) (hd:=111) (cross:=false) wallet36 126805102943580529998199 302231454903657293676544 (by decide +kernel)

private theorem grant74 : Span (entry 74).first (entry 74).stride := by
  change Span 86636 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet37 577385440391672610426 1180591620717411303424 (by decide +kernel)

private theorem grant77 : Span (entry 77).first (entry 77).stride := by
  change Span 23132 177147
  exact buy (hs:=40) (hd:=110) (cross:=false) wallet38 19733077420781712277650 151115727451828646838272 (by decide +kernel)

private theorem grant81 : Span (entry 81).first (entry 81).stride := by
  change Span 48080 177147
  exact buy (hs:=40) (hd:=97) (cross:=false) wallet39 1281719884179424268081 4722366482869645213696 (by decide +kernel)

private theorem grant82 : Span (entry 82).first (entry 82).stride := by
  change Span 138233 177147
  exact buy (hs:=40) (hd:=115) (cross:=false) wallet40 1886724748263726470295559 2417851639229258349412352 (by decide +kernel)

private theorem grant83 : Span (entry 83).first (entry 83).stride := by
  change Span 164153 177147
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet40 273498872789569114812 295147905179352825856 (by decide +kernel)

private theorem grant86 : Span (entry 86).first (entry 86).stride := by
  change Span 51806 177147
  exact buy (hs:=40) (hd:=103) (cross:=false) wallet41 44193510670871945922254 151115727451828646838272 (by decide +kernel)

private theorem grant87 : Span (entry 87).first (entry 87).stride := by
  change Span 153542 177147
  exact buy (hs:=40) (hd:=104) (cross:=false) wallet42 4093115019385769978294 4722366482869645213696 (by decide +kernel)

private theorem grant88 : Span (entry 88).first (entry 88).stride := by
  change Span 103565 177147
  exact buy (hs:=40) (hd:=104) (cross:=false) wallet43 5521666600334803699749 9444732965739290427392 (by decide +kernel)

private theorem grant89 : Span (entry 89).first (entry 89).stride := by
  change Span 110774 177147
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet44 47248161276206721680463 75557863725914323419136 (by decide +kernel)

private theorem grant90 : Span (entry 90).first (entry 90).stride := by
  change Span 175412 177147
  exact buy (hs:=40) (hd:=105) (cross:=false) wallet45 4676123227147454572578 4722366482869645213696 (by decide +kernel)

private theorem grant91 : Span (entry 91).first (entry 91).stride := by
  change Span 28964 177147
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet46 386063762401272200242 2361183241434822606848 (by decide +kernel)

private theorem grant92 : Span (entry 92).first (entry 92).stride := by
  change Span 130052 177147
  exact buy (hs:=40) (hd:=110) (cross:=false) wallet47 110941472590609702138955 151115727451828646838272 (by decide +kernel)

private theorem grant93 : Span (entry 93).first (entry 93).stride := by
  change Span 13574 177147
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet48 361862489710988574880 4722366482869645213696 (by decide +kernel)

private theorem grant94 : Span (entry 94).first (entry 94).stride := by
  change Span 101297 177147
  exact buy (hs:=40) (hd:=103) (cross:=false) wallet49 337546648716607097604 590295810358705651712 (by decide +kernel)

private theorem grant95 : Span (entry 95).first (entry 95).stride := by
  change Span 13250 177147
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet50 22076583192342633527 295147905179352825856 (by decide +kernel)

private theorem grant96 : Span (entry 96).first (entry 96).stride := by
  change Span 109397 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet51 711987830949833433 1152921504606846976 (by decide +kernel)

private theorem grant97 : Span (entry 97).first (entry 97).stride := by
  change Span 50348 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet52 327680662747551107 1152921504606846976 (by decide +kernel)

private theorem grant98 : Span (entry 98).first (entry 98).stride := by
  change Span 121304 177147
  exact buy (hs:=40) (hd:=90) (cross:=true) wallet32 3157927475929569681 4611686018427387904 (by decide +kernel)

private theorem grant99 : Span (entry 99).first (entry 99).stride := by
  change Span 3206 177147
  exact buy (hs:=40) (hd:=90) (cross:=true) wallet34 83470130311311079 4611686018427387904 (by decide +kernel)

private theorem grant100 : Span (entry 100).first (entry 100).stride := by
  change Span 62255 177147
  exact buy (hs:=40) (hd:=90) (cross:=true) wallet35 1620698803120440380 4611686018427387904 (by decide +kernel)

private theorem grant101 : Span (entry 101).first (entry 101).stride := by
  change Span 139610 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet53 116303662442031035176 147573952589676412928 (by decide +kernel)

private theorem grant103 : Span (entry 103).first (entry 103).stride := by
  change Span 99434 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet54 165669345474387172490 295147905179352825856 (by decide +kernel)

private theorem grant107 : Span (entry 107).first (entry 107).stride := by
  change Span 4097 177147
  exact buy (hs:=40) (hd:=94) (cross:=false) wallet55 426662498753614260 18446744073709551616 (by decide +kernel)

private theorem grant108 : Span (entry 108).first (entry 108).stride := by
  change Span 68978 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet56 7182877406408552918 18446744073709551616 (by decide +kernel)

private theorem grant109 : Span (entry 109).first (entry 109).stride := by
  change Span 79184 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet57 8245652785140790459 18446744073709551616 (by decide +kernel)

private theorem grant112 : Span (entry 112).first (entry 112).stride := by
  change Span 103484 177147
  exact buy (hs:=40) (hd:=107) (cross:=false) wallet40 5517348021018050480535 9444732965739290427392 (by decide +kernel)

private theorem grant116 : Span (entry 116).first (entry 116).stride := by
  change Span 124463 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet32 103685313500892722776 147573952589676412928 (by decide +kernel)

private theorem grant117 : Span (entry 117).first (entry 117).stride := by
  change Span 52049 177147
  exact buy (hs:=40) (hd:=108) (cross:=false) wallet58 44400802478076100444666 151115727451828646838272 (by decide +kernel)

private theorem grant121 : Span (entry 121).first (entry 121).stride := by
  change Span 139691 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet59 14546392530481913028 18446744073709551616 (by decide +kernel)

private theorem grant122 : Span (entry 122).first (entry 122).stride := by
  change Span 21593 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet60 2248563148008878617 18446744073709551616 (by decide +kernel)

private theorem grant123 : Span (entry 123).first (entry 123).stride := by
  change Span 6365 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet35 5302678441108447491 147573952589676412928 (by decide +kernel)

private theorem grant129 : Span (entry 129).first (entry 129).stride := by
  change Span 65414 177147
  exact buy (hs:=40) (hd:=95) (cross:=false) wallet34 54493995971000585134 147573952589676412928 (by decide +kernel)

private theorem grant130 : Span (entry 130).first (entry 130).stride := by
  change Span 12035 177147
  exact buy (hs:=40) (hd:=109) (cross:=false) wallet61 80208996550458248079 1180591620717411303424 (by decide +kernel)

private theorem grant131 : Span (entry 131).first (entry 131).stride := by
  change Span 58853 177147
  exact buy (hs:=40) (hd:=94) (cross:=false) wallet62 12257073505808698015 36893488147419103232 (by decide +kernel)

private theorem grant132 : Span (entry 132).first (entry 132).stride := by
  change Span 1262 177147
  exact buy (hs:=40) (hd:=96) (cross:=false) wallet63 525788463089748662 73786976294838206464 (by decide +kernel)

private theorem grant133 : Span (entry 133).first (entry 133).stride := by
  change Span 88013 177147
  exact buy (hs:=40) (hd:=94) (cross:=false) wallet64 4582518917498228134 9223372036854775808 (by decide +kernel)

private theorem grant134 : Span (entry 134).first (entry 134).stride := by
  change Span 63146 177147
  exact buy (hs:=40) (hd:=101) (cross:=false) wallet65 3366695521274947310509 9444732965739290427392 (by decide +kernel)

private theorem grant135 : Span (entry 135).first (entry 135).stride := by
  change Span 61040 177147
  exact buy (hs:=40) (hd:=94) (cross:=false) wallet66 12712548668122514104 36893488147419103232 (by decide +kernel)

private theorem grant136 : Span (entry 136).first (entry 136).stride := by
  change Span 12926 177147
  exact buy (hs:=40) (hd:=93) (cross:=false) wallet67 5384190194437120281 73786976294838206464 (by decide +kernel)

private theorem grant137 : Span (entry 137).first (entry 137).stride := by
  change Span 67034 177147
  exact buy (hs:=40) (hd:=93) (cross:=false) wallet68 7147974656958203665840 18889465931478580854784 (by decide +kernel)

private theorem grant138 : Span (entry 138).first (entry 138).stride := by
  change Span 101864 177147
  exact buy (hs:=40) (hd:=92) (cross:=false) wallet69 339436027167686631012 590295810358705651712 (by decide +kernel)

private theorem grant219 : Span (entry 219).first (entry 219).stride := by
  change Span 295859 531441
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet32 10515982598871297413802 18889465931478580854784 (by decide +kernel)

private theorem grant220 : Span (entry 220).first (entry 220).stride := by
  change Span 483698 531441
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet32 275080099561148389170448 302231454903657293676544 (by decide +kernel)

private theorem grant221 : Span (entry 221).first (entry 221).stride := by
  change Span 495524 531441
  exact buy (hs:=40) (hd:=108) (cross:=false) wallet32 1127222268335088276923672 1208925819614629174706176 (by decide +kernel)

private theorem grant222 : Span (entry 222).first (entry 222).stride := by
  change Span 290999 531441
  exact buy (hs:=40) (hd:=109) (cross:=false) wallet32 1323934646553749586576213 2417851639229258349412352 (by decide +kernel)

private theorem grant227 : Span (entry 227).first (entry 227).stride := by
  change Span 33986 531441
  exact buy (hs:=40) (hd:=103) (cross:=false) wallet33 19328074317267076185816 302231454903657293676544 (by decide +kernel)

private theorem grant228 : Span (entry 228).first (entry 228).stride := by
  change Span 78536 531441
  exact buy (hs:=40) (hd:=88) (cross:=false) wallet33 1363029163886086901 9223372036854775808 (by decide +kernel)

private theorem grant229 : Span (entry 229).first (entry 229).stride := by
  change Span 521201 531441
  exact buy (hs:=40) (hd:=101) (cross:=false) wallet33 74102030820038405285762 75557863725914323419136 (by decide +kernel)

private theorem grant230 : Span (entry 230).first (entry 230).stride := by
  change Span 473006 531441
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet34 16812471242697491032064 18889465931478580854784 (by decide +kernel)

private theorem grant231 : Span (entry 231).first (entry 231).stride := by
  change Span 129404 531441
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet34 73592462958710193386086 302231454903657293676544 (by decide +kernel)

private theorem grant232 : Span (entry 232).first (entry 232).stride := by
  change Span 141230 531441
  exact buy (hs:=40) (hd:=108) (cross:=false) wallet34 321271721925335493786222 1208925819614629174706176 (by decide +kernel)

private theorem grant233 : Span (entry 233).first (entry 233).stride := by
  change Span 113852 531441
  exact buy (hs:=40) (hd:=109) (cross:=false) wallet34 517984100143996803438763 2417851639229258349412352 (by decide +kernel)

private theorem grant234 : Span (entry 234).first (entry 234).stride := by
  change Span 468146 531441
  exact buy (hs:=40) (hd:=109) (cross:=false) wallet35 2129885192963502369713664 2417851639229258349412352 (by decide +kernel)

private theorem grant235 : Span (entry 235).first (entry 235).stride := by
  change Span 118712 531441
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet35 4219493955045103795541 18889465931478580854784 (by decide +kernel)

private theorem grant236 : Span (entry 236).first (entry 236).stride := by
  change Span 306551 531441
  exact buy (hs:=40) (hd:=106) (cross:=false) wallet35 174336281259929291278267 302231454903657293676544 (by decide +kernel)

private theorem grant237 : Span (entry 237).first (entry 237).stride := by
  change Span 128594 531441
  exact buy (hs:=40) (hd:=101) (cross:=false) wallet70 9141476812282064583705 37778931862957161709568 (by decide +kernel)

private theorem grant238 : Span (entry 238).first (entry 238).stride := by
  change Span 481997 531441
  exact buy (hs:=40) (hd:=94) (cross:=false) wallet70 267688220502144207095 295147905179352825856 (by decide +kernel)

private theorem grant239 : Span (entry 239).first (entry 239).stride := by
  change Span 41519 531441
  exact buy (hs:=40) (hd:=98) (cross:=false) wallet70 368939140616972963265 4722366482869645213696 (by decide +kernel)

private theorem grant240 : Span (entry 240).first (entry 240).stride := by
  change Span 484670 531441
  exact buy (hs:=40) (hd:=101) (cross:=false) wallet36 269172732142278126201 295147905179352825856 (by decide +kernel)

private theorem grant241 : Span (entry 241).first (entry 241).stride := by
  change Span 505730 531441
  exact buy (hs:=40) (hd:=109) (cross:=false) wallet36 71902434421372098964621 75557863725914323419136 (by decide +kernel)

private theorem grant242 : Span (entry 242).first (entry 242).stride := by
  change Span 403670 531441
  exact buy (hs:=40) (hd:=103) (cross:=false) wallet37 229568031668325129583118 302231454903657293676544 (by decide +kernel)

private theorem grant243 : Span (entry 243).first (entry 243).stride := by
  change Span 262163 531441
  exact buy (hs:=40) (hd:=89) (cross:=false) wallet37 9099899025089587842 18446744073709551616 (by decide +kernel)

private theorem grant244 : Span (entry 244).first (entry 244).stride := by
  change Span 291404 531441
  exact buy (hs:=40) (hd:=102) (cross:=false) wallet37 82861077524722768340151 151115727451828646838272 (by decide +kernel)

private theorem grant245 : Span (entry 245).first (entry 245).stride := by
  change Span 52778 531441
  exact buy (hs:=40) (hd:=107) (cross:=false) wallet37 480241897596678016127718 4835703278458516698824704 (by decide +kernel)

private theorem grant246 : Span (entry 246).first (entry 246).stride := by
  change Span 98138 531441
  exact buy (hs:=40) (hd:=107) (cross:=false) wallet37 892982918163172354085626 4835703278458516698824704 (by decide +kernel)

private theorem grant247 : Span (entry 247).first (entry 247).stride := by
  change Span 315461 531441
  exact buy (hs:=40) (hd:=104) (cross:=false) wallet37 358806828649839470318952 604462909807314587353088 (by decide +kernel)

private theorem grant252 : Span (entry 252).first (entry 252).stride := by
  change Span 446438 531441
  exact buy (hs:=40) (hd:=99) (cross:=false) wallet58 247939717168241465051 295147905179352825856 (by decide +kernel)

private theorem grant253 : Span (entry 253).first (entry 253).stride := by
  change Span 169337 531441
  exact buy (hs:=40) (hd:=92) (cross:=true) wallet58 734729248497592586 2305843009213693952 (by decide +kernel)

private theorem grant254 : Span (entry 254).first (entry 254).stride := by
  change Span 389414 531441
  exact buy (hs:=40) (hd:=112) (cross:=false) wallet58 1771684950114723354985908 2417851639229258349412352 (by decide +kernel)

private theorem grant255 : Span (entry 255).first (entry 255).stride := by
  change Span 139529 531441
  exact buy (hs:=40) (hd:=101) (cross:=false) wallet38 77490789760137844083 295147905179352825856 (by decide +kernel)

private def extras : List {i : Fin 256 // Span (entry i).first (entry i).stride} := [
  ⟨62,grant62⟩,
  ⟨63,grant63⟩,
  ⟨67,grant67⟩,
  ⟨68,grant68⟩,
  ⟨69,grant69⟩,
  ⟨70,grant70⟩,
  ⟨71,grant71⟩,
  ⟨72,grant72⟩,
  ⟨73,grant73⟩,
  ⟨74,grant74⟩,
  ⟨77,grant77⟩,
  ⟨81,grant81⟩,
  ⟨82,grant82⟩,
  ⟨83,grant83⟩,
  ⟨86,grant86⟩,
  ⟨87,grant87⟩,
  ⟨88,grant88⟩,
  ⟨89,grant89⟩,
  ⟨90,grant90⟩,
  ⟨91,grant91⟩,
  ⟨92,grant92⟩,
  ⟨93,grant93⟩,
  ⟨94,grant94⟩,
  ⟨95,grant95⟩,
  ⟨96,grant96⟩,
  ⟨97,grant97⟩,
  ⟨98,grant98⟩,
  ⟨99,grant99⟩,
  ⟨100,grant100⟩,
  ⟨101,grant101⟩,
  ⟨103,grant103⟩,
  ⟨107,grant107⟩,
  ⟨108,grant108⟩,
  ⟨109,grant109⟩,
  ⟨112,grant112⟩,
  ⟨116,grant116⟩,
  ⟨117,grant117⟩,
  ⟨121,grant121⟩,
  ⟨122,grant122⟩,
  ⟨123,grant123⟩,
  ⟨129,grant129⟩,
  ⟨130,grant130⟩,
  ⟨131,grant131⟩,
  ⟨132,grant132⟩,
  ⟨133,grant133⟩,
  ⟨134,grant134⟩,
  ⟨135,grant135⟩,
  ⟨136,grant136⟩,
  ⟨137,grant137⟩,
  ⟨138,grant138⟩,
  ⟨219,grant219⟩,
  ⟨220,grant220⟩,
  ⟨221,grant221⟩,
  ⟨222,grant222⟩,
  ⟨227,grant227⟩,
  ⟨228,grant228⟩,
  ⟨229,grant229⟩,
  ⟨230,grant230⟩,
  ⟨231,grant231⟩,
  ⟨232,grant232⟩,
  ⟨233,grant233⟩,
  ⟨234,grant234⟩,
  ⟨235,grant235⟩,
  ⟨236,grant236⟩,
  ⟨237,grant237⟩,
  ⟨238,grant238⟩,
  ⟨239,grant239⟩,
  ⟨240,grant240⟩,
  ⟨241,grant241⟩,
  ⟨242,grant242⟩,
  ⟨243,grant243⟩,
  ⟨244,grant244⟩,
  ⟨245,grant245⟩,
  ⟨246,grant246⟩,
  ⟨247,grant247⟩,
  ⟨252,grant252⟩,
  ⟨253,grant253⟩,
  ⟨254,grant254⟩,
  ⟨255,grant255⟩]

private theorem complete_index : ∀ i : Fin 256, i ∈ active ∨ i ∈ extras.map Subtype.val := by
  decide +kernel

theorem original (i : Fin 256) (n : ℕ)
    (on : n%modulus=row.first → ∃ k, n/modulus=(entry i).first+(entry i).stride*k)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row n)) :
    ThreeLowPairRank.Q P (rawBuyer row n) := by
  rcases complete_index i with legacy | fresh
  · exact Row314Common13EvenFirstWallets.raw_of_mem i legacy n on inv earlier
  · obtain ⟨record,_,eqn⟩ := List.mem_map.mp fresh
    subst i
    apply Row314Common13Phases.raw row (by decide +kernel) n _ inv earlier
    intro issued
    obtain ⟨k,eqn⟩ := on issued
    rw [eqn]
    simpa only [row,Nat.zero_add] using record.property k

#print axioms original
end CollatzConjecture.Row314Common13EvenFirstAllOriginal
