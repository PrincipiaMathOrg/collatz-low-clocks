import Collatz.Community.Ledger.Row314Ray29ReflectedClock
import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314Ray29TwoOccupiedBits
open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29 state event)

private def nextState (s : Nat × Nat) : Nat × Nat :=
  if shortcut s.2=1 then (s.1+1,ray29 (s.1+1)) else (s.1,shortcut s.2)

private def runSteps : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | h+1, s => runSteps h (nextState s)

private theorem extend (a h : Nat) {s u : Nat × Nat}
    (old : state ray29 a=s) (cert : runSteps h s=u) : state ray29 (a+h)=u := by
  induction h generalizing a s with
  | zero => exact old.trans cert
  | succ h ih =>
    have next : state ray29 (a+1)=nextState s := by
      change nextState (state ray29 a)=nextState s
      rw [old]
    simpa only [show a+(h+1)=(a+1)+h by omega] using ih (a+1) next cert

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem cp0 : state ray29 0=(0,5004055690642) := rfl
private theorem cp3000 : state ray29 3000=(13,2101847423230) :=
  extend 0 3000 cp0 (by decide +kernel)
private theorem cp6000 : state ray29 6000=(26,395) :=
  extend 3000 3000 cp3000 (by decide +kernel)
private theorem cp9000 : state ray29 9000=(37,2308) :=
  extend 6000 3000 cp6000 (by decide +kernel)
private theorem cp12000 : state ray29 12000=(51,2120968286531) :=
  extend 9000 3000 cp9000 (by decide +kernel)
private theorem cp15000 : state ray29 15000=(64,467455) :=
  extend 12000 3000 cp12000 (by decide +kernel)
private theorem cp18000 : state ray29 18000=(77,5631448470434) :=
  extend 15000 3000 cp15000 (by decide +kernel)
private theorem cp21000 : state ray29 21000=(90,6606451) :=
  extend 18000 3000 cp18000 (by decide +kernel)
private theorem cp24000 : state ray29 24000=(102,1294148) :=
  extend 21000 3000 cp21000 (by decide +kernel)
private theorem cp27000 : state ray29 27000=(115,172) :=
  extend 24000 3000 cp24000 (by decide +kernel)
private theorem cp30000 : state ray29 30000=(128,4112) :=
  extend 27000 3000 cp27000 (by decide +kernel)
private theorem cp33000 : state ray29 33000=(140,90646958) :=
  extend 30000 3000 cp30000 (by decide +kernel)
private theorem cp36000 : state ray29 36000=(152,405476) :=
  extend 33000 3000 cp33000 (by decide +kernel)
private theorem cp39000 : state ray29 39000=(165,18138644490656) :=
  extend 36000 3000 cp36000 (by decide +kernel)
private theorem cp42000 : state ray29 42000=(176,236297675) :=
  extend 39000 3000 cp39000 (by decide +kernel)
private theorem cp45000 : state ray29 45000=(187,7911295783838) :=
  extend 42000 3000 cp42000 (by decide +kernel)
private theorem cp48000 : state ray29 48000=(199,46860457) :=
  extend 45000 3000 cp45000 (by decide +kernel)
private theorem cp51000 : state ray29 51000=(211,77322316235) :=
  extend 48000 3000 cp48000 (by decide +kernel)
private theorem cp54000 : state ray29 54000=(222,1290675347) :=
  extend 51000 3000 cp51000 (by decide +kernel)
private theorem cp57000 : state ray29 57000=(234,5738134) :=
  extend 54000 3000 cp54000 (by decide +kernel)
private theorem cp60000 : state ray29 60000=(246,895243) :=
  extend 57000 3000 cp57000 (by decide +kernel)
private theorem cp63000 : state ray29 63000=(259,293120855) :=
  extend 60000 3000 cp60000 (by decide +kernel)
private theorem cp66000 : state ray29 66000=(272,41271276710375) :=
  extend 63000 3000 cp63000 (by decide +kernel)
private theorem cp69000 : state ray29 69000=(284,1532) :=
  extend 66000 3000 cp66000 (by decide +kernel)
private theorem cp72000 : state ray29 72000=(297,104971) :=
  extend 69000 3000 cp69000 (by decide +kernel)
private theorem cp75000 : state ray29 75000=(309,4941300160259) :=
  extend 72000 3000 cp72000 (by decide +kernel)
private theorem cp78000 : state ray29 78000=(319,31) :=
  extend 75000 3000 cp75000 (by decide +kernel)
private theorem cp81000 : state ray29 81000=(330,101057) :=
  extend 78000 3000 cp78000 (by decide +kernel)
private theorem cp84000 : state ray29 84000=(342,381742) :=
  extend 81000 3000 cp81000 (by decide +kernel)
private theorem cp87000 : state ray29 87000=(354,45409533082) :=
  extend 84000 3000 cp84000 (by decide +kernel)
private theorem cp90000 : state ray29 90000=(366,504116) :=
  extend 87000 3000 cp87000 (by decide +kernel)
private theorem cp93000 : state ray29 93000=(377,1693916142340) :=
  extend 90000 3000 cp90000 (by decide +kernel)
private theorem cp96000 : state ray29 96000=(388,16583418362) :=
  extend 93000 3000 cp93000 (by decide +kernel)
private theorem cp99000 : state ray29 99000=(401,598394741137097) :=
  extend 96000 3000 cp96000 (by decide +kernel)
private theorem cp102000 : state ray29 102000=(415,15708889469866) :=
  extend 99000 3000 cp99000 (by decide +kernel)
private theorem cp105000 : state ray29 105000=(427,71746929046639) :=
  extend 102000 3000 cp102000 (by decide +kernel)
private theorem cp108000 : state ray29 108000=(438,479548186856) :=
  extend 105000 3000 cp105000 (by decide +kernel)
private theorem cp111000 : state ray29 111000=(448,609538) :=
  extend 108000 3000 cp108000 (by decide +kernel)
private theorem cp114000 : state ray29 114000=(459,411214026061732) :=
  extend 111000 3000 cp111000 (by decide +kernel)
private theorem cp117000 : state ray29 117000=(470,745969) :=
  extend 114000 3000 cp114000 (by decide +kernel)
private theorem cp120000 : state ray29 120000=(482,279769) :=
  extend 117000 3000 cp117000 (by decide +kernel)
private theorem cp123000 : state ray29 123000=(493,702519311) :=
  extend 120000 3000 cp120000 (by decide +kernel)
private theorem cp126000 : state ray29 126000=(505,1778701) :=
  extend 123000 3000 cp123000 (by decide +kernel)
private theorem cp129000 : state ray29 129000=(517,4671847) :=
  extend 126000 3000 cp126000 (by decide +kernel)
private theorem cp132000 : state ray29 132000=(529,566) :=
  extend 129000 3000 cp129000 (by decide +kernel)
private theorem cp135000 : state ray29 135000=(542,263) :=
  extend 132000 3000 cp132000 (by decide +kernel)
private theorem cp138000 : state ray29 138000=(553,127037) :=
  extend 135000 3000 cp135000 (by decide +kernel)
private theorem cp141000 : state ray29 141000=(565,49) :=
  extend 138000 3000 cp138000 (by decide +kernel)
private theorem cp144000 : state ray29 144000=(577,2898497) :=
  extend 141000 3000 cp141000 (by decide +kernel)
private theorem cp147000 : state ray29 147000=(589,34088744) :=
  extend 144000 3000 cp144000 (by decide +kernel)
private theorem cp150000 : state ray29 150000=(600,182699711) :=
  extend 147000 3000 cp147000 (by decide +kernel)
private theorem cp153000 : state ray29 153000=(611,16443825722563) :=
  extend 150000 3000 cp150000 (by decide +kernel)
private theorem cp156000 : state ray29 156000=(622,1151782253) :=
  extend 153000 3000 cp153000 (by decide +kernel)
private theorem cp159000 : state ray29 159000=(633,283) :=
  extend 156000 3000 cp156000 (by decide +kernel)
private theorem cp162000 : state ray29 162000=(645,13) :=
  extend 159000 3000 cp159000 (by decide +kernel)
private theorem cp165000 : state ray29 165000=(657,1015976) :=
  extend 162000 3000 cp162000 (by decide +kernel)
private theorem cp168000 : state ray29 168000=(668,2429) :=
  extend 165000 3000 cp165000 (by decide +kernel)
private theorem cp171000 : state ray29 171000=(679,1062011) :=
  extend 168000 3000 cp168000 (by decide +kernel)
private theorem cp174000 : state ray29 174000=(690,3077) :=
  extend 171000 3000 cp171000 (by decide +kernel)
private theorem cp177000 : state ray29 177000=(702,3169084) :=
  extend 174000 3000 cp174000 (by decide +kernel)
private theorem cp180000 : state ray29 180000=(713,853469496173) :=
  extend 177000 3000 cp177000 (by decide +kernel)
private theorem cp183000 : state ray29 183000=(725,121621893118543) :=
  extend 180000 3000 cp180000 (by decide +kernel)
private theorem cp186000 : state ray29 186000=(736,206) :=
  extend 183000 3000 cp183000 (by decide +kernel)
private theorem cp189000 : state ray29 189000=(747,490) :=
  extend 186000 3000 cp186000 (by decide +kernel)
private theorem cp192000 : state ray29 192000=(759,234130961) :=
  extend 189000 3000 cp189000 (by decide +kernel)
private theorem cp195000 : state ray29 195000=(771,1291748552376995) :=
  extend 192000 3000 cp192000 (by decide +kernel)
private theorem cp198000 : state ray29 198000=(781,2480800) :=
  extend 195000 3000 cp195000 (by decide +kernel)
private theorem cp201000 : state ray29 201000=(792,1015572050) :=
  extend 198000 3000 cp198000 (by decide +kernel)
private theorem cp204000 : state ray29 204000=(804,182244651939236) :=
  extend 201000 3000 cp201000 (by decide +kernel)
private theorem cp207000 : state ray29 207000=(815,7117) :=
  extend 204000 3000 cp204000 (by decide +kernel)
private theorem cp210000 : state ray29 210000=(827,742205528783) :=
  extend 207000 3000 cp207000 (by decide +kernel)
private theorem cp213000 : state ray29 213000=(837,55382) :=
  extend 210000 3000 cp210000 (by decide +kernel)
private theorem cp216000 : state ray29 216000=(848,5422) :=
  extend 213000 3000 cp213000 (by decide +kernel)
private theorem cp219000 : state ray29 219000=(859,153825646129733) :=
  extend 216000 3000 cp216000 (by decide +kernel)
private theorem cp222000 : state ray29 222000=(871,3169110504122) :=
  extend 219000 3000 cp219000 (by decide +kernel)
private theorem cp225000 : state ray29 225000=(881,35249661314) :=
  extend 222000 3000 cp222000 (by decide +kernel)
private theorem cp228000 : state ray29 228000=(892,2552242) :=
  extend 225000 3000 cp225000 (by decide +kernel)
private theorem cp231000 : state ray29 231000=(904,34964) :=
  extend 228000 3000 cp228000 (by decide +kernel)
private theorem cp234000 : state ray29 234000=(916,862962206239100) :=
  extend 231000 3000 cp231000 (by decide +kernel)
private theorem cp237000 : state ray29 237000=(929,233646728959703) :=
  extend 234000 3000 cp234000 (by decide +kernel)
private theorem cp240000 : state ray29 240000=(939,203348414) :=
  extend 237000 3000 cp237000 (by decide +kernel)
private theorem cp243000 : state ray29 243000=(951,41852) :=
  extend 240000 3000 cp240000 (by decide +kernel)
private theorem cp246000 : state ray29 246000=(963,426191901854) :=
  extend 243000 3000 cp243000 (by decide +kernel)
private theorem cp249000 : state ray29 249000=(974,1269782) :=
  extend 246000 3000 cp246000 (by decide +kernel)
private theorem at_250629 : state ray29 250629=(980,2) :=
  extend 249000 1629 cp249000 (by decide +kernel)

open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29 state event)
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem cp253629 : state ray29 253629=(994,115704937896590) :=
  extend 250629 3000 at_250629 (by decide +kernel)
private theorem cp256629 : state ray29 256629=(1006,2881571399435627) :=
  extend 253629 3000 cp253629 (by decide +kernel)
private theorem cp259629 : state ray29 259629=(1017,3620151830) :=
  extend 256629 3000 cp256629 (by decide +kernel)
private theorem cp262629 : state ray29 262629=(1028,236891518481) :=
  extend 259629 3000 cp259629 (by decide +kernel)
private theorem cp265629 : state ray29 265629=(1039,35184611) :=
  extend 262629 3000 cp262629 (by decide +kernel)
private theorem cp268629 : state ray29 268629=(1052,33630500605) :=
  extend 265629 3000 cp265629 (by decide +kernel)
private theorem cp271629 : state ray29 271629=(1063,4) :=
  extend 268629 3000 cp268629 (by decide +kernel)
private theorem cp274629 : state ray29 274629=(1076,1372) :=
  extend 271629 3000 cp271629 (by decide +kernel)
private theorem cp277629 : state ray29 277629=(1088,6800545) :=
  extend 274629 3000 cp274629 (by decide +kernel)
private theorem cp280629 : state ray29 280629=(1099,2949785) :=
  extend 277629 3000 cp277629 (by decide +kernel)
private theorem cp283629 : state ray29 283629=(1111,56885933033) :=
  extend 280629 3000 cp280629 (by decide +kernel)
private theorem cp286629 : state ray29 286629=(1121,5362799150249) :=
  extend 283629 3000 cp283629 (by decide +kernel)
private theorem cp289629 : state ray29 289629=(1134,3901520529134977) :=
  extend 286629 3000 cp286629 (by decide +kernel)
private theorem cp292629 : state ray29 292629=(1144,32242402) :=
  extend 289629 3000 cp289629 (by decide +kernel)
private theorem cp295629 : state ray29 295629=(1155,24280704701) :=
  extend 292629 3000 cp292629 (by decide +kernel)
private theorem cp298629 : state ray29 298629=(1166,2622552763493) :=
  extend 295629 3000 cp295629 (by decide +kernel)
private theorem cp301629 : state ray29 301629=(1176,1367) :=
  extend 298629 3000 cp298629 (by decide +kernel)
private theorem cp304629 : state ray29 304629=(1188,137) :=
  extend 301629 3000 cp301629 (by decide +kernel)
private theorem cp307629 : state ray29 307629=(1200,425197317608) :=
  extend 304629 3000 cp304629 (by decide +kernel)
private theorem cp310629 : state ray29 310629=(1210,4) :=
  extend 307629 3000 cp307629 (by decide +kernel)
private theorem cp313629 : state ray29 313629=(1222,1354595566) :=
  extend 310629 3000 cp310629 (by decide +kernel)
private theorem cp316629 : state ray29 316629=(1236,6228414072053) :=
  extend 313629 3000 cp313629 (by decide +kernel)
private theorem cp319629 : state ray29 319629=(1247,49091949491) :=
  extend 316629 3000 cp316629 (by decide +kernel)
private theorem cp322629 : state ray29 322629=(1258,60639140) :=
  extend 319629 3000 cp319629 (by decide +kernel)
private theorem cp325629 : state ray29 325629=(1269,4027589) :=
  extend 322629 3000 cp322629 (by decide +kernel)
private theorem cp328629 : state ray29 328629=(1280,89884849) :=
  extend 325629 3000 cp325629 (by decide +kernel)
private theorem cp331629 : state ray29 331629=(1292,214776365858) :=
  extend 328629 3000 cp328629 (by decide +kernel)
private theorem cp334629 : state ray29 334629=(1304,234943699) :=
  extend 331629 3000 cp331629 (by decide +kernel)
private theorem cp337629 : state ray29 337629=(1315,1431208859284079) :=
  extend 334629 3000 cp334629 (by decide +kernel)
private theorem cp340629 : state ray29 340629=(1327,9423932408) :=
  extend 337629 3000 cp337629 (by decide +kernel)
private theorem cp343629 : state ray29 343629=(1338,2882962596871) :=
  extend 340629 3000 cp340629 (by decide +kernel)
private theorem cp346629 : state ray29 346629=(1349,362101300869572) :=
  extend 343629 3000 cp343629 (by decide +kernel)
private theorem cp349629 : state ray29 349629=(1360,50988322) :=
  extend 346629 3000 cp346629 (by decide +kernel)
private theorem cp352629 : state ray29 352629=(1372,1063006384972393) :=
  extend 349629 3000 cp349629 (by decide +kernel)
private theorem cp355629 : state ray29 355629=(1383,510939877) :=
  extend 352629 3000 cp352629 (by decide +kernel)
private theorem cp358629 : state ray29 358629=(1395,132835) :=
  extend 355629 3000 cp355629 (by decide +kernel)
private theorem cp361629 : state ray29 361629=(1407,1618598221457) :=
  extend 358629 3000 cp358629 (by decide +kernel)
private theorem cp364629 : state ray29 364629=(1418,8) :=
  extend 361629 3000 cp361629 (by decide +kernel)
private theorem cp367629 : state ray29 367629=(1429,29389853) :=
  extend 364629 3000 cp364629 (by decide +kernel)
private theorem cp370629 : state ray29 370629=(1441,3617750506783733) :=
  extend 367629 3000 cp367629 (by decide +kernel)
private theorem cp373629 : state ray29 373629=(1452,7838390182) :=
  extend 370629 3000 cp370629 (by decide +kernel)
private theorem cp376629 : state ray29 376629=(1464,46938982) :=
  extend 373629 3000 cp373629 (by decide +kernel)
private theorem cp379629 : state ray29 379629=(1474,2886772) :=
  extend 376629 3000 cp376629 (by decide +kernel)
private theorem cp382629 : state ray29 382629=(1485,5592130874746352) :=
  extend 379629 3000 cp379629 (by decide +kernel)
private theorem cp385629 : state ray29 385629=(1495,17913661567) :=
  extend 382629 3000 cp382629 (by decide +kernel)
private theorem cp388629 : state ray29 388629=(1507,1681446942824215) :=
  extend 385629 3000 cp385629 (by decide +kernel)
private theorem cp391629 : state ray29 391629=(1518,1205773532720387) :=
  extend 388629 3000 cp388629 (by decide +kernel)
private theorem cp394629 : state ray29 394629=(1530,730000217539262) :=
  extend 391629 3000 cp391629 (by decide +kernel)
private theorem cp397629 : state ray29 397629=(1539,2308) :=
  extend 394629 3000 cp394629 (by decide +kernel)
private theorem cp400629 : state ray29 400629=(1550,5330644253886676) :=
  extend 397629 3000 cp397629 (by decide +kernel)
private theorem cp403629 : state ray29 403629=(1562,194295029540) :=
  extend 400629 3000 cp400629 (by decide +kernel)
private theorem cp406629 : state ray29 406629=(1572,1381094) :=
  extend 403629 3000 cp403629 (by decide +kernel)
private theorem cp409629 : state ray29 409629=(1583,1766149897082647) :=
  extend 406629 3000 cp406629 (by decide +kernel)
private theorem cp412629 : state ray29 412629=(1594,939952258390) :=
  extend 409629 3000 cp409629 (by decide +kernel)
private theorem cp415629 : state ray29 415629=(1605,6043508459939312) :=
  extend 412629 3000 cp412629 (by decide +kernel)
private theorem cp418629 : state ray29 418629=(1616,1367) :=
  extend 415629 3000 cp415629 (by decide +kernel)
private theorem cp421629 : state ray29 421629=(1629,17585579432) :=
  extend 418629 3000 cp418629 (by decide +kernel)
private theorem cp424629 : state ray29 424629=(1640,52220645139881) :=
  extend 421629 3000 cp421629 (by decide +kernel)
private theorem cp427629 : state ray29 427629=(1651,92) :=
  extend 424629 3000 cp424629 (by decide +kernel)
private theorem cp430629 : state ray29 430629=(1662,3667) :=
  extend 427629 3000 cp427629 (by decide +kernel)
private theorem cp433629 : state ray29 433629=(1675,6306812051301872) :=
  extend 430629 3000 cp430629 (by decide +kernel)
private theorem cp436629 : state ray29 436629=(1686,629107831954) :=
  extend 433629 3000 cp433629 (by decide +kernel)
private theorem cp439629 : state ray29 439629=(1698,167217878924) :=
  extend 436629 3000 cp436629 (by decide +kernel)
private theorem cp442629 : state ray29 442629=(1709,187666) :=
  extend 439629 3000 cp439629 (by decide +kernel)
private theorem cp445629 : state ray29 445629=(1720,4024059497) :=
  extend 442629 3000 cp442629 (by decide +kernel)
private theorem cp448629 : state ray29 448629=(1731,921547568207) :=
  extend 445629 3000 cp445629 (by decide +kernel)
private theorem cp451629 : state ray29 451629=(1742,391753988) :=
  extend 448629 3000 cp448629 (by decide +kernel)
private theorem cp454629 : state ray29 454629=(1755,298019749903964) :=
  extend 451629 3000 cp451629 (by decide +kernel)
private theorem cp457629 : state ray29 457629=(1766,14297258612) :=
  extend 454629 3000 cp454629 (by decide +kernel)
private theorem cp460629 : state ray29 460629=(1779,40408615036169) :=
  extend 457629 3000 cp457629 (by decide +kernel)
private theorem cp463629 : state ray29 463629=(1791,3355790143) :=
  extend 460629 3000 cp460629 (by decide +kernel)
private theorem cp466629 : state ray29 466629=(1802,244244) :=
  extend 463629 3000 cp463629 (by decide +kernel)
private theorem cp469629 : state ray29 469629=(1813,348694888) :=
  extend 466629 3000 cp466629 (by decide +kernel)
private theorem cp472629 : state ray29 472629=(1824,91770529007029) :=
  extend 469629 3000 cp469629 (by decide +kernel)
private theorem cp475629 : state ray29 475629=(1834,6235) :=
  extend 472629 3000 cp472629 (by decide +kernel)
private theorem cp478629 : state ray29 478629=(1843,433) :=
  extend 475629 3000 cp475629 (by decide +kernel)
private theorem cp481629 : state ray29 481629=(1856,10088) :=
  extend 478629 3000 cp478629 (by decide +kernel)
private theorem cp484629 : state ray29 484629=(1868,3296) :=
  extend 481629 3000 cp481629 (by decide +kernel)
private theorem cp487629 : state ray29 487629=(1879,308) :=
  extend 484629 3000 cp484629 (by decide +kernel)
private theorem cp490629 : state ray29 490629=(1889,930201074) :=
  extend 487629 3000 cp487629 (by decide +kernel)
private theorem cp493629 : state ray29 493629=(1901,20) :=
  extend 490629 3000 cp490629 (by decide +kernel)
private theorem cp496629 : state ray29 496629=(1913,19011207444503) :=
  extend 493629 3000 cp493629 (by decide +kernel)
private theorem cp499629 : state ray29 499629=(1924,161) :=
  extend 496629 3000 cp496629 (by decide +kernel)
private theorem at_501116 : state ray29 501116=(1931,14036902853159) :=
  extend 499629 1487 cp499629 (by decide +kernel)

private theorem zero501117 : ¬ event ray29 501116 := by
  change shortcut (state ray29 501116).2 ≠ 1
  rw [at_501116]
  decide +kernel

open Function
open CoefficientForms (shortcut)
open CollatzSequentialRay (state event ray29)
open Row314Ray29ReflectedClock (atClock)


private theorem same_step (x : Nat) : shortcut x = shortcutStep x := by
  change (if x%2=0 then x/2 else (3*x+1)/2) = (if Even x then x/2 else (3*x+1)/2)
  simp only [Nat.even_iff]

private theorem at_hit {h x : Nat} (yes : atClock h x=true) : shortcutStep^[h] x=1 := by
  induction h generalizing x with
  | zero =>
    change (x == 1)=true at yes
    simpa using yes
  | succ h ih =>
    change ((x != 1) && atClock h (shortcut x))=true at yes
    simp only [Bool.and_eq_true] at yes
    rw [iterate_succ_apply, ←same_step]
    exact ih yes.2

private theorem size_floor (x h : ℕ) : x ≤ 2^h*shortcutStep^[h] x := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step (y : ℕ) : y ≤ 2 * shortcutStep y := by
      change y ≤ 2 * (if Even y then y/2 else (3*y+1)/2)
      simp only [Nat.even_iff]
      split <;> omega
    exact ih.trans (by simpa only [pow_succ,iterate_succ_apply',Nat.mul_assoc]
      using Nat.mul_le_mul_left (2^h) (step (shortcutStep^[h] x)))

private theorem chart (i : ℕ) : shortcutStep^[24] (ray29 i) = 1426592066453+3^25*i := by
  have addr : ray29 i=5004055690642+2^24*(177147*i) := by unfold ray29; norm_num; omega
  have a : shortcutStep^[24] 5004055690642=1426592066453 := by decide +kernel
  have b : shortcutSlope 24 5004055690642*177147=3^25 := by decide +kernel
  rw [addr,shortcutIterate_add_pow,a,←Nat.mul_assoc,b]

/-- The ordinary first clock of every lower buyer is at least 65. -/
theorem clock_floor {h i : Nat} (yes : atClock h (ray29 i)=true) : 65≤h := by
  have hit := at_hit yes
  have basic := size_floor (ray29 i) h
  rw [hit,Nat.mul_one] at basic
  have deep : 24 ≤ h := by
    by_contra! no
    have lim := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show h≤23 by omega)
    unfold ray29 at basic
    norm_num at lim
    omega
  have done : shortcutStep^[h-24] (1426592066453+3^25*i)=1 := by
    rw [←chart, ←iterate_add_apply, show h-24+24=h by omega]
    exact hit
  have endSize := size_floor (1426592066453+3^25*i) (h-24)
  rw [done,Nat.mul_one] at endSize
  by_contra! no
  have cap := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show h-24≤40 by omega)
  norm_num at cap
  omega

private theorem next_count (a : Nat) (ev : event ray29 a) :
    state ray29 (a+1)=((state ray29 a).1+1,ray29 ((state ray29 a).1+1)) := by
  exact ite_eq_left (show shortcut (state ray29 a).2=1 from ev)

private theorem monotone_idx : Monotone (fun a => (state ray29 a).1) := by
  apply monotone_nat_of_le_succ
  intro a
  by_cases ev : shortcut (state ray29 a).2=1 <;> simp [state,ev]

private theorem first_between {a b : Nat} (lt : a<b) (eb : event ray29 b) :
    ∃ c, a<c ∧ c≤b ∧ event ray29 c ∧ ∀ j, a<j → j<c → ¬event ray29 j := by
  classical
  have ex : ∃ j, a<j ∧ event ray29 j := ⟨b,lt,eb⟩
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,Nat.find_min' ex ⟨lt,eb⟩,
    (Nat.find_spec ex).2, fun _ aj jc ej => Nat.find_min ex jc ⟨aj,ej⟩⟩

private theorem exact_window (a h : Nat) (start : (state ray29 a).2 ≠ 1)
    (no : ∀ j<h, ¬ event ray29 (a+j)) (last : event ray29 (a+h)) :
    atClock (h+1) (state ray29 a).2 = true := by
  induction h generalizing a with
  | zero =>
    have hit : shortcut (state ray29 a).2=1 := last
    change (((state ray29 a).2 != 1) && (shortcut (state ray29 a).2 == 1))=true
    simp [start,hit]
  | succ h ih =>
    have first : shortcut (state ray29 a).2 ≠ 1 := by
      change ¬event ray29 a
      simpa only [Nat.add_zero] using no 0 (by omega)
    have next : (state ray29 (a+1)).2=shortcut (state ray29 a).2 := by simp [state,first]
    have nextne : (state ray29 (a+1)).2 ≠ 1 := next.symm ▸ first
    have tailProof := ih (a+1) nextne (fun j lt => by
      simpa only [show a+1+j=a+(j+1) by omega] using no (j+1) (by omega))
      (by simpa only [show a+1+h=a+(h+1) by omega] using last)
    rw [next] at tailProof
    change (((state ray29 a).2 != 1) && atClock (h+1) (shortcut (state ray29 a).2))=true
    simp [start,tailProof]

private theorem consecutive {a c : Nat} (ac : a<c) (ea : event ray29 a)
    (ec : event ray29 c) (no : ∀ j, a<j → j<c → ¬event ray29 j) :
    atClock (c-a) (ray29 ((state ray29 a).1+1))=true := by
  have eq : a+1+(c-(a+1))=c := by omega
  have fresh := congrArg Prod.snd (next_count a ea)
  have ne : (state ray29 (a+1)).2≠1 := by
    rw [fresh]
    change 5004055690642+2972033482752*((state ray29 a).1+1)≠1
    omega
  have w := exact_window (a+1) (c-(a+1)) ne
    (fun j lt => no (a+1+j) (by omega) (by omega)) (eq.symm ▸ ec)
  rw [fresh,show c-(a+1)+1=c-a by omega] at w
  exact w

theorem spacing {a b : Nat} (lt : a<b) (ea : event ray29 a) (eb : event ray29 b) : a+65≤b := by
  obtain ⟨c,ac,cb,ec,no⟩ := first_between lt eb
  have le := clock_floor (consecutive ac ea ec no)
  omega

private theorem event_index_injective {a b : Nat} (ea : event ray29 a) (eb : event ray29 b)
    (same : (state ray29 a).1=(state ray29 b).1) : a=b := by
  have strict {x y : Nat} (ex : event ray29 x) (lt : x<y) : (state ray29 x).1 < (state ray29 y).1 := by
    have le : (state ray29 (x+1)).1 ≤ (state ray29 y).1 := monotone_idx (by omega)
    rw [next_count x ex] at le
    exact le
  rcases lt_trichotomy a b with less|equal|more
  · exact False.elim ((Nat.ne_of_lt (strict ea less)) same)
  · exact equal
  · exact False.elim ((Nat.ne_of_lt (strict eb more)) same.symm)

theorem pair_position (unique115 : ∀ t, atClock 115 (ray29 t)=true → t=981)
    {a : Nat} (e₀ : event ray29 a) (e₁ : event ray29 (a+115)) : a=250629 := by
  have gap := consecutive (a:=a) (c:=a+115) (by omega) e₀ e₁ (by
    intro j aj jend ej
    have x := spacing aj e₀ ej
    have y := spacing jend ej e₁
    omega)
  have loc := unique115 _ (by simpa using gap)
  have base : event ray29 250629 := by
    change shortcut (state ray29 250629).2=1
    rw [at_250629]
    decide +kernel
  apply event_index_injective e₀ base
  rw [at_250629]
  change (state ray29 a).1=980
  omega

/-- Prefix matching alone fails at or before the claimed highest occupied bit. -/
theorem rejects_prefix (unique115 : ∀ t, atClock 115 (ray29 t)=true → t=981)
    {E : Nat} (large : 250487≤E.log2) (zero : E.testBit 0=false)
    (left : E.testBit (E.log2-250487)=true) (right : E.testBit (E.log2-250372)=true)
    (correct : ∀ h<E.log2, E.testBit (h+1)=true ↔ event ray29 h) : False := by
  let a := E.log2-250487-1
  have pos : 0<E.log2-250487 := by
    by_contra! no
    have eq : E.log2-250487=0 := by omega
    rw [eq,zero] at left
    contradiction
  have la : a+1=E.log2-250487 := by dsimp [a]; omega
  have ra : a+115+1=E.log2-250372 := by dsimp [a]; omega
  have e₀ := (correct a (by omega)).mp (la.symm ▸ left)
  have e₁ := (correct (a+115) (by omega)).mp (ra.symm ▸ right)
  have index := pair_position unique115 e₀ e₁
  have height : E.log2=501117 := by omega
  have nonzero : E≠0 := by intro e; simp [e] at height
  have top := Nat.testBit_log2 nonzero
  rw [height] at top
  exact zero501117 ((correct 501116 (by omega)).mp top)

theorem rejects_model (unique115 : ∀ t, atClock 115 (ray29 t)=true → t=981)
    {E : Nat} (model : CollatzCompletionExponent.Model ray29 E) (large : 250487≤E.log2)
    (left : E.testBit (E.log2-250487)=true) (right : E.testBit (E.log2-250372)=true) : False :=
  rejects_prefix unique115 large model.1 left right (fun h _ => model.2 h)

#print axioms clock_floor
#print axioms pair_position
#print axioms rejects_prefix
#print axioms rejects_model

end CollatzConjecture.Row314Ray29TwoOccupiedBits
