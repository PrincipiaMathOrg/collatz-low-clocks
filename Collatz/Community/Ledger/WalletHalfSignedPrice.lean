import Collatz.Community.Ledger.WalletHalfSignedWords
import Collatz.Community.Ledger.OriginalMiddleOwnerTariff
import Collatz.Community.Ledger.WalletSoleMiddlePrice
namespace CollatzConjecture.WalletHalfSignedPrice
open WalletHalfSignedWords (B O Y M arm)
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)
open private combine short from Collatz.Community.Ledger.WalletSoleLockPurchases
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem owner_upper (v : ℕ) : T^[23] (9*O.eval v-1)=Y v :=by
  have eq : 9*O.eval v-1=11498981057+165112971264*v :=by change 9*(1277664562+18345885696*v)-1=_;omega
  rw [eq]
  have p8 :=short (a:=11498981057) (s:=165112971264) (j:=8) (b:=3638349476) (z:=52242776064) (by decide +kernel)
  have p16 :=short (a:=3638349476) (s:=52242776064) (j:=8) (b:=3453589547) (z:=49589822592) (by decide +kernel)
  have p23 :=short (a:=3453589547) (s:=49589822592) (j:=7) (b:=2185474636) (z:=31381059609) (by decide +kernel)
  exact (combine (combine p8 p16) p23) v
private theorem owner_lower (v : ℕ) : T^[9] (O.eval v)=202130527+2902376448*v :=by
  change T^[9] (1277664562+18345885696*v)=_
  have p8 :=short (a:=1277664562) (s:=18345885696) (j:=8) (b:=404261054) (z:=5804752896) (by decide +kernel)
  have p9 :=short (a:=404261054) (s:=5804752896) (j:=1) (b:=202130527) (z:=2902376448) (by decide +kernel)
  exact (combine p8 p9) v
private theorem owner_converges (v : ℕ) (below : ∀ n,0<n → n≤2*B.eval v → ReachesOne n) :
    ReachesOne (O.eval v) :=by
  apply WalletSoleLockPurchases.preimage (j:=9)
  rw [owner_lower]
  apply below
  · omega
  · change 202130527+2902376448*v≤2*(283925458+4076863488*v);omega
private theorem upper1 (v : ℕ) : T^[94] (9*(arm 1).eval v-1)=Y v :=by
  have eq : 9*(arm 1).eval v-1=111733339189987396632082879169+1604370290913852836269264994304*v :=by change 9*(12414815465554155181342542130+178263365657094759585473888256*v)-1=_;omega
  rw [eq]
  have p8 :=short (a:=111733339189987396632082879169) (s:=1604370290913852836269264994304) (j:=8) (b:=35353126853081949715619973488) (z:=507632787359461248975822127104) (by decide +kernel)
  have p16 :=short (a:=35353126853081949715619973488) (s:=507632787359461248975822127104) (j:=8) (b:=3728650097785986884069294080) (z:=53539395541818178602918739968) (by decide +kernel)
  have p24 :=short (a:=3728650097785986884069294080) (s:=53539395541818178602918739968) (j:=8) (b:=14565039444476511265895680) (z:=209138263835227260167651328) (by decide +kernel)
  have p32 :=short (a:=14565039444476511265895680) (s:=209138263835227260167651328) (j:=8) (b:=56894685329986372132405) (z:=816946343106356485029888) (by decide +kernel)
  have p40 :=short (a:=56894685329986372132405) (s:=816946343106356485029888) (j:=8) (b:=2000203781132333395280) (z:=28720769874832845176832) (by decide +kernel)
  have p48 :=short (a:=2000203781132333395280) (s:=28720769874832845176832) (j:=8) (b:=23439888060144531976) (z:=336571521970697404416) (by decide +kernel)
  have p56 :=short (a:=23439888060144531976) (s:=336571521970697404416) (j:=8) (b:=2472175693843368608) (z:=35497777707846991872) (by decide +kernel)
  have p64 :=short (a:=2472175693843368608) (s:=35497777707846991872) (j:=8) (b:=28970808912226976) (z:=415989582513831936) (by decide +kernel)
  have p72 :=short (a:=28970808912226976) (s:=415989582513831936) (j:=8) (b:=339501666940160) (z:=4874877920083968) (by decide +kernel)
  have p80 :=short (a:=339501666940160) (s:=4874877920083968) (j:=8) (b:=1326178386485) (z:=19042491875328) (by decide +kernel)
  have p88 :=short (a:=1326178386485) (s:=19042491875328) (j:=8) (b:=46623458900) (z:=669462604992) (by decide +kernel)
  have p94 :=short (a:=46623458900) (s:=669462604992) (j:=6) (b:=2185474636) (z:=31381059609) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p72) p80) p88) p94) v
private theorem price1 (v : ℕ) : tariff ((arm 1).eval v)=(arm 1).eval v :=by
  have ready : RayPackedStock.Ready 908794612018 309237645312 :=RayPackedStock.interior .b13824_12978Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  let q:=40146520495680401+576460752303423488*v
  have lift : (arm 1).eval v=908794612018+309237645312*q :=by change 12414815465554155181342542130+178263365657094759585473888256*v=908794612018+309237645312*(40146520495680401+576460752303423488*v);omega
  obtain ⟨fl,row,nr,_⟩:=ready q
  rw [lift]
  exact WalletLastPivotRank.stock_floor row nr fl
private theorem pay1 (v h : ℕ) (addr : parent h=O.eval v)
    (low : ReachesOne (O.eval v)) (ok : ReachesOne ((arm 1).eval v)) : Paid tariff h :=by
  have eq : O.eval v=OriginalMiddleOwnerTariff.point v :=by rfl
  have fit : tariff ((arm 1).eval v)<tariff (parent h) :=by
    rw [price1,addr,eq,OriginalMiddleOwnerTariff.price];change 12414815465554155181342542130+178263365657094759585473888256*v<2^65*(1277664562+18345885696*v);omega
  refine .inr (.inr (.inl ⟨(arm 1).eval v,?_,?_,fit,?_,?_⟩))
  · change 0<12414815465554155181342542130+178263365657094759585473888256*v;omega
  · change (12414815465554155181342542130+178263365657094759585473888256*v)%9=1;omega
  · rw [addr];exact WalletSoleLockPurchases.same low ok
  · rw [addr];exact ⟨23,94,(owner_upper v).trans (upper1 v).symm⟩
private theorem upper2 (v : ℕ) : T^[81] (9*(arm 2).eval v-1)=Y v :=by
  have eq : 9*(arm 2).eval v-1=40917970891322846816127425+587537948332709778907201536*v :=by change 9*(4546441210146982979569714+65281994259189975434133504*v)-1=_;omega
  rw [eq]
  have p8 :=short (a:=40917970891322846816127425) (s:=587537948332709778907201536) (j:=8) (b:=12946701727332619500415319) (z:=185900678964646453482356736) (by decide +kernel)
  have p16 :=short (a:=12946701727332619500415319) (s:=185900678964646453482356736) (j:=8) (b:=4096417343413836638803285) (z:=58820136703657666922151936) (by decide +kernel)
  have p24 :=short (a:=4096417343413836638803285) (s:=58820136703657666922151936) (j:=8) (b:=48004890743130898110976) (z:=689298476995988284243968) (by decide +kernel)
  have p32 :=short (a:=48004890743130898110976) (s:=689298476995988284243968) (j:=8) (b:=187519104465355070746) (z:=2692572175765579235328) (by decide +kernel)
  have p40 :=short (a:=187519104465355070746) (s:=2692572175765579235328) (j:=8) (b:=6592468516360139206) (z:=94660740554258644992) (by decide +kernel)
  have p48 :=short (a:=6592468516360139206) (s:=94660740554258644992) (j:=8) (b:=231766471278286144) (z:=3327916660110655488) (by decide +kernel)
  have p56 :=short (a:=231766471278286144) (s:=3327916660110655488) (j:=8) (b:=2716013335292416) (z:=38999023360671744) (by decide +kernel)
  have p64 :=short (a:=2716013335292416) (s:=38999023360671744) (j:=8) (b:=10609427090986) (z:=152339935002624) (by decide +kernel)
  have p72 :=short (a:=10609427090986) (s:=152339935002624) (j:=8) (b:=372987671168) (z:=5355700839936) (by decide +kernel)
  have p80 :=short (a:=372987671168) (s:=5355700839936) (j:=8) (b:=4370949272) (z:=62762119218) (by decide +kernel)
  have p81 :=short (a:=4370949272) (s:=62762119218) (j:=1) (b:=2185474636) (z:=31381059609) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p72) p80) p81) v
private theorem price2 (v : ℕ) : tariff ((arm 2).eval v)=(arm 2).eval v :=by
  have ready : RayPackedStock.Ready 463603762 301989888 :=RayPackedStock.interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  let q:=15054945184611554+216172782113783808*v
  have lift : (arm 2).eval v=463603762+301989888*q :=by change 4546441210146982979569714+65281994259189975434133504*v=463603762+301989888*(15054945184611554+216172782113783808*v);omega
  obtain ⟨fl,row,nr,_⟩:=ready q
  rw [lift]
  exact WalletLastPivotRank.stock_floor row nr fl
private theorem pay2 (v h : ℕ) (addr : parent h=O.eval v)
    (low : ReachesOne (O.eval v)) (ok : ReachesOne ((arm 2).eval v)) : Paid tariff h :=by
  have eq : O.eval v=OriginalMiddleOwnerTariff.point v :=by rfl
  have fit : tariff ((arm 2).eval v)<tariff (parent h) :=by
    rw [price2,addr,eq,OriginalMiddleOwnerTariff.price];change 4546441210146982979569714+65281994259189975434133504*v<2^65*(1277664562+18345885696*v);omega
  refine .inr (.inr (.inl ⟨(arm 2).eval v,?_,?_,fit,?_,?_⟩))
  · change 0<4546441210146982979569714+65281994259189975434133504*v;omega
  · change (4546441210146982979569714+65281994259189975434133504*v)%9=1;omega
  · rw [addr];exact WalletSoleLockPurchases.same low ok
  · rw [addr];exact ⟨23,81,(owner_upper v).trans (upper2 v).symm⟩
private theorem upper3 (v : ℕ) : T^[93] (9*(arm 3).eval v-1)=Y v :=by
  have eq : 9*(arm 3).eval v-1=167600008790260737183056630465+2406555436370779254403897491456*v :=by change 9*(18622223198917859687006292274+267395048485642139378210832384*v)-1=_;omega
  rw [eq]
  have p8 :=short (a:=167600008790260737183056630465) (s:=2406555436370779254403897491456) (j:=8) (b:=53029690281293436374326511984) (z:=761449181039191873463733190656) (by decide +kernel)
  have p16 :=short (a:=53029690281293436374326511984) (s:=761449181039191873463733190656) (j:=8) (b:=5592975146855167117604749312) (z:=80309093312727267904378109952) (by decide +kernel)
  have p24 :=short (a:=5592975146855167117604749312) (s:=80309093312727267904378109952) (j:=8) (b:=21847559167402996553143552) (z:=313707395752840890251476992) (by decide +kernel)
  have p32 :=short (a:=21847559167402996553143552) (s:=313707395752840890251476992) (j:=8) (b:=85342027997667955285717) (z:=1225419514659534727544832) (by decide +kernel)
  have p40 :=short (a:=85342027997667955285717) (s:=1225419514659534727544832) (j:=8) (b:=3000305671793014053014) (z:=43081154812249267765248) (by decide +kernel)
  have p48 :=short (a:=3000305671793014053014) (s:=43081154812249267765248) (j:=8) (b:=316438488821919450904) (z:=4543715546604414959616) (by decide +kernel)
  have p56 :=short (a:=316438488821919450904) (s:=4543715546604414959616) (j:=8) (b:=11124790622645605696) (z:=159739999685311463424) (by decide +kernel)
  have p64 :=short (a:=11124790622645605696) (s:=159739999685311463424) (j:=8) (b:=130368640109128192) (z:=1871953121312243712) (by decide +kernel)
  have p72 :=short (a:=130368640109128192) (s:=1871953121312243712) (j:=8) (b:=509252500426282) (z:=7312316880125952) (by decide +kernel)
  have p80 :=short (a:=509252500426282) (s:=7312316880125952) (j:=8) (b:=17903408218112) (z:=257073640316928) (by decide +kernel)
  have p88 :=short (a:=17903408218112) (s:=257073640316928) (j:=8) (b:=69935188352) (z:=1004193907488) (by decide +kernel)
  have p93 :=short (a:=69935188352) (s:=1004193907488) (j:=5) (b:=2185474636) (z:=31381059609) (by decide +kernel)
  exact (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine p8 p16) p24) p32) p40) p48) p56) p64) p72) p80) p88) p93) v
private theorem price3 (v : ℕ) : tariff ((arm 3).eval v)=(arm 3).eval v :=by
  have ready : RayPackedStock.Ready 908794612018 309237645312 :=RayPackedStock.interior .b13824_12978Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  let q:=60219780745417613+864691128455135232*v
  have lift : (arm 3).eval v=908794612018+309237645312*q :=by change 18622223198917859687006292274+267395048485642139378210832384*v=908794612018+309237645312*(60219780745417613+864691128455135232*v);omega
  obtain ⟨fl,row,nr,_⟩:=ready q
  rw [lift]
  exact WalletLastPivotRank.stock_floor row nr fl
private theorem pay3 (v h : ℕ) (addr : parent h=O.eval v)
    (low : ReachesOne (O.eval v)) (ok : ReachesOne ((arm 3).eval v)) : Paid tariff h :=by
  have eq : O.eval v=OriginalMiddleOwnerTariff.point v :=by rfl
  have fit : tariff ((arm 3).eval v)<tariff (parent h) :=by
    rw [price3,addr,eq,OriginalMiddleOwnerTariff.price];change 18622223198917859687006292274+267395048485642139378210832384*v<2^65*(1277664562+18345885696*v);omega
  refine .inr (.inr (.inl ⟨(arm 3).eval v,?_,?_,fit,?_,?_⟩))
  · change 0<18622223198917859687006292274+267395048485642139378210832384*v;omega
  · change (18622223198917859687006292274+267395048485642139378210832384*v)%9=1;omega
  · rw [addr];exact WalletSoleLockPurchases.same low ok
  · rw [addr];exact ⟨23,93,(owner_upper v).trans (upper3 v).symm⟩
theorem escape {z v h : ℕ} (addr : parent h=O.eval v) (size : z<54) (lock : M∣Y v+z)
    (below : ∀ n,0<n → n≤2*B.eval v → ReachesOne n) :
    ReachesOne (9*B.eval v-1) ∨ Paid tariff h :=by
  obtain ⟨i,hi,n,np,small,link⟩:=WalletHalfSignedWords.screen size lock
  have inv (x : ℕ) : ReachesOne x↔ReachesOne (T x) :=
    (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
  have good:=(link ReachesOne inv).mpr (below _ np small)
  have lo:=owner_converges v below
  interval_cases i
  · left;rw [←AffineMergeChecker.Aff.eval_nine B (by decide +kernel) v];exact good
  · exact .inr (pay1 v h addr lo good)
  · exact .inr (pay2 v h addr lo good)
  · exact .inr (pay3 v h addr lo good)
#print axioms escape
end CollatzConjecture.WalletHalfSignedPrice
