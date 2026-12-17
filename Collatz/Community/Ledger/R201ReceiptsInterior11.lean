-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.R201ReceiptsInteriorCore

namespace CollatzConjecture.R201ReceiptsInterior11
open CollatzConjecture.R201ReceiptsInterior (interior_floor)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem receipt_2183 (z : Nat) :
    Floor LowDonors (765050050164586556033074 + 1936465405881733890441216 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2533363137525274) (alpha := 6412351813189632)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2184 (z : Nat) :
    Floor LowDonors (268659551223778364508466 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450252) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2185 (z : Nat) :
    Floor LowDonors (1813451970760504888824370 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229644609) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2186 (z : Nat) :
    Floor LowDonors (402989326835670573124402 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705863) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2188 (z : Nat) :
    Floor LowDonors (453362992690126466409778 + 1147535055337323786928128 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114822303) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2192 (z : Nat) :
    Floor LowDonors (573787537622948878557490 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6950241803903) (alpha := 17592186044416)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2194 (z : Nat) :
    Floor LowDonors (402989326835322364662322 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587404) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2195 (z : Nat) :
    Floor LowDonors (1208967980505967255917106 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762215) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2196 (z : Nat) :
    Floor LowDonors (16791221951471769391666 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607807) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2197 (z : Nat) :
    Floor LowDonors (4080266934207640650533170 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279048863) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2198 (z : Nat) :
    Floor LowDonors (573787537622949148362802 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142330) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2199 (z : Nat) :
    Floor LowDonors (4590300300983593775960626 + 11618792435290403342647296 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3800044706284662) (alpha := 9618527719784448)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2201 (z : Nat) :
    Floor LowDonors (242066617434681706844722 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 200392982557979) (alpha := 507227047723008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2202 (z : Nat) :
    Floor LowDonors (151120997563245899696434 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940552) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2206 (z : Nat) :
    Floor LowDonors (21251390282331017798962 + 53790705718937052512256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 35185599132262) (alpha := 89060441849856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2208 (z : Nat) :
    Floor LowDonors (537319102447085321341234 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899727) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2209 (z : Nat) :
    Floor LowDonors (286893768811463966531890 + 726174527205650208915456 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 93828264352702) (alpha := 237494511599616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2210 (z : Nat) :
    Floor LowDonors (302241995126480548809010 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899712) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2211 (z : Nat) :
    Floor LowDonors (2178599556912054671319346 + 5514387815967906273951744 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_9394)
    .b41472_9394Path
    (r := Row314JointInterior.b41472_9394[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 79167598047593) (alpha := 200385994162176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2212 (z : Nat) :
    Floor LowDonors (1074638204894153054220850 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 222407737724927) (alpha := 562949953421312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2213 (z : Nat) :
    Floor LowDonors (2582043919303175626164274 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8550100589140174) (alpha := 21641687369515008)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2214 (z : Nat) :
    Floor LowDonors (5976953516905493301298 + 15128635983451046019072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 19791899511897) (alpha := 50096498540544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2215 (z : Nat) :
    Floor LowDonors (402989326835306787689266 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_178)
    .b13824_178Path
    (r := Row314JointInterior.b13824_178[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 10425362705855) (alpha := 26388279066624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2218 (z : Nat) :
    Floor LowDonors (604483990252960501336114 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524354) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2220 (z : Nat) :
    Floor LowDonors (4722531173851247036722 + 11953490159763789447168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7819022029390) (alpha := 19791209299968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2221 (z : Nat) :
    Floor LowDonors (302241995126479525602610 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881085) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2222 (z : Nat) :
    Floor LowDonors (3541898380388435642674 + 8965117619822842085376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5864266522042) (alpha := 14843406974976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2223 (z : Nat) :
    Floor LowDonors (3223914614682452195316274 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699136) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2224 (z : Nat) :
    Floor LowDonors (215170326608597646298930 + 544630895404237656686592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 712508382428345) (alpha := 1803473947459584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2225 (z : Nat) :
    Floor LowDonors (604483990252960181545522 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1954755507346) (alpha := 4947802324992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2227 (z : Nat) :
    Floor LowDonors (3442725225737564821276978 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5700067059426777) (alpha := 14427791579676672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2228 (z : Nat) :
    Floor LowDonors (382525025081951648106802 + 968232702940866945220608 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784380751) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2230 (z : Nat) :
    Floor LowDonors (37780249390809211095346 + 95627921278110315577344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 62552176235132) (alpha := 158329674399744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2231 (z : Nat) :
    Floor LowDonors (1813451970758843130054706 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6005008918572938) (alpha := 15199648742375424)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2232 (z : Nat) :
    Floor LowDonors (3223914614682385455551026 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852699081) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2233 (z : Nat) :
    Floor LowDonors (11953907033810733404722 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9895949755948) (alpha := 25048249270272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2234 (z : Nat) :
    Floor LowDonors (1721362612868737653387826 + 4357047163233901253492736 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 70371198264524) (alpha := 178120883699712)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2235 (z : Nat) :
    Floor LowDonors (709179543265623743026 + 1795048117177052823552 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9173262749) (alpha := 23219011584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2236 (z : Nat) :
    Floor LowDonors (9349534994224531762 + 23665185138564661248 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_46258)
    .b124416_46258Path
    (r := Row314JointInterior.b124416_46258[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9173262749) (alpha := 23219011584)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2237 (z : Nat) :
    Floor LowDonors (3873065878954660832872498 + 9803356117276277820358656 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 12825150883709922) (alpha := 32462531054272512)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2238 (z : Nat) :
    Floor LowDonors (2904799409215995891550258 + 7352517087957208365268992 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 9618863162782442) (alpha := 24346898290704384)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2239 (z : Nat) :
    Floor LowDonors (573787537622912607586354 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1900022353142209) (alpha := 4809263859892224)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2240 (z : Nat) :
    Floor LowDonors (3626903941517643588170290 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821607) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2241 (z : Nat) :
    Floor LowDonors (340022244517279104005938 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116204) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2242 (z : Nat) :
    Floor LowDonors (4357199113823961201021490 + 11028775631935812547903488 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3607073686043388) (alpha := 9130086859014144)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2243 (z : Nat) :
    Floor LowDonors (1208967980505881229485362 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524287) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2244 (z : Nat) :
    Floor LowDonors (2720177956138211867773234 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_6322)
    .b124416_6322Path
    (r := Row314JointInterior.b124416_6322[19]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 333611606587377) (alpha := 844424930131968)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2245 (z : Nat) :
    Floor LowDonors (430340653217178069387058 + 1089261790808475313373184 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11132943475441) (alpha := 28179280429056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2246 (z : Nat) :
    Floor LowDonors (1360088978069106643306546 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688929618) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2247 (z : Nat) :
    Floor LowDonors (1530100100327744948391730 + 3872930811763467780882432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5066726275045820) (alpha := 12824703626379264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2249 (z : Nat) :
    Floor LowDonors (604483990252936291247410 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762135) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2251 (z : Nat) :
    Floor LowDonors (3060200200655483429865778 + 7745861623526935561764864 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_103090)
    .b124416_103090Path
    (r := Row314JointInterior.b124416_103090[20]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 375313057410798) (alpha := 949978046398464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2252 (z : Nat) :
    Floor LowDonors (4080266934207310757401138 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516697206) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2255 (z : Nat) :
    Floor LowDonors (604483990252934740611634 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881066) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2256 (z : Nat) :
    Floor LowDonors (302241995126467303034674 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762133) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2258 (z : Nat) :
    Floor LowDonors (1291021959651531783180850 + 3267785372425425940119552 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1068762573642474) (alpha := 2705210921189376)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2259 (z : Nat) :
    Floor LowDonors (1208967980505865718745394 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524262) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2260 (z : Nat) :
    Floor LowDonors (906725985379399289424178 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643196) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2261 (z : Nat) :
    Floor LowDonors (2417935961011731504599602 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524263) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2263 (z : Nat) :
    Floor LowDonors (402989326835288463931186 + 1020031160299843366158336 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174752) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2264 (z : Nat) :
    Floor LowDonors (805978653670577095985458 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349507) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2266 (z : Nat) :
    Floor LowDonors (3223914614682308307972658 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_75954)
    .b124416_75954Path
    (r := Row314JointInterior.b124416_75954[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174753) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2267 (z : Nat) :
    Floor LowDonors (1208967980505866089304626 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762131) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2270 (z : Nat) :
    Floor LowDonors (340022244517274734446898 + 860651291502992840196096 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 562969586116197) (alpha := 1424967069597696)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2272 (z : Nat) :
    Floor LowDonors (3442725225737382034969138 + 8714094326467802506985472 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2850033529713237) (alpha := 7213895789838336)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2273 (z : Nat) :
    Floor LowDonors (1360088978069089429882930 + 3442605166011971360784384 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4503756688929561) (alpha := 11399736556781568)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2274 (z : Nat) :
    Floor LowDonors (33582443902940448854578 + 85002596691653613846528 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215613) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2275 (z : Nat) :
    Floor LowDonors (201494663417642644967986 + 510015580149921683079168 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293686) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2276 (z : Nat) :
    Floor LowDonors (537319102447047037194802 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475449831) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2277 (z : Nat) :
    Floor LowDonors (1813451970758764180326706 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_23730)
    .b124416_23730Path
    (r := Row314JointInterior.b124416_23730[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705395) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2278 (z : Nat) :
    Floor LowDonors (35861721101430641788978 + 90771815900706276114432 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 118751397071382) (alpha := 300578991243264)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2280 (z : Nat) :
    Floor LowDonors (5312847570582317027122 + 13447676429734263128064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 17592799566129) (alpha := 44530220924928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2281 (z : Nat) :
    Floor LowDonors (23907814067620434260530 + 60514543933804184076288 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 977377753671) (alpha := 2473901162496)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2283 (z : Nat) :
    Floor LowDonors (805978653670561845496114 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1334446426349482) (alpha := 3377699720527872)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2284 (z : Nat) :
    Floor LowDonors (50373665854410116712754 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646840) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2285 (z : Nat) :
    Floor LowDonors (47815628135240869122610 + 121029087867608368152576 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 39583799023792) (alpha := 100192997081088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2286 (z : Nat) :
    Floor LowDonors (604483990253204417581618 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881289) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2288 (z : Nat) :
    Floor LowDonors (1208967980506408964837170 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050325) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2289 (z : Nat) :
    Floor LowDonors (306365562690881007686194 + 775460786620486819774464 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_21682)
    .b41472_21682Path
    (r := Row314JointInterior.b41472_21682[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 253622368550034) (alpha := 641959232274432)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2290 (z : Nat) :
    Floor LowDonors (604483990253213477278258 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881297) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2293 (z : Nat) :
    Floor LowDonors (3223914614683807827923506 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2668892852700258) (alpha := 6755399441055744)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2294 (z : Nat) :
    Floor LowDonors (302241995126607226638898 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940648) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2295 (z : Nat) :
    Floor LowDonors (226681496344955286491698 + 573767527668661893464064 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_2404)
    .b41472_2404Path
    (r := Row314JointInterior.b41472_2404[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 187656528705486) (alpha := 474989023199232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2300 (z : Nat) :
    Floor LowDonors (255016683388074770975026 + 645488468627244630147072 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587344) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2303 (z : Nat) :
    Floor LowDonors (151120997563303546048306 + 382511685112441262309376 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 500417409881297) (alpha := 1266637395197952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2305 (z : Nat) :
    Floor LowDonors (3626903941519283872418098 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[5]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044090) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2306 (z : Nat) :
    Floor LowDonors (805978653670528846580530 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174712) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2307 (z : Nat) :
    Floor LowDonors (11953907033809724711218 + 30257271966902092038144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 244344438417) (alpha := 618475290624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2309 (z : Nat) :
    Floor LowDonors (12765231778780207632178 + 32310866109186950823936 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 42270394758316) (alpha := 106993205379072)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2310 (z : Nat) :
    Floor LowDonors (1147575075245733579213106 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516696991) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2311 (z : Nat) :
    Floor LowDonors (16791221951469353472562 + 42501298345826806923264 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 13900483607805) (alpha := 35184372088832)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2312 (z : Nat) :
    Floor LowDonors (2582043919302900542081842 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_31410)
    .b124416_31410Path
    (r := Row314JointInterior.b124416_31410[10]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 33398830426323) (alpha := 84537841287168)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2313 (z : Nat) :
    Floor LowDonors (4080266934207052858036786 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3377817516696992) (alpha := 8549802417586176)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2314 (z : Nat) :
    Floor LowDonors (1611957307341057839898418 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 20850725411707) (alpha := 52776558133248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2316 (z : Nat) :
    Floor LowDonors (1147575075245733459038770 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 950011176571028) (alpha := 2404631929946112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2318 (z : Nat) :
    Floor LowDonors (1813451970758543464501810 + 4590140221349295147712512 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229642985) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2319 (z : Nat) :
    Floor LowDonors (680044489034445852548914 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783063) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2320 (z : Nat) :
    Floor LowDonors (726199852303873573986610 + 1838129271989302091317248 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_33970)
    .b124416_33970Path
    (r := Row314JointInterior.b124416_33970[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783063) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2323 (z : Nat) :
    Floor LowDonors (484133234869249089195826 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1603143860463462) (alpha := 4057816381784064)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2324 (z : Nat) :
    Floor LowDonors (4080266934206675586658354 + 10327815498035914082353152 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_4274)
    .b13824_4274Path
    (r := Row314JointInterior.b13824_4274[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 844454379174168) (alpha := 2137450604396544)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2325 (z : Nat) :
    Floor LowDonors (272324944613952632277298 + 689298476995988284243968 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 450884210755347) (alpha := 1141260857376768)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2328 (z : Nat) :
    Floor LowDonors (67164887805895927173682 + 170005193383307227693056 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431240) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2329 (z : Nat) :
    Floor LowDonors (805978653670753073664562 + 2040062320599686732316672 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174899) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2331 (z : Nat) :
    Floor LowDonors (1611957307341508113208114 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_113842)
    .b124416_113842Path
    (r := Row314JointInterior.b124416_113842[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5212681352926) (alpha := 13194139533312)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2333 (z : Nat) :
    Floor LowDonors (1074638204894339220148786 + 2720083094132915643088896 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899867) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2335 (z : Nat) :
    Floor LowDonors (302241995126532031156786 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940586) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2336 (z : Nat) :
    Floor LowDonors (2040133467104096631464242 + 5163907749017957041176576 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 667223213174899) (alpha := 1688849860263936)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2337 (z : Nat) :
    Floor LowDonors (2417935961012265212315698 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8006678558098822) (alpha := 20266198323167232)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2339 (z : Nat) :
    Floor LowDonors (50373665854422154569010 + 127503895037480420769792 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646860) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2340 (z : Nat) :
    Floor LowDonors (604483990253066490628402 + 1530046740449765049237504 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_10468)
    .b41472_10468Path
    (r := Row314JointInterior.b41472_10468[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762351) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2341 (z : Nat) :
    Floor LowDonors (510033366776024283255346 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587241) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2342 (z : Nat) :
    Floor LowDonors (1147575075246054631950130 + 2904698108822600835661824 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_40420)
    .b41472_40420Path
    (r := Row314JointInterior.b41472_40420[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 29687849267851) (alpha := 75144747810816)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2343 (z : Nat) :
    Floor LowDonors (2417935961012266026701362 + 6120186961799060196950016 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2001669639524705) (alpha := 5066549580791808)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2344 (z : Nat) :
    Floor LowDonors (5043054529891076444722 + 12764786611036820078592 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_33508)
    .b41472_33508Path
    (r := Row314JointInterior.b41472_33508[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4174853803291) (alpha := 10567230160896)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2345 (z : Nat) :
    Floor LowDonors (906725985379812999733042 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 11728533044090) (alpha := 29686813949952)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2346 (z : Nat) :
    Floor LowDonors (573787537623162475490098 + 1452349054411300417830912 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_41138)
    .b41472_41138Path
    (r := Row314JointInterior.b41472_41138[3]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 7421962316963) (alpha := 18786186952704)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2347 (z : Nat) :
    Floor LowDonors (1936532939478174621860914 + 4901678058638138910179328 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 400785965116107) (alpha := 1014454095446016)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2349 (z : Nat) :
    Floor LowDonors (302241995126614474396210 + 765023370224882524618752 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_23140)
    .b41472_23140Path
    (r := Row314JointInterior.b41472_23140[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940654) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2350 (z : Nat) :
    Floor LowDonors (906725985379842981138994 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821965) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2352 (z : Nat) :
    Floor LowDonors (906725985379863557137714 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1501252229643964) (alpha := 3799912185593856)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2355 (z : Nat) :
    Floor LowDonors (537319102447336576928050 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_100)
    .b41472_100Path
    (r := Row314JointInterior.b41472_100[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950900143) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2356 (z : Nat) :
    Floor LowDonors (4298552819578704163506994 + 10880332376531662572355584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_17586)
    .b41472_17586Path
    (r := Row314JointInterior.b41472_17586[8]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 111203868862516) (alpha := 281474976710656)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2357 (z : Nat) :
    Floor LowDonors (906725985379880881277746 + 2295070110674647573856256 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[4]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 750626114821995) (alpha := 1899956092796928)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2358 (z : Nat) :
    Floor LowDonors (9445062347707060209970 + 23906980319527578894336 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_18610)
    .b41472_18610Path
    (r := Row314JointInterior.b41472_18610[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 27800967215627) (alpha := 70368744177664)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2359 (z : Nat) :
    Floor LowDonors (510033366776181317997106 + 1290976937254489260294144 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 422227189587371) (alpha := 1068725302198272)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2360 (z : Nat) :
    Floor LowDonors (1208967980506503891948082 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_12772)
    .b41472_12772Path
    (r := Row314JointInterior.b41472_12772[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1000834819762659) (alpha := 2533274790395904)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2361 (z : Nat) :
    Floor LowDonors (680044489034908801683250 + 1721302583005985680392192 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2251878344465985) (alpha := 5699868278390784)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2362 (z : Nat) :
    Floor LowDonors (1020066733552363394070322 + 2581953874508978520588288 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 1688908758349488) (alpha := 4274901208793088)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2367 (z : Nat) :
    Floor LowDonors (268659551223667675920178 + 680020773533228910772224 * z) :=
  interior_floor (rs := Row314JointInterior.b124416_60594)
    .b124416_60594Path
    (r := Row314JointInterior.b124416_60594[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 444815475450069) (alpha := 1125899906842624)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2368 (z : Nat) :
    Floor LowDonors (191262512541068124475186 + 484116351470433472610304 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_37042)
    .b41472_37042Path
    (r := Row314JointInterior.b41472_37042[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 633340784381057) (alpha := 1603087953297408)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2369 (z : Nat) :
    Floor LowDonors (484133234869578865655602 + 1225419514659534727544832 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3131140352467) (alpha := 7925422620672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2370 (z : Nat) :
    Floor LowDonors (242066617434789432827698 + 612709757329767363772416 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_34660)
    .b41472_34660Path
    (r := Row314JointInterior.b41472_34660[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 3131140352467) (alpha := 7925422620672)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2371 (z : Nat) :
    Floor LowDonors (1208967980506503681542194 + 3060093480899530098475008 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 4003339279050639) (alpha := 10133099161583616)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2373 (z : Nat) :
    Floor LowDonors (170011122258727192900402 + 430325645751496420098048 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[21]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 8796399783068) (alpha := 22265110462464)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2374 (z : Nat) :
    Floor LowDonors (100747331708875303380274 + 255007790074960841539584 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 166805803293774) (alpha := 422212465065984)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2375 (z : Nat) :
    Floor LowDonors (2720177956159426210373938 + 6885210332023942721568768 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[2]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 55601934431662) (alpha := 140737488355328)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2377 (z : Nat) :
    Floor LowDonors (3223914614683241754543922 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 83402901646867) (alpha := 211106232532992)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2378 (z : Nat) :
    Floor LowDonors (75560498781638503057714 + 191255842556220631154688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_31204)
    .b41472_31204Path
    (r := Row314JointInterior.b41472_31204[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 125104352470300) (alpha := 316659348799488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2379 (z : Nat) :
    Floor LowDonors (537319102447207132521778 + 1360041547066457821544448 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 889630950899928) (alpha := 2251799813685248)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2380 (z : Nat) :
    Floor LowDonors (645510979825950836000818 + 1633892686212712970059776 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 2137525147285562) (alpha := 5410421842378752)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2381 (z : Nat) :
    Floor LowDonors (2582043919323202903442482 + 6535570744850851880239104 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_11442)
    .b13824_11442Path
    (r := Row314JointInterior.b13824_11442[12]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 534381286825403) (alpha := 1352605460594688)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2382 (z : Nat) :
    Floor LowDonors (3223914614682118537176370 + 8160249282398746929266688 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_28338)
    .b41472_28338Path
    (r := Row314JointInterior.b41472_28338[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705397720) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2383 (z : Nat) :
    Floor LowDonors (1611957307341903889565746 + 4080124641199373464633344 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_22194)
    .b41472_22194Path
    (r := Row314JointInterior.b41472_22194[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 5337785705400518) (alpha := 13510798882111488)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2385 (z : Nat) :
    Floor LowDonors (149592559908186599986 + 378642962217034579968 * z) :=
  interior_floor (rs := Row314JointInterior.b13824_12978)
    .b13824_12978Path
    (r := Row314JointInterior.b13824_12978[1]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 6115508498) (alpha := 15479341056)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2389 (z : Nat) :
    Floor LowDonors (860681306434221827573554 + 2178523581616950626746368 * z) :=
  interior_floor (rs := Row314JointInterior.b41472_19684)
    .b41472_19684Path
    (r := Row314JointInterior.b41472_19684[0]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 22265886950880) (alpha := 56358560858112)
    (by decide +kernel) (by decide +kernel) z

theorem receipt_2390 (z : Nat) :
    Floor LowDonors (3626903941517050104358450 + 9180280442698590295425024 * z) :=
  interior_floor (rs := Row314JointInterior.b4608_1202)
    .b4608_1202Path
    (r := Row314JointInterior.b4608_1202[14]'(by decide +kernel))
    (List.getElem_mem (by decide +kernel))
    (beta := 250208704940493) (alpha := 633318697598976)
    (by decide +kernel) (by decide +kernel) z

#print axioms receipt_2183
end CollatzConjecture.R201ReceiptsInterior11
