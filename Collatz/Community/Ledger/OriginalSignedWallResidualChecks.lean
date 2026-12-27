import Collatz.Community.Ledger.TriplingForwardBandResidual

/-! Explicit upper-branch receipts for the three successive historical
parents. Each root belongs to the published inverse search, and every
split verifies both permitted immediate predecessors. -/
namespace CollatzConjecture.OriginalSignedWallResidualChecks

abbrev B : ℕ := 663456022802914125539376776347642
abbrev C : ℕ := 645716468503018571336972385648634
abbrev D : ℕ := 628451236201783092622474348920826
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

open TriplingResidual4Witness (prunedSearch)

private theorem split_miss {b t x : ℕ} (unpaid : b<196609*x)
    (even : prunedSearch b t (2*x)=false)
    (odd : x%3=2 → prunedSearch b t ((2*x-1)/3)=false) : prunedSearch b (t+1) x=false := by
  have noFee : ¬(0<x ∧ 196609*x≤b) := fun h => (Nat.not_le_of_gt unpaid) h.2
  unfold prunedSearch
  split
  · rfl
  · by_cases h : x%3=2
    · simp [noFee,even,h,odd h]
    · simp [noFee,even,h]

/- The following bounded evaluations cover every allowed backward branch.
Splitting the tree limits the memory required by each kernel reduction. -/
private theorem missB0 : prunedSearch B 103 764301338268957072621362046352483456=false := by decide +kernel

private theorem missB1 : prunedSearch B 102 509534225512638048414241364234988970=false := by decide +kernel

private theorem missB2 : prunedSearch B 101 339689483675092032276160909489992646=false := by decide +kernel

private theorem missB3 : prunedSearch B 99 452919311566789376368214545986656860=false := by decide +kernel

private theorem missB4 : prunedSearch B 99 150973103855596458789404848662218953=false := by decide +kernel

private theorem missB5 : prunedSearch B 100 226459655783394688184107272993328430=false := split_miss (b:=B) (t:=99) (x:=226459655783394688184107272993328430) (by decide +kernel) missB3 (fun _ => missB4)

private theorem missB6 : prunedSearch B 101 113229827891697344092053636496664215=false := split_miss (b:=B) (t:=100) (x:=113229827891697344092053636496664215) (by decide +kernel) missB5 (fun h => False.elim ((by decide : 113229827891697344092053636496664215%3≠2) h))

private theorem missB7 : prunedSearch B 102 169844741837546016138080454744996323=false := split_miss (b:=B) (t:=101) (x:=169844741837546016138080454744996323) (by decide +kernel) missB2 (fun _ => missB6)

private theorem missB8 : prunedSearch B 103 254767112756319024207120682117494485=false := split_miss (b:=B) (t:=102) (x:=254767112756319024207120682117494485) (by decide +kernel) missB1 (fun _ => missB7)

private theorem missB9 : prunedSearch B 104 382150669134478536310681023176241728=false := split_miss (b:=B) (t:=103) (x:=382150669134478536310681023176241728) (by decide +kernel) missB0 (fun _ => missB8)

private theorem missB10 : prunedSearch B 105 191075334567239268155340511588120864=false := split_miss (b:=B) (t:=104) (x:=191075334567239268155340511588120864) (by decide +kernel) missB9 (fun h => False.elim ((by decide : 191075334567239268155340511588120864%3≠2) h))

private theorem missB11 : prunedSearch B 99 4076273804101104387313930913879911744=false := by decide +kernel

private theorem missB12 : prunedSearch B 99 1358757934700368129104643637959970581=false := by decide +kernel

private theorem missB13 : prunedSearch B 100 2038136902050552193656965456939955872=false := split_miss (b:=B) (t:=99) (x:=2038136902050552193656965456939955872) (by decide +kernel) missB11 (fun _ => missB12)

private theorem missB14 : prunedSearch B 101 1019068451025276096828482728469977936=false := split_miss (b:=B) (t:=100) (x:=1019068451025276096828482728469977936) (by decide +kernel) missB13 (fun h => False.elim ((by decide : 1019068451025276096828482728469977936%3≠2) h))

private theorem missB15 : prunedSearch B 101 339689483675092032276160909489992645=false := by decide +kernel

private theorem missB16 : prunedSearch B 102 509534225512638048414241364234988968=false := split_miss (b:=B) (t:=101) (x:=509534225512638048414241364234988968) (by decide +kernel) missB14 (fun _ => missB15)

private theorem missB17 : prunedSearch B 103 254767112756319024207120682117494484=false := split_miss (b:=B) (t:=102) (x:=254767112756319024207120682117494484) (by decide +kernel) missB16 (fun h => False.elim ((by decide : 254767112756319024207120682117494484%3≠2) h))

private theorem missB18 : prunedSearch B 100 679378967350184064552321818979985288=false := by decide +kernel

private theorem missB19 : prunedSearch B 98 905838623133578752736429091973313716=false := by decide +kernel

private theorem missB20 : prunedSearch B 98 301946207711192917578809697324437905=false := by decide +kernel

private theorem missB21 : prunedSearch B 99 452919311566789376368214545986656858=false := split_miss (b:=B) (t:=98) (x:=452919311566789376368214545986656858) (by decide +kernel) missB19 (fun _ => missB20)

private theorem missB22 : prunedSearch B 100 226459655783394688184107272993328429=false := split_miss (b:=B) (t:=99) (x:=226459655783394688184107272993328429) (by decide +kernel) missB21 (fun h => False.elim ((by decide : 226459655783394688184107272993328429%3≠2) h))

private theorem missB23 : prunedSearch B 101 339689483675092032276160909489992644=false := split_miss (b:=B) (t:=100) (x:=339689483675092032276160909489992644) (by decide +kernel) missB18 (fun _ => missB22)

private theorem missB24 : prunedSearch B 102 169844741837546016138080454744996322=false := split_miss (b:=B) (t:=101) (x:=169844741837546016138080454744996322) (by decide +kernel) missB23 (fun h => False.elim ((by decide : 169844741837546016138080454744996322%3≠2) h))

private theorem missB25 : prunedSearch B 102 56614913945848672046026818248332107=false := by decide +kernel

private theorem missB26 : prunedSearch B 103 84922370918773008069040227372498161=false := split_miss (b:=B) (t:=102) (x:=84922370918773008069040227372498161) (by decide +kernel) missB24 (fun _ => missB25)

private theorem missB27 : prunedSearch B 104 127383556378159512103560341058747242=false := split_miss (b:=B) (t:=103) (x:=127383556378159512103560341058747242) (by decide +kernel) missB17 (fun _ => missB26)

private theorem missB28 : prunedSearch B 105 63691778189079756051780170529373621=false := split_miss (b:=B) (t:=104) (x:=63691778189079756051780170529373621) (by decide +kernel) missB27 (fun h => False.elim ((by decide : 63691778189079756051780170529373621%3≠2) h))

private theorem missB29 : prunedSearch B 106 95537667283619634077670255794060432=false := split_miss (b:=B) (t:=105) (x:=95537667283619634077670255794060432) (by decide +kernel) missB10 (fun _ => missB28)

private theorem missB30 : prunedSearch B 107 47768833641809817038835127897030216=false := split_miss (b:=B) (t:=106) (x:=47768833641809817038835127897030216) (by decide +kernel) missB29 (fun h => False.elim ((by decide : 47768833641809817038835127897030216%3≠2) h))

private theorem missB31 : prunedSearch B 107 15922944547269939012945042632343405=false := by decide +kernel

private theorem missB32 : prunedSearch B 108 23884416820904908519417563948515108=false := split_miss (b:=B) (t:=107) (x:=23884416820904908519417563948515108) (by decide +kernel) missB30 (fun _ => missB31)

private theorem missB33 : prunedSearch B 109 11942208410452454259708781974257554=false := split_miss (b:=B) (t:=108) (x:=11942208410452454259708781974257554) (by decide +kernel) missB32 (fun h => False.elim ((by decide : 11942208410452454259708781974257554%3≠2) h))

private theorem missB34 : prunedSearch B 100 2038136902050552193656965456939955712=false := by decide +kernel

private theorem missB35 : prunedSearch B 100 679378967350184064552321818979985237=false := by decide +kernel

private theorem missB36 : prunedSearch B 101 1019068451025276096828482728469977856=false := split_miss (b:=B) (t:=100) (x:=1019068451025276096828482728469977856) (by decide +kernel) missB34 (fun _ => missB35)

private theorem missB37 : prunedSearch B 102 509534225512638048414241364234988928=false := split_miss (b:=B) (t:=101) (x:=509534225512638048414241364234988928) (by decide +kernel) missB36 (fun h => False.elim ((by decide : 509534225512638048414241364234988928%3≠2) h))

private theorem missB38 : prunedSearch B 102 169844741837546016138080454744996309=false := by decide +kernel

private theorem missB39 : prunedSearch B 103 254767112756319024207120682117494464=false := split_miss (b:=B) (t:=102) (x:=254767112756319024207120682117494464) (by decide +kernel) missB37 (fun _ => missB38)

private theorem missB40 : prunedSearch B 104 127383556378159512103560341058747232=false := split_miss (b:=B) (t:=103) (x:=127383556378159512103560341058747232) (by decide +kernel) missB39 (fun h => False.elim ((by decide : 127383556378159512103560341058747232%3≠2) h))

private theorem missB41 : prunedSearch B 99 1358757934700368129104643637959970464=false := by decide +kernel

private theorem missB42 : prunedSearch B 97 1811677246267157505472858183946627284=false := by decide +kernel

private theorem missB43 : prunedSearch B 97 603892415422385835157619394648875761=false := by decide +kernel

private theorem missB44 : prunedSearch B 98 905838623133578752736429091973313642=false := split_miss (b:=B) (t:=97) (x:=905838623133578752736429091973313642) (by decide +kernel) missB42 (fun _ => missB43)

private theorem missB45 : prunedSearch B 99 452919311566789376368214545986656821=false := split_miss (b:=B) (t:=98) (x:=452919311566789376368214545986656821) (by decide +kernel) missB44 (fun h => False.elim ((by decide : 452919311566789376368214545986656821%3≠2) h))

private theorem missB46 : prunedSearch B 100 679378967350184064552321818979985232=false := split_miss (b:=B) (t:=99) (x:=679378967350184064552321818979985232) (by decide +kernel) missB41 (fun _ => missB45)

private theorem missB47 : prunedSearch B 101 339689483675092032276160909489992616=false := split_miss (b:=B) (t:=100) (x:=339689483675092032276160909489992616) (by decide +kernel) missB46 (fun h => False.elim ((by decide : 339689483675092032276160909489992616%3≠2) h))

private theorem missB48 : prunedSearch B 101 113229827891697344092053636496664205=false := by decide +kernel

private theorem missB49 : prunedSearch B 102 169844741837546016138080454744996308=false := split_miss (b:=B) (t:=101) (x:=169844741837546016138080454744996308) (by decide +kernel) missB47 (fun _ => missB48)

private theorem missB50 : prunedSearch B 103 84922370918773008069040227372498154=false := split_miss (b:=B) (t:=102) (x:=84922370918773008069040227372498154) (by decide +kernel) missB49 (fun h => False.elim ((by decide : 84922370918773008069040227372498154%3≠2) h))

private theorem missB51 : prunedSearch B 100 226459655783394688184107272993328408=false := by decide +kernel

private theorem missB52 : prunedSearch B 97 603892415422385835157619394648875752=false := by decide +kernel

private theorem missB53 : prunedSearch B 97 201297471807461945052539798216291917=false := by decide +kernel

private theorem missB54 : prunedSearch B 98 301946207711192917578809697324437876=false := split_miss (b:=B) (t:=97) (x:=301946207711192917578809697324437876) (by decide +kernel) missB52 (fun _ => missB53)

private theorem missB55 : prunedSearch B 99 150973103855596458789404848662218938=false := split_miss (b:=B) (t:=98) (x:=150973103855596458789404848662218938) (by decide +kernel) missB54 (fun h => False.elim ((by decide : 150973103855596458789404848662218938%3≠2) h))

private theorem missB56 : prunedSearch B 99 50324367951865486263134949554072979=false := by decide +kernel

private theorem missB57 : prunedSearch B 100 75486551927798229394702424331109469=false := split_miss (b:=B) (t:=99) (x:=75486551927798229394702424331109469) (by decide +kernel) missB55 (fun _ => missB56)

private theorem missB58 : prunedSearch B 101 113229827891697344092053636496664204=false := split_miss (b:=B) (t:=100) (x:=113229827891697344092053636496664204) (by decide +kernel) missB51 (fun _ => missB57)

private theorem missB59 : prunedSearch B 102 56614913945848672046026818248332102=false := split_miss (b:=B) (t:=101) (x:=56614913945848672046026818248332102) (by decide +kernel) missB58 (fun h => False.elim ((by decide : 56614913945848672046026818248332102%3≠2) h))

private theorem missB60 : prunedSearch B 98 301946207711192917578809697324437872=false := by decide +kernel

private theorem missB61 : prunedSearch B 97 201297471807461945052539798216291914=false := by decide +kernel

private theorem missB62 : prunedSearch B 96 134198314538307963368359865477527942=false := by decide +kernel

private theorem missB63 : prunedSearch B 95 89465543025538642245573243651685294=false := by decide +kernel

private theorem missB64 : prunedSearch B 94 59643695350359094830382162434456862=false := by decide +kernel

private theorem missB65 : prunedSearch B 91 159049854267624252881019099825218296=false := by decide +kernel

private theorem missB66 : prunedSearch B 91 53016618089208084293673033275072765=false := by decide +kernel

private theorem missB67 : prunedSearch B 92 79524927133812126440509549912609148=false := split_miss (b:=B) (t:=91) (x:=79524927133812126440509549912609148) (by decide +kernel) missB65 (fun _ => missB66)

private theorem missB68 : prunedSearch B 93 39762463566906063220254774956304574=false := split_miss (b:=B) (t:=92) (x:=39762463566906063220254774956304574) (by decide +kernel) missB67 (fun h => False.elim ((by decide : 39762463566906063220254774956304574%3≠2) h))

private theorem missB69 : prunedSearch B 93 13254154522302021073418258318768191=false := by decide +kernel

private theorem missB70 : prunedSearch B 94 19881231783453031610127387478152287=false := split_miss (b:=B) (t:=93) (x:=19881231783453031610127387478152287) (by decide +kernel) missB68 (fun _ => missB69)

private theorem missB71 : prunedSearch B 95 29821847675179547415191081217228431=false := split_miss (b:=B) (t:=94) (x:=29821847675179547415191081217228431) (by decide +kernel) missB64 (fun _ => missB70)

private theorem missB72 : prunedSearch B 96 44732771512769321122786621825842647=false := split_miss (b:=B) (t:=95) (x:=44732771512769321122786621825842647) (by decide +kernel) missB63 (fun _ => missB71)

private theorem missB73 : prunedSearch B 97 67099157269153981684179932738763971=false := split_miss (b:=B) (t:=96) (x:=67099157269153981684179932738763971) (by decide +kernel) missB62 (fun _ => missB72)

private theorem missB74 : prunedSearch B 98 100648735903730972526269899108145957=false := split_miss (b:=B) (t:=97) (x:=100648735903730972526269899108145957) (by decide +kernel) missB61 (fun _ => missB73)

private theorem missB75 : prunedSearch B 99 150973103855596458789404848662218936=false := split_miss (b:=B) (t:=98) (x:=150973103855596458789404848662218936) (by decide +kernel) missB60 (fun _ => missB74)

private theorem missB76 : prunedSearch B 100 75486551927798229394702424331109468=false := split_miss (b:=B) (t:=99) (x:=75486551927798229394702424331109468) (by decide +kernel) missB75 (fun h => False.elim ((by decide : 75486551927798229394702424331109468%3≠2) h))

private theorem missB77 : prunedSearch B 98 100648735903730972526269899108145956=false := by decide +kernel

private theorem missB78 : prunedSearch B 97 67099157269153981684179932738763970=false := by decide +kernel

private theorem missB79 : prunedSearch B 96 44732771512769321122786621825842646=false := by decide +kernel

private theorem missB80 : prunedSearch B 95 29821847675179547415191081217228430=false := by decide +kernel

private theorem missB81 : prunedSearch B 92 79524927133812126440509549912609144=false := by decide +kernel

private theorem missB82 : prunedSearch B 92 26508309044604042146836516637536381=false := by decide +kernel

private theorem missB83 : prunedSearch B 93 39762463566906063220254774956304572=false := split_miss (b:=B) (t:=92) (x:=39762463566906063220254774956304572) (by decide +kernel) missB81 (fun _ => missB82)

private theorem missB84 : prunedSearch B 94 19881231783453031610127387478152286=false := split_miss (b:=B) (t:=93) (x:=19881231783453031610127387478152286) (by decide +kernel) missB83 (fun h => False.elim ((by decide : 19881231783453031610127387478152286%3≠2) h))

private theorem missB85 : prunedSearch B 94 6627077261151010536709129159384095=false := by decide +kernel

private theorem missB86 : prunedSearch B 95 9940615891726515805063693739076143=false := split_miss (b:=B) (t:=94) (x:=9940615891726515805063693739076143) (by decide +kernel) missB84 (fun _ => missB85)

private theorem missB87 : prunedSearch B 96 14910923837589773707595540608614215=false := split_miss (b:=B) (t:=95) (x:=14910923837589773707595540608614215) (by decide +kernel) missB80 (fun _ => missB86)

private theorem missB88 : prunedSearch B 97 22366385756384660561393310912921323=false := split_miss (b:=B) (t:=96) (x:=22366385756384660561393310912921323) (by decide +kernel) missB79 (fun _ => missB87)

private theorem missB89 : prunedSearch B 98 33549578634576990842089966369381985=false := split_miss (b:=B) (t:=97) (x:=33549578634576990842089966369381985) (by decide +kernel) missB78 (fun _ => missB88)

private theorem missB90 : prunedSearch B 99 50324367951865486263134949554072978=false := split_miss (b:=B) (t:=98) (x:=50324367951865486263134949554072978) (by decide +kernel) missB77 (fun _ => missB89)

private theorem missB91 : prunedSearch B 100 25162183975932743131567474777036489=false := split_miss (b:=B) (t:=99) (x:=25162183975932743131567474777036489) (by decide +kernel) missB90 (fun h => False.elim ((by decide : 25162183975932743131567474777036489%3≠2) h))

private theorem missB92 : prunedSearch B 101 37743275963899114697351212165554734=false := split_miss (b:=B) (t:=100) (x:=37743275963899114697351212165554734) (by decide +kernel) missB76 (fun _ => missB91)

private theorem missB93 : prunedSearch B 102 18871637981949557348675606082777367=false := split_miss (b:=B) (t:=101) (x:=18871637981949557348675606082777367) (by decide +kernel) missB92 (fun h => False.elim ((by decide : 18871637981949557348675606082777367%3≠2) h))

private theorem missB94 : prunedSearch B 103 28307456972924336023013409124166051=false := split_miss (b:=B) (t:=102) (x:=28307456972924336023013409124166051) (by decide +kernel) missB59 (fun _ => missB93)

private theorem missB95 : prunedSearch B 104 42461185459386504034520113686249077=false := split_miss (b:=B) (t:=103) (x:=42461185459386504034520113686249077) (by decide +kernel) missB50 (fun _ => missB94)

private theorem missB96 : prunedSearch B 105 63691778189079756051780170529373616=false := split_miss (b:=B) (t:=104) (x:=63691778189079756051780170529373616) (by decide +kernel) missB40 (fun _ => missB95)

private theorem missB97 : prunedSearch B 106 31845889094539878025890085264686808=false := split_miss (b:=B) (t:=105) (x:=31845889094539878025890085264686808) (by decide +kernel) missB96 (fun h => False.elim ((by decide : 31845889094539878025890085264686808%3≠2) h))

private theorem missB98 : prunedSearch B 98 2717515869400736258209287275919940864=false := by decide +kernel

private theorem missB99 : prunedSearch B 97 1811677246267157505472858183946627242=false := by decide +kernel

private theorem missB100 : prunedSearch B 96 1207784830844771670315238789297751494=false := by decide +kernel

private theorem missB101 : prunedSearch B 95 805189887229847780210159192865167662=false := by decide +kernel

private theorem missB102 : prunedSearch B 94 536793258153231853473439461910111774=false := by decide +kernel

private theorem missB103 : prunedSearch B 93 357862172102154568982292974606741182=false := by decide +kernel

private theorem missB104 : prunedSearch B 93 119287390700718189660764324868913727=false := by decide +kernel

private theorem missB105 : prunedSearch B 94 178931086051077284491146487303370591=false := split_miss (b:=B) (t:=93) (x:=178931086051077284491146487303370591) (by decide +kernel) missB103 (fun _ => missB104)

private theorem missB106 : prunedSearch B 95 268396629076615926736719730955055887=false := split_miss (b:=B) (t:=94) (x:=268396629076615926736719730955055887) (by decide +kernel) missB102 (fun _ => missB105)

private theorem missB107 : prunedSearch B 96 402594943614923890105079596432583831=false := split_miss (b:=B) (t:=95) (x:=402594943614923890105079596432583831) (by decide +kernel) missB101 (fun _ => missB106)

private theorem missB108 : prunedSearch B 97 603892415422385835157619394648875747=false := split_miss (b:=B) (t:=96) (x:=603892415422385835157619394648875747) (by decide +kernel) missB100 (fun _ => missB107)

private theorem missB109 : prunedSearch B 98 905838623133578752736429091973313621=false := split_miss (b:=B) (t:=97) (x:=905838623133578752736429091973313621) (by decide +kernel) missB99 (fun _ => missB108)

private theorem missB110 : prunedSearch B 99 1358757934700368129104643637959970432=false := split_miss (b:=B) (t:=98) (x:=1358757934700368129104643637959970432) (by decide +kernel) missB98 (fun _ => missB109)

private theorem missB111 : prunedSearch B 100 679378967350184064552321818979985216=false := split_miss (b:=B) (t:=99) (x:=679378967350184064552321818979985216) (by decide +kernel) missB110 (fun h => False.elim ((by decide : 679378967350184064552321818979985216%3≠2) h))

private theorem missB112 : prunedSearch B 98 905838623133578752736429091973313620=false := by decide +kernel

private theorem missB113 : prunedSearch B 97 603892415422385835157619394648875746=false := by decide +kernel

private theorem missB114 : prunedSearch B 96 402594943614923890105079596432583830=false := by decide +kernel

private theorem missB115 : prunedSearch B 95 268396629076615926736719730955055886=false := by decide +kernel

private theorem missB116 : prunedSearch B 95 89465543025538642245573243651685295=false := by decide +kernel

private theorem missB117 : prunedSearch B 96 134198314538307963368359865477527943=false := split_miss (b:=B) (t:=95) (x:=134198314538307963368359865477527943) (by decide +kernel) missB115 (fun _ => missB116)

private theorem missB118 : prunedSearch B 97 201297471807461945052539798216291915=false := split_miss (b:=B) (t:=96) (x:=201297471807461945052539798216291915) (by decide +kernel) missB114 (fun _ => missB117)

private theorem missB119 : prunedSearch B 98 301946207711192917578809697324437873=false := split_miss (b:=B) (t:=97) (x:=301946207711192917578809697324437873) (by decide +kernel) missB113 (fun _ => missB118)

private theorem missB120 : prunedSearch B 99 452919311566789376368214545986656810=false := split_miss (b:=B) (t:=98) (x:=452919311566789376368214545986656810) (by decide +kernel) missB112 (fun _ => missB119)

private theorem missB121 : prunedSearch B 100 226459655783394688184107272993328405=false := split_miss (b:=B) (t:=99) (x:=226459655783394688184107272993328405) (by decide +kernel) missB120 (fun h => False.elim ((by decide : 226459655783394688184107272993328405%3≠2) h))

private theorem missB122 : prunedSearch B 101 339689483675092032276160909489992608=false := split_miss (b:=B) (t:=100) (x:=339689483675092032276160909489992608) (by decide +kernel) missB111 (fun _ => missB121)

private theorem missB123 : prunedSearch B 102 169844741837546016138080454744996304=false := split_miss (b:=B) (t:=101) (x:=169844741837546016138080454744996304) (by decide +kernel) missB122 (fun h => False.elim ((by decide : 169844741837546016138080454744996304%3≠2) h))

private theorem missB124 : prunedSearch B 102 56614913945848672046026818248332101=false := by decide +kernel

private theorem missB125 : prunedSearch B 103 84922370918773008069040227372498152=false := split_miss (b:=B) (t:=102) (x:=84922370918773008069040227372498152) (by decide +kernel) missB123 (fun _ => missB124)

private theorem missB126 : prunedSearch B 104 42461185459386504034520113686249076=false := split_miss (b:=B) (t:=103) (x:=42461185459386504034520113686249076) (by decide +kernel) missB125 (fun h => False.elim ((by decide : 42461185459386504034520113686249076%3≠2) h))

private theorem missB127 : prunedSearch B 99 452919311566789376368214545986656800=false := by decide +kernel

private theorem missB128 : prunedSearch B 99 150973103855596458789404848662218933=false := by decide +kernel

private theorem missB129 : prunedSearch B 100 226459655783394688184107272993328400=false := split_miss (b:=B) (t:=99) (x:=226459655783394688184107272993328400) (by decide +kernel) missB127 (fun _ => missB128)

private theorem missB130 : prunedSearch B 101 113229827891697344092053636496664200=false := split_miss (b:=B) (t:=100) (x:=113229827891697344092053636496664200) (by decide +kernel) missB129 (fun h => False.elim ((by decide : 113229827891697344092053636496664200%3≠2) h))

private theorem missB131 : prunedSearch B 97 603892415422385835157619394648875728=false := by decide +kernel

private theorem missB132 : prunedSearch B 96 402594943614923890105079596432583818=false := by decide +kernel

private theorem missB133 : prunedSearch B 94 536793258153231853473439461910111756=false := by decide +kernel

private theorem missB134 : prunedSearch B 93 357862172102154568982292974606741170=false := by decide +kernel

private theorem missB135 : prunedSearch B 93 119287390700718189660764324868913723=false := by decide +kernel

private theorem missB136 : prunedSearch B 94 178931086051077284491146487303370585=false := split_miss (b:=B) (t:=93) (x:=178931086051077284491146487303370585) (by decide +kernel) missB134 (fun _ => missB135)

private theorem missB137 : prunedSearch B 95 268396629076615926736719730955055878=false := split_miss (b:=B) (t:=94) (x:=268396629076615926736719730955055878) (by decide +kernel) missB133 (fun _ => missB136)

private theorem missB138 : prunedSearch B 96 134198314538307963368359865477527939=false := split_miss (b:=B) (t:=95) (x:=134198314538307963368359865477527939) (by decide +kernel) missB137 (fun h => False.elim ((by decide : 134198314538307963368359865477527939%3≠2) h))

private theorem missB139 : prunedSearch B 97 201297471807461945052539798216291909=false := split_miss (b:=B) (t:=96) (x:=201297471807461945052539798216291909) (by decide +kernel) missB132 (fun _ => missB138)

private theorem missB140 : prunedSearch B 98 301946207711192917578809697324437864=false := split_miss (b:=B) (t:=97) (x:=301946207711192917578809697324437864) (by decide +kernel) missB131 (fun _ => missB139)

private theorem missB141 : prunedSearch B 99 150973103855596458789404848662218932=false := split_miss (b:=B) (t:=98) (x:=150973103855596458789404848662218932) (by decide +kernel) missB140 (fun h => False.elim ((by decide : 150973103855596458789404848662218932%3≠2) h))

private theorem missB142 : prunedSearch B 99 50324367951865486263134949554072977=false := by decide +kernel

private theorem missB143 : prunedSearch B 100 75486551927798229394702424331109466=false := split_miss (b:=B) (t:=99) (x:=75486551927798229394702424331109466) (by decide +kernel) missB141 (fun _ => missB142)

private theorem missB144 : prunedSearch B 101 37743275963899114697351212165554733=false := split_miss (b:=B) (t:=100) (x:=37743275963899114697351212165554733) (by decide +kernel) missB143 (fun h => False.elim ((by decide : 37743275963899114697351212165554733%3≠2) h))

private theorem missB145 : prunedSearch B 102 56614913945848672046026818248332100=false := split_miss (b:=B) (t:=101) (x:=56614913945848672046026818248332100) (by decide +kernel) missB130 (fun _ => missB144)

private theorem missB146 : prunedSearch B 103 28307456972924336023013409124166050=false := split_miss (b:=B) (t:=102) (x:=28307456972924336023013409124166050) (by decide +kernel) missB145 (fun h => False.elim ((by decide : 28307456972924336023013409124166050%3≠2) h))

private theorem missB147 : prunedSearch B 103 9435818990974778674337803041388683=false := by decide +kernel

private theorem missB148 : prunedSearch B 104 14153728486462168011506704562083025=false := split_miss (b:=B) (t:=103) (x:=14153728486462168011506704562083025) (by decide +kernel) missB146 (fun _ => missB147)

private theorem missB149 : prunedSearch B 105 21230592729693252017260056843124538=false := split_miss (b:=B) (t:=104) (x:=21230592729693252017260056843124538) (by decide +kernel) missB126 (fun _ => missB148)

private theorem missB150 : prunedSearch B 106 10615296364846626008630028421562269=false := split_miss (b:=B) (t:=105) (x:=10615296364846626008630028421562269) (by decide +kernel) missB149 (fun h => False.elim ((by decide : 10615296364846626008630028421562269%3≠2) h))

private theorem missB151 : prunedSearch B 107 15922944547269939012945042632343404=false := split_miss (b:=B) (t:=106) (x:=15922944547269939012945042632343404) (by decide +kernel) missB97 (fun _ => missB150)

private theorem missB152 : prunedSearch B 108 7961472273634969506472521316171702=false := split_miss (b:=B) (t:=107) (x:=7961472273634969506472521316171702) (by decide +kernel) missB151 (fun h => False.elim ((by decide : 7961472273634969506472521316171702%3≠2) h))

private theorem missB153 : prunedSearch B 108 2653824091211656502157507105390567=false := by decide +kernel

private theorem missB154 : prunedSearch B 109 3980736136817484753236260658085851=false := split_miss (b:=B) (t:=108) (x:=3980736136817484753236260658085851) (by decide +kernel) missB152 (fun _ => missB153)

private theorem missB155 : prunedSearch B 110 5971104205226227129854390987128777=false := split_miss (b:=B) (t:=109) (x:=5971104205226227129854390987128777) (by decide +kernel) missB33 (fun _ => missB154)

private theorem missC0 : prunedSearch C 102 743865371715477394180192188267226240=false := by decide +kernel

private theorem missC1 : prunedSearch C 101 495910247810318262786794792178150826=false := by decide +kernel

private theorem missC2 : prunedSearch C 98 1322427327494182034098119445808402200=false := by decide +kernel

private theorem missC3 : prunedSearch C 98 440809109164727344699373148602800733=false := by decide +kernel

private theorem missC4 : prunedSearch C 99 661213663747091017049059722904201100=false := split_miss (b:=C) (t:=98) (x:=661213663747091017049059722904201100) (by decide +kernel) missC2 (fun _ => missC3)

private theorem missC5 : prunedSearch C 100 330606831873545508524529861452100550=false := split_miss (b:=C) (t:=99) (x:=330606831873545508524529861452100550) (by decide +kernel) missC4 (fun h => False.elim ((by decide : 330606831873545508524529861452100550%3≠2) h))

private theorem missC6 : prunedSearch C 98 440809109164727344699373148602800732=false := by decide +kernel

private theorem missC7 : prunedSearch C 97 293872739443151563132915432401867154=false := by decide +kernel

private theorem missC8 : prunedSearch C 97 97957579814383854377638477467289051=false := by decide +kernel

private theorem missC9 : prunedSearch C 98 146936369721575781566457716200933577=false := split_miss (b:=C) (t:=97) (x:=146936369721575781566457716200933577) (by decide +kernel) missC7 (fun _ => missC8)

private theorem missC10 : prunedSearch C 99 220404554582363672349686574301400366=false := split_miss (b:=C) (t:=98) (x:=220404554582363672349686574301400366) (by decide +kernel) missC6 (fun _ => missC9)

private theorem missC11 : prunedSearch C 100 110202277291181836174843287150700183=false := split_miss (b:=C) (t:=99) (x:=110202277291181836174843287150700183) (by decide +kernel) missC10 (fun h => False.elim ((by decide : 110202277291181836174843287150700183%3≠2) h))

private theorem missC12 : prunedSearch C 101 165303415936772754262264930726050275=false := split_miss (b:=C) (t:=100) (x:=165303415936772754262264930726050275) (by decide +kernel) missC5 (fun _ => missC11)

private theorem missC13 : prunedSearch C 102 247955123905159131393397396089075413=false := split_miss (b:=C) (t:=101) (x:=247955123905159131393397396089075413) (by decide +kernel) missC1 (fun _ => missC12)

private theorem missC14 : prunedSearch C 103 371932685857738697090096094133613120=false := split_miss (b:=C) (t:=102) (x:=371932685857738697090096094133613120) (by decide +kernel) missC0 (fun _ => missC13)

private theorem missC15 : prunedSearch C 104 185966342928869348545048047066806560=false := split_miss (b:=C) (t:=103) (x:=185966342928869348545048047066806560) (by decide +kernel) missC14 (fun h => False.elim ((by decide : 185966342928869348545048047066806560%3≠2) h))

private theorem missC16 : prunedSearch C 102 247955123905159131393397396089075412=false := by decide +kernel

private theorem missC17 : prunedSearch C 99 661213663747091017049059722904201096=false := by decide +kernel

private theorem missC18 : prunedSearch C 99 220404554582363672349686574301400365=false := by decide +kernel

private theorem missC19 : prunedSearch C 100 330606831873545508524529861452100548=false := split_miss (b:=C) (t:=99) (x:=330606831873545508524529861452100548) (by decide +kernel) missC17 (fun _ => missC18)

private theorem missC20 : prunedSearch C 101 165303415936772754262264930726050274=false := split_miss (b:=C) (t:=100) (x:=165303415936772754262264930726050274) (by decide +kernel) missC19 (fun h => False.elim ((by decide : 165303415936772754262264930726050274%3≠2) h))

private theorem missC21 : prunedSearch C 101 55101138645590918087421643575350091=false := by decide +kernel

private theorem missC22 : prunedSearch C 102 82651707968386377131132465363025137=false := split_miss (b:=C) (t:=101) (x:=82651707968386377131132465363025137) (by decide +kernel) missC20 (fun _ => missC21)

private theorem missC23 : prunedSearch C 103 123977561952579565696698698044537706=false := split_miss (b:=C) (t:=102) (x:=123977561952579565696698698044537706) (by decide +kernel) missC16 (fun _ => missC22)

private theorem missC24 : prunedSearch C 104 61988780976289782848349349022268853=false := split_miss (b:=C) (t:=103) (x:=61988780976289782848349349022268853) (by decide +kernel) missC23 (fun h => False.elim ((by decide : 61988780976289782848349349022268853%3≠2) h))

private theorem missC25 : prunedSearch C 105 92983171464434674272524023533403280=false := split_miss (b:=C) (t:=104) (x:=92983171464434674272524023533403280) (by decide +kernel) missC15 (fun _ => missC24)

private theorem missC26 : prunedSearch C 106 46491585732217337136262011766701640=false := split_miss (b:=C) (t:=105) (x:=46491585732217337136262011766701640) (by decide +kernel) missC25 (fun h => False.elim ((by decide : 46491585732217337136262011766701640%3≠2) h))

private theorem missC27 : prunedSearch C 106 15497195244072445712087337255567213=false := by decide +kernel

private theorem missC28 : prunedSearch C 107 23245792866108668568131005883350820=false := split_miss (b:=C) (t:=106) (x:=23245792866108668568131005883350820) (by decide +kernel) missC26 (fun _ => missC27)

private theorem missC29 : prunedSearch C 108 11622896433054334284065502941675410=false := split_miss (b:=C) (t:=107) (x:=11622896433054334284065502941675410) (by decide +kernel) missC28 (fun h => False.elim ((by decide : 11622896433054334284065502941675410%3≠2) h))

private theorem missC30 : prunedSearch C 99 1983640991241273051147179168712603136=false := by decide +kernel

private theorem missC31 : prunedSearch C 99 661213663747091017049059722904201045=false := by decide +kernel

private theorem missC32 : prunedSearch C 100 991820495620636525573589584356301568=false := split_miss (b:=C) (t:=99) (x:=991820495620636525573589584356301568) (by decide +kernel) missC30 (fun _ => missC31)

private theorem missC33 : prunedSearch C 101 495910247810318262786794792178150784=false := split_miss (b:=C) (t:=100) (x:=495910247810318262786794792178150784) (by decide +kernel) missC32 (fun h => False.elim ((by decide : 495910247810318262786794792178150784%3≠2) h))

private theorem missC34 : prunedSearch C 101 165303415936772754262264930726050261=false := by decide +kernel

private theorem missC35 : prunedSearch C 102 247955123905159131393397396089075392=false := split_miss (b:=C) (t:=101) (x:=247955123905159131393397396089075392) (by decide +kernel) missC33 (fun _ => missC34)

private theorem missC36 : prunedSearch C 103 123977561952579565696698698044537696=false := split_miss (b:=C) (t:=102) (x:=123977561952579565696698698044537696) (by decide +kernel) missC35 (fun h => False.elim ((by decide : 123977561952579565696698698044537696%3≠2) h))

private theorem missC37 : prunedSearch C 98 1322427327494182034098119445808402080=false := by decide +kernel

private theorem missC38 : prunedSearch C 96 1763236436658909378797492594411202772=false := by decide +kernel

private theorem missC39 : prunedSearch C 96 587745478886303126265830864803734257=false := by decide +kernel

private theorem missC40 : prunedSearch C 97 881618218329454689398746297205601386=false := split_miss (b:=C) (t:=96) (x:=881618218329454689398746297205601386) (by decide +kernel) missC38 (fun _ => missC39)

private theorem missC41 : prunedSearch C 98 440809109164727344699373148602800693=false := split_miss (b:=C) (t:=97) (x:=440809109164727344699373148602800693) (by decide +kernel) missC40 (fun h => False.elim ((by decide : 440809109164727344699373148602800693%3≠2) h))

private theorem missC42 : prunedSearch C 99 661213663747091017049059722904201040=false := split_miss (b:=C) (t:=98) (x:=661213663747091017049059722904201040) (by decide +kernel) missC37 (fun _ => missC41)

private theorem missC43 : prunedSearch C 100 330606831873545508524529861452100520=false := split_miss (b:=C) (t:=99) (x:=330606831873545508524529861452100520) (by decide +kernel) missC42 (fun h => False.elim ((by decide : 330606831873545508524529861452100520%3≠2) h))

private theorem missC44 : prunedSearch C 100 110202277291181836174843287150700173=false := by decide +kernel

private theorem missC45 : prunedSearch C 101 165303415936772754262264930726050260=false := split_miss (b:=C) (t:=100) (x:=165303415936772754262264930726050260) (by decide +kernel) missC43 (fun _ => missC44)

private theorem missC46 : prunedSearch C 102 82651707968386377131132465363025130=false := split_miss (b:=C) (t:=101) (x:=82651707968386377131132465363025130) (by decide +kernel) missC45 (fun h => False.elim ((by decide : 82651707968386377131132465363025130%3≠2) h))

private theorem missC47 : prunedSearch C 97 881618218329454689398746297205601376=false := by decide +kernel

private theorem missC48 : prunedSearch C 96 587745478886303126265830864803734250=false := by decide +kernel

private theorem missC49 : prunedSearch C 96 195915159628767708755276954934578083=false := by decide +kernel

private theorem missC50 : prunedSearch C 97 293872739443151563132915432401867125=false := split_miss (b:=C) (t:=96) (x:=293872739443151563132915432401867125) (by decide +kernel) missC48 (fun _ => missC49)

private theorem missC51 : prunedSearch C 98 440809109164727344699373148602800688=false := split_miss (b:=C) (t:=97) (x:=440809109164727344699373148602800688) (by decide +kernel) missC47 (fun _ => missC50)

private theorem missC52 : prunedSearch C 99 220404554582363672349686574301400344=false := split_miss (b:=C) (t:=98) (x:=220404554582363672349686574301400344) (by decide +kernel) missC51 (fun h => False.elim ((by decide : 220404554582363672349686574301400344%3≠2) h))

private theorem missC53 : prunedSearch C 99 73468184860787890783228858100466781=false := by decide +kernel

private theorem missC54 : prunedSearch C 100 110202277291181836174843287150700172=false := split_miss (b:=C) (t:=99) (x:=110202277291181836174843287150700172) (by decide +kernel) missC52 (fun _ => missC53)

private theorem missC55 : prunedSearch C 101 55101138645590918087421643575350086=false := split_miss (b:=C) (t:=100) (x:=55101138645590918087421643575350086) (by decide +kernel) missC54 (fun h => False.elim ((by decide : 55101138645590918087421643575350086%3≠2) h))

private theorem missC56 : prunedSearch C 101 18367046215196972695807214525116695=false := by decide +kernel

private theorem missC57 : prunedSearch C 102 27550569322795459043710821787675043=false := split_miss (b:=C) (t:=101) (x:=27550569322795459043710821787675043) (by decide +kernel) missC55 (fun _ => missC56)

private theorem missC58 : prunedSearch C 103 41325853984193188565566232681512565=false := split_miss (b:=C) (t:=102) (x:=41325853984193188565566232681512565) (by decide +kernel) missC46 (fun _ => missC57)

private theorem missC59 : prunedSearch C 104 61988780976289782848349349022268848=false := split_miss (b:=C) (t:=103) (x:=61988780976289782848349349022268848) (by decide +kernel) missC36 (fun _ => missC58)

private theorem missC60 : prunedSearch C 105 30994390488144891424174674511134424=false := split_miss (b:=C) (t:=104) (x:=30994390488144891424174674511134424) (by decide +kernel) missC59 (fun h => False.elim ((by decide : 30994390488144891424174674511134424%3≠2) h))

private theorem missC61 : prunedSearch C 99 661213663747091017049059722904201024=false := by decide +kernel

private theorem missC62 : prunedSearch C 99 220404554582363672349686574301400341=false := by decide +kernel

private theorem missC63 : prunedSearch C 100 330606831873545508524529861452100512=false := split_miss (b:=C) (t:=99) (x:=330606831873545508524529861452100512) (by decide +kernel) missC61 (fun _ => missC62)

private theorem missC64 : prunedSearch C 101 165303415936772754262264930726050256=false := split_miss (b:=C) (t:=100) (x:=165303415936772754262264930726050256) (by decide +kernel) missC63 (fun h => False.elim ((by decide : 165303415936772754262264930726050256%3≠2) h))

private theorem missC65 : prunedSearch C 101 55101138645590918087421643575350085=false := by decide +kernel

private theorem missC66 : prunedSearch C 102 82651707968386377131132465363025128=false := split_miss (b:=C) (t:=101) (x:=82651707968386377131132465363025128) (by decide +kernel) missC64 (fun _ => missC65)

private theorem missC67 : prunedSearch C 103 41325853984193188565566232681512564=false := split_miss (b:=C) (t:=102) (x:=41325853984193188565566232681512564) (by decide +kernel) missC66 (fun h => False.elim ((by decide : 41325853984193188565566232681512564%3≠2) h))

private theorem missC68 : prunedSearch C 100 110202277291181836174843287150700168=false := by decide +kernel

private theorem missC69 : prunedSearch C 97 293872739443151563132915432401867112=false := by decide +kernel

private theorem missC70 : prunedSearch C 96 195915159628767708755276954934578074=false := by decide +kernel

private theorem missC71 : prunedSearch C 94 261220212838356945007035939912770764=false := by decide +kernel

private theorem missC72 : prunedSearch C 94 87073404279452315002345313304256921=false := by decide +kernel

private theorem missC73 : prunedSearch C 95 130610106419178472503517969956385382=false := split_miss (b:=C) (t:=94) (x:=130610106419178472503517969956385382) (by decide +kernel) missC71 (fun _ => missC72)

private theorem missC74 : prunedSearch C 96 65305053209589236251758984978192691=false := split_miss (b:=C) (t:=95) (x:=65305053209589236251758984978192691) (by decide +kernel) missC73 (fun h => False.elim ((by decide : 65305053209589236251758984978192691%3≠2) h))

private theorem missC75 : prunedSearch C 97 97957579814383854377638477467289037=false := split_miss (b:=C) (t:=96) (x:=97957579814383854377638477467289037) (by decide +kernel) missC70 (fun _ => missC74)

private theorem missC76 : prunedSearch C 98 146936369721575781566457716200933556=false := split_miss (b:=C) (t:=97) (x:=146936369721575781566457716200933556) (by decide +kernel) missC69 (fun _ => missC75)

private theorem missC77 : prunedSearch C 99 73468184860787890783228858100466778=false := split_miss (b:=C) (t:=98) (x:=73468184860787890783228858100466778) (by decide +kernel) missC76 (fun h => False.elim ((by decide : 73468184860787890783228858100466778%3≠2) h))

private theorem missC78 : prunedSearch C 95 391830319257535417510553909869156144=false := by decide +kernel

private theorem missC79 : prunedSearch C 93 522440425676713890014071879825541524=false := by decide +kernel

private theorem missC80 : prunedSearch C 93 174146808558904630004690626608513841=false := by decide +kernel

private theorem missC81 : prunedSearch C 94 261220212838356945007035939912770762=false := split_miss (b:=C) (t:=93) (x:=261220212838356945007035939912770762) (by decide +kernel) missC79 (fun _ => missC80)

private theorem missC82 : prunedSearch C 95 130610106419178472503517969956385381=false := split_miss (b:=C) (t:=94) (x:=130610106419178472503517969956385381) (by decide +kernel) missC81 (fun h => False.elim ((by decide : 130610106419178472503517969956385381%3≠2) h))

private theorem missC83 : prunedSearch C 96 195915159628767708755276954934578072=false := split_miss (b:=C) (t:=95) (x:=195915159628767708755276954934578072) (by decide +kernel) missC78 (fun _ => missC82)

private theorem missC84 : prunedSearch C 97 97957579814383854377638477467289036=false := split_miss (b:=C) (t:=96) (x:=97957579814383854377638477467289036) (by decide +kernel) missC83 (fun h => False.elim ((by decide : 97957579814383854377638477467289036%3≠2) h))

private theorem missC85 : prunedSearch C 97 32652526604794618125879492489096345=false := by decide +kernel

private theorem missC86 : prunedSearch C 98 48978789907191927188819238733644518=false := split_miss (b:=C) (t:=97) (x:=48978789907191927188819238733644518) (by decide +kernel) missC84 (fun _ => missC85)

private theorem missC87 : prunedSearch C 99 24489394953595963594409619366822259=false := split_miss (b:=C) (t:=98) (x:=24489394953595963594409619366822259) (by decide +kernel) missC86 (fun h => False.elim ((by decide : 24489394953595963594409619366822259%3≠2) h))

private theorem missC88 : prunedSearch C 100 36734092430393945391614429050233389=false := split_miss (b:=C) (t:=99) (x:=36734092430393945391614429050233389) (by decide +kernel) missC77 (fun _ => missC87)

private theorem missC89 : prunedSearch C 101 55101138645590918087421643575350084=false := split_miss (b:=C) (t:=100) (x:=55101138645590918087421643575350084) (by decide +kernel) missC68 (fun _ => missC88)

private theorem missC90 : prunedSearch C 102 27550569322795459043710821787675042=false := split_miss (b:=C) (t:=101) (x:=27550569322795459043710821787675042) (by decide +kernel) missC89 (fun h => False.elim ((by decide : 27550569322795459043710821787675042%3≠2) h))

private theorem missC91 : prunedSearch C 96 587745478886303126265830864803734208=false := by decide +kernel

private theorem missC92 : prunedSearch C 95 391830319257535417510553909869156138=false := by decide +kernel

private theorem missC93 : prunedSearch C 95 130610106419178472503517969956385379=false := by decide +kernel

private theorem missC94 : prunedSearch C 96 195915159628767708755276954934578069=false := split_miss (b:=C) (t:=95) (x:=195915159628767708755276954934578069) (by decide +kernel) missC92 (fun _ => missC93)

private theorem missC95 : prunedSearch C 97 293872739443151563132915432401867104=false := split_miss (b:=C) (t:=96) (x:=293872739443151563132915432401867104) (by decide +kernel) missC91 (fun _ => missC94)

private theorem missC96 : prunedSearch C 98 146936369721575781566457716200933552=false := split_miss (b:=C) (t:=97) (x:=146936369721575781566457716200933552) (by decide +kernel) missC95 (fun h => False.elim ((by decide : 146936369721575781566457716200933552%3≠2) h))

private theorem missC97 : prunedSearch C 96 195915159628767708755276954934578068=false := by decide +kernel

private theorem missC98 : prunedSearch C 95 130610106419178472503517969956385378=false := by decide +kernel

private theorem missC99 : prunedSearch C 94 87073404279452315002345313304256918=false := by decide +kernel

private theorem missC100 : prunedSearch C 94 29024468093150771667448437768085639=false := by decide +kernel

private theorem missC101 : prunedSearch C 95 43536702139726157501172656652128459=false := split_miss (b:=C) (t:=94) (x:=43536702139726157501172656652128459) (by decide +kernel) missC99 (fun _ => missC100)

private theorem missC102 : prunedSearch C 96 65305053209589236251758984978192689=false := split_miss (b:=C) (t:=95) (x:=65305053209589236251758984978192689) (by decide +kernel) missC98 (fun _ => missC101)

private theorem missC103 : prunedSearch C 97 97957579814383854377638477467289034=false := split_miss (b:=C) (t:=96) (x:=97957579814383854377638477467289034) (by decide +kernel) missC97 (fun _ => missC102)

private theorem missC104 : prunedSearch C 98 48978789907191927188819238733644517=false := split_miss (b:=C) (t:=97) (x:=48978789907191927188819238733644517) (by decide +kernel) missC103 (fun h => False.elim ((by decide : 48978789907191927188819238733644517%3≠2) h))

private theorem missC105 : prunedSearch C 99 73468184860787890783228858100466776=false := split_miss (b:=C) (t:=98) (x:=73468184860787890783228858100466776) (by decide +kernel) missC96 (fun _ => missC104)

private theorem missC106 : prunedSearch C 100 36734092430393945391614429050233388=false := split_miss (b:=C) (t:=99) (x:=36734092430393945391614429050233388) (by decide +kernel) missC105 (fun h => False.elim ((by decide : 36734092430393945391614429050233388%3≠2) h))

private theorem missC107 : prunedSearch C 100 12244697476797981797204809683411129=false := by decide +kernel

private theorem missC108 : prunedSearch C 101 18367046215196972695807214525116694=false := split_miss (b:=C) (t:=100) (x:=18367046215196972695807214525116694) (by decide +kernel) missC106 (fun _ => missC107)

private theorem missC109 : prunedSearch C 102 9183523107598486347903607262558347=false := split_miss (b:=C) (t:=101) (x:=9183523107598486347903607262558347) (by decide +kernel) missC108 (fun h => False.elim ((by decide : 9183523107598486347903607262558347%3≠2) h))

private theorem missC110 : prunedSearch C 103 13775284661397729521855410893837521=false := split_miss (b:=C) (t:=102) (x:=13775284661397729521855410893837521) (by decide +kernel) missC90 (fun _ => missC109)

private theorem missC111 : prunedSearch C 104 20662926992096594282783116340756282=false := split_miss (b:=C) (t:=103) (x:=20662926992096594282783116340756282) (by decide +kernel) missC67 (fun _ => missC110)

private theorem missC112 : prunedSearch C 105 10331463496048297141391558170378141=false := split_miss (b:=C) (t:=104) (x:=10331463496048297141391558170378141) (by decide +kernel) missC111 (fun h => False.elim ((by decide : 10331463496048297141391558170378141%3≠2) h))

private theorem missC113 : prunedSearch C 106 15497195244072445712087337255567212=false := split_miss (b:=C) (t:=105) (x:=15497195244072445712087337255567212) (by decide +kernel) missC60 (fun _ => missC112)

private theorem missC114 : prunedSearch C 107 7748597622036222856043668627783606=false := split_miss (b:=C) (t:=106) (x:=7748597622036222856043668627783606) (by decide +kernel) missC113 (fun h => False.elim ((by decide : 7748597622036222856043668627783606%3≠2) h))

private theorem missC115 : prunedSearch C 107 2582865874012074285347889542594535=false := by decide +kernel

private theorem missC116 : prunedSearch C 108 3874298811018111428021834313891803=false := split_miss (b:=C) (t:=107) (x:=3874298811018111428021834313891803) (by decide +kernel) missC114 (fun _ => missC115)

private theorem missC117 : prunedSearch C 109 5811448216527167142032751470837705=false := split_miss (b:=C) (t:=108) (x:=5811448216527167142032751470837705) (by decide +kernel) missC29 (fun _ => missC116)

private theorem missD0 : prunedSearch D 102 723975824104454122701090449956791424=false := by decide +kernel

private theorem missD1 : prunedSearch D 101 482650549402969415134060299971194282=false := by decide +kernel

private theorem missD2 : prunedSearch D 100 321767032935312943422706866647462854=false := by decide +kernel

private theorem missD3 : prunedSearch D 98 429022710580417257896942488863283804=false := by decide +kernel

private theorem missD4 : prunedSearch D 98 143007570193472419298980829621094601=false := by decide +kernel

private theorem missD5 : prunedSearch D 99 214511355290208628948471244431641902=false := split_miss (b:=D) (t:=98) (x:=214511355290208628948471244431641902) (by decide +kernel) missD3 (fun _ => missD4)

private theorem missD6 : prunedSearch D 100 107255677645104314474235622215820951=false := split_miss (b:=D) (t:=99) (x:=107255677645104314474235622215820951) (by decide +kernel) missD5 (fun h => False.elim ((by decide : 107255677645104314474235622215820951%3≠2) h))

private theorem missD7 : prunedSearch D 101 160883516467656471711353433323731427=false := split_miss (b:=D) (t:=100) (x:=160883516467656471711353433323731427) (by decide +kernel) missD2 (fun _ => missD6)

private theorem missD8 : prunedSearch D 102 241325274701484707567030149985597141=false := split_miss (b:=D) (t:=101) (x:=241325274701484707567030149985597141) (by decide +kernel) missD1 (fun _ => missD7)

private theorem missD9 : prunedSearch D 103 361987912052227061350545224978395712=false := split_miss (b:=D) (t:=102) (x:=361987912052227061350545224978395712) (by decide +kernel) missD0 (fun _ => missD8)

private theorem missD10 : prunedSearch D 104 180993956026113530675272612489197856=false := split_miss (b:=D) (t:=103) (x:=180993956026113530675272612489197856) (by decide +kernel) missD9 (fun h => False.elim ((by decide : 180993956026113530675272612489197856%3≠2) h))

private theorem missD11 : prunedSearch D 102 241325274701484707567030149985597140=false := by decide +kernel

private theorem missD12 : prunedSearch D 99 643534065870625886845413733294925704=false := by decide +kernel

private theorem missD13 : prunedSearch D 97 858045421160834515793884977726567604=false := by decide +kernel

private theorem missD14 : prunedSearch D 97 286015140386944838597961659242189201=false := by decide +kernel

private theorem missD15 : prunedSearch D 98 429022710580417257896942488863283802=false := split_miss (b:=D) (t:=97) (x:=429022710580417257896942488863283802) (by decide +kernel) missD13 (fun _ => missD14)

private theorem missD16 : prunedSearch D 99 214511355290208628948471244431641901=false := split_miss (b:=D) (t:=98) (x:=214511355290208628948471244431641901) (by decide +kernel) missD15 (fun h => False.elim ((by decide : 214511355290208628948471244431641901%3≠2) h))

private theorem missD17 : prunedSearch D 100 321767032935312943422706866647462852=false := split_miss (b:=D) (t:=99) (x:=321767032935312943422706866647462852) (by decide +kernel) missD12 (fun _ => missD16)

private theorem missD18 : prunedSearch D 101 160883516467656471711353433323731426=false := split_miss (b:=D) (t:=100) (x:=160883516467656471711353433323731426) (by decide +kernel) missD17 (fun h => False.elim ((by decide : 160883516467656471711353433323731426%3≠2) h))

private theorem missD19 : prunedSearch D 101 53627838822552157237117811107910475=false := by decide +kernel

private theorem missD20 : prunedSearch D 102 80441758233828235855676716661865713=false := split_miss (b:=D) (t:=101) (x:=80441758233828235855676716661865713) (by decide +kernel) missD18 (fun _ => missD19)

private theorem missD21 : prunedSearch D 103 120662637350742353783515074992798570=false := split_miss (b:=D) (t:=102) (x:=120662637350742353783515074992798570) (by decide +kernel) missD11 (fun _ => missD20)

private theorem missD22 : prunedSearch D 104 60331318675371176891757537496399285=false := split_miss (b:=D) (t:=103) (x:=60331318675371176891757537496399285) (by decide +kernel) missD21 (fun h => False.elim ((by decide : 60331318675371176891757537496399285%3≠2) h))

private theorem missD23 : prunedSearch D 105 90496978013056765337636306244598928=false := split_miss (b:=D) (t:=104) (x:=90496978013056765337636306244598928) (by decide +kernel) missD10 (fun _ => missD22)

private theorem missD24 : prunedSearch D 106 45248489006528382668818153122299464=false := split_miss (b:=D) (t:=105) (x:=45248489006528382668818153122299464) (by decide +kernel) missD23 (fun h => False.elim ((by decide : 45248489006528382668818153122299464%3≠2) h))

private theorem missD25 : prunedSearch D 106 15082829668842794222939384374099821=false := by decide +kernel

private theorem missD26 : prunedSearch D 107 22624244503264191334409076561149732=false := split_miss (b:=D) (t:=106) (x:=22624244503264191334409076561149732) (by decide +kernel) missD24 (fun _ => missD25)

private theorem missD27 : prunedSearch D 108 11312122251632095667204538280574866=false := split_miss (b:=D) (t:=107) (x:=11312122251632095667204538280574866) (by decide +kernel) missD26 (fun h => False.elim ((by decide : 11312122251632095667204538280574866%3≠2) h))

private theorem missD28 : prunedSearch D 103 120662637350742353783515074992798560=false := by decide +kernel

private theorem missD29 : prunedSearch D 98 1287068131741251773690827466589851296=false := by decide +kernel

private theorem missD30 : prunedSearch D 96 1716090842321669031587769955453135060=false := by decide +kernel

private theorem missD31 : prunedSearch D 96 572030280773889677195923318484378353=false := by decide +kernel

private theorem missD32 : prunedSearch D 97 858045421160834515793884977726567530=false := split_miss (b:=D) (t:=96) (x:=858045421160834515793884977726567530) (by decide +kernel) missD30 (fun _ => missD31)

private theorem missD33 : prunedSearch D 98 429022710580417257896942488863283765=false := split_miss (b:=D) (t:=97) (x:=429022710580417257896942488863283765) (by decide +kernel) missD32 (fun h => False.elim ((by decide : 429022710580417257896942488863283765%3≠2) h))

private theorem missD34 : prunedSearch D 99 643534065870625886845413733294925648=false := split_miss (b:=D) (t:=98) (x:=643534065870625886845413733294925648) (by decide +kernel) missD29 (fun _ => missD33)

private theorem missD35 : prunedSearch D 100 321767032935312943422706866647462824=false := split_miss (b:=D) (t:=99) (x:=321767032935312943422706866647462824) (by decide +kernel) missD34 (fun h => False.elim ((by decide : 321767032935312943422706866647462824%3≠2) h))

private theorem missD36 : prunedSearch D 100 107255677645104314474235622215820941=false := by decide +kernel

private theorem missD37 : prunedSearch D 101 160883516467656471711353433323731412=false := split_miss (b:=D) (t:=100) (x:=160883516467656471711353433323731412) (by decide +kernel) missD35 (fun _ => missD36)

private theorem missD38 : prunedSearch D 102 80441758233828235855676716661865706=false := split_miss (b:=D) (t:=101) (x:=80441758233828235855676716661865706) (by decide +kernel) missD37 (fun h => False.elim ((by decide : 80441758233828235855676716661865706%3≠2) h))

private theorem missD39 : prunedSearch D 99 214511355290208628948471244431641880=false := by decide +kernel

private theorem missD40 : prunedSearch D 96 572030280773889677195923318484378344=false := by decide +kernel

private theorem missD41 : prunedSearch D 96 190676760257963225731974439494792781=false := by decide +kernel

private theorem missD42 : prunedSearch D 97 286015140386944838597961659242189172=false := split_miss (b:=D) (t:=96) (x:=286015140386944838597961659242189172) (by decide +kernel) missD40 (fun _ => missD41)

private theorem missD43 : prunedSearch D 98 143007570193472419298980829621094586=false := split_miss (b:=D) (t:=97) (x:=143007570193472419298980829621094586) (by decide +kernel) missD42 (fun h => False.elim ((by decide : 143007570193472419298980829621094586%3≠2) h))

private theorem missD44 : prunedSearch D 98 47669190064490806432993609873698195=false := by decide +kernel

private theorem missD45 : prunedSearch D 99 71503785096736209649490414810547293=false := split_miss (b:=D) (t:=98) (x:=71503785096736209649490414810547293) (by decide +kernel) missD43 (fun _ => missD44)

private theorem missD46 : prunedSearch D 100 107255677645104314474235622215820940=false := split_miss (b:=D) (t:=99) (x:=107255677645104314474235622215820940) (by decide +kernel) missD39 (fun _ => missD45)

private theorem missD47 : prunedSearch D 101 53627838822552157237117811107910470=false := split_miss (b:=D) (t:=100) (x:=53627838822552157237117811107910470) (by decide +kernel) missD46 (fun h => False.elim ((by decide : 53627838822552157237117811107910470%3≠2) h))

private theorem missD48 : prunedSearch D 97 286015140386944838597961659242189168=false := by decide +kernel

private theorem missD49 : prunedSearch D 96 190676760257963225731974439494792778=false := by decide +kernel

private theorem missD50 : prunedSearch D 96 63558920085987741910658146498264259=false := by decide +kernel

private theorem missD51 : prunedSearch D 97 95338380128981612865987219747396389=false := split_miss (b:=D) (t:=96) (x:=95338380128981612865987219747396389) (by decide +kernel) missD49 (fun _ => missD50)

private theorem missD52 : prunedSearch D 98 143007570193472419298980829621094584=false := split_miss (b:=D) (t:=97) (x:=143007570193472419298980829621094584) (by decide +kernel) missD48 (fun _ => missD51)

private theorem missD53 : prunedSearch D 99 71503785096736209649490414810547292=false := split_miss (b:=D) (t:=98) (x:=71503785096736209649490414810547292) (by decide +kernel) missD52 (fun h => False.elim ((by decide : 71503785096736209649490414810547292%3≠2) h))

private theorem missD54 : prunedSearch D 97 95338380128981612865987219747396388=false := by decide +kernel

private theorem missD55 : prunedSearch D 94 254235680343950967642632585993057032=false := by decide +kernel

private theorem missD56 : prunedSearch D 94 84745226781316989214210861997685677=false := by decide +kernel

private theorem missD57 : prunedSearch D 95 127117840171975483821316292996528516=false := split_miss (b:=D) (t:=94) (x:=127117840171975483821316292996528516) (by decide +kernel) missD55 (fun _ => missD56)

private theorem missD58 : prunedSearch D 96 63558920085987741910658146498264258=false := split_miss (b:=D) (t:=95) (x:=63558920085987741910658146498264258) (by decide +kernel) missD57 (fun h => False.elim ((by decide : 63558920085987741910658146498264258%3≠2) h))

private theorem missD59 : prunedSearch D 94 84745226781316989214210861997685676=false := by decide +kernel

private theorem missD60 : prunedSearch D 91 225987271416845304571228965327161800=false := by decide +kernel

private theorem missD61 : prunedSearch D 91 75329090472281768190409655109053933=false := by decide +kernel

private theorem missD62 : prunedSearch D 92 112993635708422652285614482663580900=false := split_miss (b:=D) (t:=91) (x:=112993635708422652285614482663580900) (by decide +kernel) missD60 (fun _ => missD61)

private theorem missD63 : prunedSearch D 93 56496817854211326142807241331790450=false := split_miss (b:=D) (t:=92) (x:=56496817854211326142807241331790450) (by decide +kernel) missD62 (fun h => False.elim ((by decide : 56496817854211326142807241331790450%3≠2) h))

private theorem missD64 : prunedSearch D 91 75329090472281768190409655109053932=false := by decide +kernel

private theorem missD65 : prunedSearch D 91 25109696824093922730136551703017977=false := by decide +kernel

private theorem missD66 : prunedSearch D 92 37664545236140884095204827554526966=false := split_miss (b:=D) (t:=91) (x:=37664545236140884095204827554526966) (by decide +kernel) missD64 (fun _ => missD65)

private theorem missD67 : prunedSearch D 93 18832272618070442047602413777263483=false := split_miss (b:=D) (t:=92) (x:=18832272618070442047602413777263483) (by decide +kernel) missD66 (fun h => False.elim ((by decide : 18832272618070442047602413777263483%3≠2) h))

private theorem missD68 : prunedSearch D 94 28248408927105663071403620665895225=false := split_miss (b:=D) (t:=93) (x:=28248408927105663071403620665895225) (by decide +kernel) missD63 (fun _ => missD67)

private theorem missD69 : prunedSearch D 95 42372613390658494607105430998842838=false := split_miss (b:=D) (t:=94) (x:=42372613390658494607105430998842838) (by decide +kernel) missD59 (fun _ => missD68)

private theorem missD70 : prunedSearch D 96 21186306695329247303552715499421419=false := split_miss (b:=D) (t:=95) (x:=21186306695329247303552715499421419) (by decide +kernel) missD69 (fun h => False.elim ((by decide : 21186306695329247303552715499421419%3≠2) h))

private theorem missD71 : prunedSearch D 97 31779460042993870955329073249132129=false := split_miss (b:=D) (t:=96) (x:=31779460042993870955329073249132129) (by decide +kernel) missD58 (fun _ => missD70)

private theorem missD72 : prunedSearch D 98 47669190064490806432993609873698194=false := split_miss (b:=D) (t:=97) (x:=47669190064490806432993609873698194) (by decide +kernel) missD54 (fun _ => missD71)

private theorem missD73 : prunedSearch D 99 23834595032245403216496804936849097=false := split_miss (b:=D) (t:=98) (x:=23834595032245403216496804936849097) (by decide +kernel) missD72 (fun h => False.elim ((by decide : 23834595032245403216496804936849097%3≠2) h))

private theorem missD74 : prunedSearch D 100 35751892548368104824745207405273646=false := split_miss (b:=D) (t:=99) (x:=35751892548368104824745207405273646) (by decide +kernel) missD53 (fun _ => missD73)

private theorem missD75 : prunedSearch D 101 17875946274184052412372603702636823=false := split_miss (b:=D) (t:=100) (x:=17875946274184052412372603702636823) (by decide +kernel) missD74 (fun h => False.elim ((by decide : 17875946274184052412372603702636823%3≠2) h))

private theorem missD76 : prunedSearch D 102 26813919411276078618558905553955235=false := split_miss (b:=D) (t:=101) (x:=26813919411276078618558905553955235) (by decide +kernel) missD47 (fun _ => missD75)

private theorem missD77 : prunedSearch D 103 40220879116914117927838358330932853=false := split_miss (b:=D) (t:=102) (x:=40220879116914117927838358330932853) (by decide +kernel) missD38 (fun _ => missD76)

private theorem missD78 : prunedSearch D 104 60331318675371176891757537496399280=false := split_miss (b:=D) (t:=103) (x:=60331318675371176891757537496399280) (by decide +kernel) missD28 (fun _ => missD77)

private theorem missD79 : prunedSearch D 105 30165659337685588445878768748199640=false := split_miss (b:=D) (t:=104) (x:=30165659337685588445878768748199640) (by decide +kernel) missD78 (fun h => False.elim ((by decide : 30165659337685588445878768748199640%3≠2) h))

private theorem missD80 : prunedSearch D 99 643534065870625886845413733294925632=false := by decide +kernel

private theorem missD81 : prunedSearch D 97 858045421160834515793884977726567508=false := by decide +kernel

private theorem missD82 : prunedSearch D 96 572030280773889677195923318484378338=false := by decide +kernel

private theorem missD83 : prunedSearch D 95 381353520515926451463948878989585558=false := by decide +kernel

private theorem missD84 : prunedSearch D 94 254235680343950967642632585993057038=false := by decide +kernel

private theorem missD85 : prunedSearch D 94 84745226781316989214210861997685679=false := by decide +kernel

private theorem missD86 : prunedSearch D 95 127117840171975483821316292996528519=false := split_miss (b:=D) (t:=94) (x:=127117840171975483821316292996528519) (by decide +kernel) missD84 (fun _ => missD85)

private theorem missD87 : prunedSearch D 96 190676760257963225731974439494792779=false := split_miss (b:=D) (t:=95) (x:=190676760257963225731974439494792779) (by decide +kernel) missD83 (fun _ => missD86)

private theorem missD88 : prunedSearch D 97 286015140386944838597961659242189169=false := split_miss (b:=D) (t:=96) (x:=286015140386944838597961659242189169) (by decide +kernel) missD82 (fun _ => missD87)

private theorem missD89 : prunedSearch D 98 429022710580417257896942488863283754=false := split_miss (b:=D) (t:=97) (x:=429022710580417257896942488863283754) (by decide +kernel) missD81 (fun _ => missD88)

private theorem missD90 : prunedSearch D 99 214511355290208628948471244431641877=false := split_miss (b:=D) (t:=98) (x:=214511355290208628948471244431641877) (by decide +kernel) missD89 (fun h => False.elim ((by decide : 214511355290208628948471244431641877%3≠2) h))

private theorem missD91 : prunedSearch D 100 321767032935312943422706866647462816=false := split_miss (b:=D) (t:=99) (x:=321767032935312943422706866647462816) (by decide +kernel) missD80 (fun _ => missD90)

private theorem missD92 : prunedSearch D 101 160883516467656471711353433323731408=false := split_miss (b:=D) (t:=100) (x:=160883516467656471711353433323731408) (by decide +kernel) missD91 (fun h => False.elim ((by decide : 160883516467656471711353433323731408%3≠2) h))

private theorem missD93 : prunedSearch D 101 53627838822552157237117811107910469=false := by decide +kernel

private theorem missD94 : prunedSearch D 102 80441758233828235855676716661865704=false := split_miss (b:=D) (t:=101) (x:=80441758233828235855676716661865704) (by decide +kernel) missD92 (fun _ => missD93)

private theorem missD95 : prunedSearch D 103 40220879116914117927838358330932852=false := split_miss (b:=D) (t:=102) (x:=40220879116914117927838358330932852) (by decide +kernel) missD94 (fun h => False.elim ((by decide : 40220879116914117927838358330932852%3≠2) h))

private theorem missD96 : prunedSearch D 98 429022710580417257896942488863283744=false := by decide +kernel

private theorem missD97 : prunedSearch D 98 143007570193472419298980829621094581=false := by decide +kernel

private theorem missD98 : prunedSearch D 99 214511355290208628948471244431641872=false := split_miss (b:=D) (t:=98) (x:=214511355290208628948471244431641872) (by decide +kernel) missD96 (fun _ => missD97)

private theorem missD99 : prunedSearch D 100 107255677645104314474235622215820936=false := split_miss (b:=D) (t:=99) (x:=107255677645104314474235622215820936) (by decide +kernel) missD98 (fun h => False.elim ((by decide : 107255677645104314474235622215820936%3≠2) h))

private theorem missD100 : prunedSearch D 96 572030280773889677195923318484378320=false := by decide +kernel

private theorem missD101 : prunedSearch D 96 190676760257963225731974439494792773=false := by decide +kernel

private theorem missD102 : prunedSearch D 97 286015140386944838597961659242189160=false := split_miss (b:=D) (t:=96) (x:=286015140386944838597961659242189160) (by decide +kernel) missD100 (fun _ => missD101)

private theorem missD103 : prunedSearch D 98 143007570193472419298980829621094580=false := split_miss (b:=D) (t:=97) (x:=143007570193472419298980829621094580) (by decide +kernel) missD102 (fun h => False.elim ((by decide : 143007570193472419298980829621094580%3≠2) h))

private theorem missD104 : prunedSearch D 94 762707041031852902927897757979171088=false := by decide +kernel

private theorem missD105 : prunedSearch D 94 254235680343950967642632585993057029=false := by decide +kernel

private theorem missD106 : prunedSearch D 95 381353520515926451463948878989585544=false := split_miss (b:=D) (t:=94) (x:=381353520515926451463948878989585544) (by decide +kernel) missD104 (fun _ => missD105)

private theorem missD107 : prunedSearch D 96 190676760257963225731974439494792772=false := split_miss (b:=D) (t:=95) (x:=190676760257963225731974439494792772) (by decide +kernel) missD106 (fun h => False.elim ((by decide : 190676760257963225731974439494792772%3≠2) h))

private theorem missD108 : prunedSearch D 96 63558920085987741910658146498264257=false := by decide +kernel

private theorem missD109 : prunedSearch D 97 95338380128981612865987219747396386=false := split_miss (b:=D) (t:=96) (x:=95338380128981612865987219747396386) (by decide +kernel) missD107 (fun _ => missD108)

private theorem missD110 : prunedSearch D 98 47669190064490806432993609873698193=false := split_miss (b:=D) (t:=97) (x:=47669190064490806432993609873698193) (by decide +kernel) missD109 (fun h => False.elim ((by decide : 47669190064490806432993609873698193%3≠2) h))

private theorem missD111 : prunedSearch D 99 71503785096736209649490414810547290=false := split_miss (b:=D) (t:=98) (x:=71503785096736209649490414810547290) (by decide +kernel) missD103 (fun _ => missD110)

private theorem missD112 : prunedSearch D 100 35751892548368104824745207405273645=false := split_miss (b:=D) (t:=99) (x:=35751892548368104824745207405273645) (by decide +kernel) missD111 (fun h => False.elim ((by decide : 35751892548368104824745207405273645%3≠2) h))

private theorem missD113 : prunedSearch D 101 53627838822552157237117811107910468=false := split_miss (b:=D) (t:=100) (x:=53627838822552157237117811107910468) (by decide +kernel) missD99 (fun _ => missD112)

private theorem missD114 : prunedSearch D 102 26813919411276078618558905553955234=false := split_miss (b:=D) (t:=101) (x:=26813919411276078618558905553955234) (by decide +kernel) missD113 (fun h => False.elim ((by decide : 26813919411276078618558905553955234%3≠2) h))

private theorem missD115 : prunedSearch D 102 8937973137092026206186301851318411=false := by decide +kernel

private theorem missD116 : prunedSearch D 103 13406959705638039309279452776977617=false := split_miss (b:=D) (t:=102) (x:=13406959705638039309279452776977617) (by decide +kernel) missD114 (fun _ => missD115)

private theorem missD117 : prunedSearch D 104 20110439558457058963919179165466426=false := split_miss (b:=D) (t:=103) (x:=20110439558457058963919179165466426) (by decide +kernel) missD95 (fun _ => missD116)

private theorem missD118 : prunedSearch D 105 10055219779228529481959589582733213=false := split_miss (b:=D) (t:=104) (x:=10055219779228529481959589582733213) (by decide +kernel) missD117 (fun h => False.elim ((by decide : 10055219779228529481959589582733213%3≠2) h))

private theorem missD119 : prunedSearch D 106 15082829668842794222939384374099820=false := split_miss (b:=D) (t:=105) (x:=15082829668842794222939384374099820) (by decide +kernel) missD79 (fun _ => missD118)

private theorem missD120 : prunedSearch D 107 7541414834421397111469692187049910=false := split_miss (b:=D) (t:=106) (x:=7541414834421397111469692187049910) (by decide +kernel) missD119 (fun h => False.elim ((by decide : 7541414834421397111469692187049910%3≠2) h))

private theorem missD121 : prunedSearch D 107 2513804944807132370489897395683303=false := by decide +kernel

private theorem missD122 : prunedSearch D 108 3770707417210698555734846093524955=false := split_miss (b:=D) (t:=107) (x:=3770707417210698555734846093524955) (by decide +kernel) missD120 (fun _ => missD121)

private theorem missD123 : prunedSearch D 109 5656061125816047833602269140287433=false := split_miss (b:=D) (t:=108) (x:=5656061125816047833602269140287433) (by decide +kernel) missD27 (fun _ => missD122)


theorem upperB : prunedSearch B (B.log2+1) (9*B-1)=false := missB155

theorem upperC : prunedSearch C (C.log2+1) (9*C-1)=false := missC117

theorem upperD : prunedSearch D (D.log2+1) (9*D-1)=false := missD123

end CollatzConjecture.OriginalSignedWallResidualChecks
