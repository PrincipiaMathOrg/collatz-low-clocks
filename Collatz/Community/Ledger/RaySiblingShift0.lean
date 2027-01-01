import Collatz.Community.Ledger.RaySiblingFareA

/-! Half-step translation of the ordered 1560-entry table in n-713f75744b.
Each triple gives the original intercept, slope, and Shield flag. -/
namespace CollatzConjecture.RaySiblingShift
open RaySiblingTicket (buyer Ready interior called from127 shielded admitFloor)
set_option maxRecDepth 80000
set_option maxHeartbeats 80000000
set_option exponentiation.threshold 2048

abbrev Checked := { x : ℕ × ℕ × Bool //
  Ready (x.1+x.2.1/2) x.2.1 ∧ x.2.1%2=0 ∧
  (if x.2.2 then x.1+x.2.1/2+44508322111496832 ≤ 212069064178429714 ∧
                 x.2.1 ≤ 346266997912240128
   else x.1+x.2.1/2+800102886606 ≤ 2^30*212069064178429714 ∧
        x.2.1 ≤ 2^30*346266997912240128) }

def check (a s : ℕ) (sh : Bool) (ok : Ready (a+s/2) s)
    (bounds : s%2=0 ∧
      (if sh then a+s/2+44508322111496832 ≤ 212069064178429714 ∧ s ≤ 346266997912240128
       else a+s/2+800102886606 ≤ 2^30*212069064178429714 ∧ s ≤ 2^30*346266997912240128)) :
    Checked := ⟨(a,s,sh),ok,bounds⟩

private def segment0_0 : List Checked := [
  check 2923464699823762 25999348907114496 true (shielded (by decide +kernel) (Row314BinarySeed.seed .b81_73 .of81_73 .breplace243_158 0 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
       23996821880 39182082048 62491722 102036672 15923139153381010 25999348907114496 (by decide +kernel))) (by decide +kernel),
  check 419012103275528411625778 3726414712658945818755072 false (called .of729_90 .of243_1 0 0 (by decide +kernel) (by decide +kernel) 60458168972995580 98716277881700352 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 22626653576878538850378034 201226394483583074212773888 false (interior .b41472_40420Path 6 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 8652347827179922 76948221758275584 true (by
       apply shielded (by decide +kernel)
       intro z
       rw [show 47126458706317714+76948221758275584*z=6005282197906+4696546738176*(10033+16384*z) by ring]
       exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray30 _)) (by decide +kernel),
  check 170304162282355958578 1514571848868138319872 false (called .of729_548 .of81_69 0 0 (by decide +kernel) (by decide +kernel) 196581964856554 320979616137216 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 17304695654374162 153896443516551168 true (by
       apply shielded (by decide +kernel)
       intro z
       let t := 1926580+3145728*z
       have edge : Row314CarrySix.Edge (45426610+30233088*t) (94252917412649746+153896443516551168*z) := by
         refine ⟨_,_,.b6561_3297,Row314FootRank.b6561_3297[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,rfl,?_⟩
         change 94252917412649746+153896443516551168*z=73508117266+48922361856*t
         unfold t;ring
       have legacy : Row314RebookCompSix.LegacyH1 (94252917412649746+153896443516551168*z) := by
         refine ⟨by omega,_,.of6561_3297,(by decide +kernel),Row314FootRank.b6561_3297[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
         change (94252917412649746+153896443516551168*z)%48922361856=73508117266%48922361856
         omega
       have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (45426610+30233088*t) := by
         apply Or.inr;apply Or.inr
         rw [show 45426610+30233088*t=7422300082+5804752896*(10033+16384*z) by unfold t;ring]
         exact .ray11 _ (by omega)
       exact .seed (.seed (.inl legacy)) (.inr ⟨_,cheap,edge⟩)) (by decide +kernel),
  check 3845487923194258 34199209670344704 true (by
       apply shielded (by decide +kernel)
       intro z
       let t := 1926580+3145728*z
       have edge : Row314CarrySix.Edge (45426610+30233088*t) (20945092758366610+34199209670344704*z) := by
         refine ⟨_,_,.b6561_3297,Row314FootRank.b6561_3297[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,rfl,?_⟩
         change 20945092758366610+34199209670344704*z=16335137170+10871635968*t
         unfold t;ring
       have legacy : Row314RebookCompSix.LegacyH1 (20945092758366610+34199209670344704*z) := by
         refine ⟨by omega,_,.of6561_3297,(by decide +kernel),Row314FootRank.b6561_3297[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
         change (20945092758366610+34199209670344704*z)%10871635968=16335137170%10871635968
         omega
       have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (45426610+30233088*t) := by
         apply Or.inr;apply Or.inr
         rw [show 45426610+30233088*t=7422300082+5804752896*(10033+16384*z) by unfold t;ring]
         exact .ray11 _ (by omega)
       exact .seed (.seed (.inl legacy)) (.inr ⟨_,cheap,edge⟩)) (by decide +kernel),
  check 2563658615460754 22799473113563136 true (by
       apply shielded (by decide +kernel)
       intro z
       rw [show 13963395172242322+22799473113563136*z=1779342873490+1391569403904*(10033+16384*z) by ring]
       exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray24 _)) (by decide +kernel),
  check 454144432753007824690 4038858263648368852992 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 21842440539617 35664401793024 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 220714194317962136467762 1962885116133107262554112 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 31846278306762794 51998697814228992 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 30763903385554066 273593677362757632 true (by
       apply shielded (by decide +kernel)
       intro z
       let t := 1926580+3145728*z
       have edge : Row314CarrySix.Edge (45426610+30233088*t) (167560742066932882+273593677362757632*z) := by
         refine ⟨_,_,.b6561_3297,Row314FootRank.b6561_3297[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,rfl,?_⟩
         change 167560742066932882+273593677362757632*z=130681097362+86973087744*t
         unfold t;ring
       have legacy : Row314RebookCompSix.LegacyH1 (167560742066932882+273593677362757632*z) := by
         refine ⟨by omega,_,.of6561_3297,(by decide +kernel),Row314FootRank.b6561_3297[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
         change (167560742066932882+273593677362757632*z)%86973087744=130681097362%86973087744
         omega
       have cheap : Row314TwoFamilyIndependentFootprints.CheapSix (45426610+30233088*t) := by
         apply Or.inr;apply Or.inr
         rw [show 45426610+30233088*t=7422300082+5804752896*(10033+16384*z) by unfold t;ring]
         exact .ray11 _ (by omega)
       exact .seed (.seed (.inl legacy)) (.inr ⟨_,cheap,edge⟩)) (by decide +kernel),
  check 49047598737327444009778 436196692474023836123136 false (from127 .of243_104 12 (by decide +kernel) 3220798912209917077 5258930030792146944 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1324285165907811639304498 11777310696798643575324672 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10899466386071793460786 96932598327560852471808 false (interior .b41472_29874Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 807367880449686898738 7180192468708211294208 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21798932772145542893362 193865196655121704943616 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 1048437145901665 1711891286065152 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3531427109087562825633586 31406161858129716200865792 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 169846817636069729 277326388342554624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 119610056362940725042 1063732217586401673216 false (interior .b124416_60594Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 119610056363457023794 1063732217586401673216 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 5752741541302 9393093476352 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 8860004175089649970 78794979080474198016 false (interior .b124416_103090Path 20 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_1 : List Checked := [
  check 3139046319188878281220402 27916588318337525511880704 false (interior .b41472_40420Path 6 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3139046319190338360723250 27916588318337525511880704 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 28251416872699137538953778 251249294865037729606926336 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 28251416872700607896897842 251249294865037729606926336 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 25835772174393492522802 229766158998662761414656 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 77507316523184154976306 689298476995988284243968 false (interior .b124416_6322Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 77507316523214250043186 689298476995988284243968 false (interior .b13824_12978Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18834277915133415066322738 167499529910025153071284224 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18834277915133637478679602 167499529910025153071284224 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 637920300602305131058 5673238493794142257152 false (interior .b124416_106674Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 17223848116269833341234 153177439332441840943104 false (interior .b13824_12978Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 103343088697576231684402 919064635994651045658624 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 310029266092731017430322 2757193907983953136975872 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 357866545801100748 584325558976905216 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 25112370553511024735474482 223332706546700204095045632 false (called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 452924847029517513 739537035580145664 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 206686177395157568814130 1838129271989302091317248 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 119288848600367292 194775186325635072 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 206686177395323456754226 1838129271989302091317248 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 620058532185472852857394 5514387815967906273951744 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 620058532185473965325362 5514387815967906273951744 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 357866545801102012 584325558976905216 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5580526789668994923962674 49629490343711156465565696 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 189013422400693113394 1680959553716782891008 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_2 : List Checked := [
  check 5103362404818705224242 45385907950353138057216 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15310087214456579592754 136157723851059414171648 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 45930261643365974839858 408473171553178242514944 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 45930261643371211465522 408473171553178242514944 false (from127 .of243_104 12 (by decide +kernel) 3016093357204382869 4924686192529637376 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 413372354790323145786418 3676258543978604182634496 false (interior .b124416_60594Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 413372354790340530141490 3676258543978604182634496 false (interior .b41472_15538Path 16 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3720351193112837068984882 33086326895807437643710464 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3720351193112837115117874 33086326895807437643710464 false (interior .b41472_40420Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3720351193112908330403122 33086326895807437643710464 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4294398549613237836 7011906707722862592 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 33483160738014624509497138 297776942062266938793394176 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 1610399456104950497 2629465015396073472 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 33483160738014699183132466 297776942062266938793394176 false (called .of729_212 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 9662396736629706942 15776790092376440832 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 33483160738015535027856178 297776942062266938793394176 false (called .of729_548 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 38649586946519004910 63107160369505763328 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 42002982755892326962 373546567492618420224 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10206724809636899509042 90771815900706276114432 false (called .of729_656 .of729_334 0 0 (by decide +kernel) (by decide +kernel) 1963602446096562 3206175906594816 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10206724809681567387442 90771815900706276114432 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 490900611524534 801543976648704 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 30620174428906581823282 272315447702118828343296 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 1472701834572385 2404631929946112 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 30620174428912174990642 272315447702118828343296 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 35344844029738444 57711166318706688 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 30620174428912265611570 272315447702118828343296 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 30620174428936860302386 272315447702118828343296 false (called .of729_220 .of243_157 0 1 (by decide +kernel) (by decide +kernel) 17672422014871837 28855583159353344 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 275581569860203282057522 2450839029319069455089664 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_3 : List Checked := [
  check 275581569860328525843250 2450839029319069455089664 false (interior .b41472_28338Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 826744709580675387077170 7352517087957208365268992 false (interior .b13824_4274Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2480234128741829526833458 22057551263871625095806976 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2480234128743002826117682 22057551263871625095806976 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 22322107158677063038893106 198517961374844625862262784 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 12883195648839672508 21035720123168587776 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 84005965511784532018 747093134985236840448 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 61240348857819165983794 544630895404237656686592 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 61240348857824479261234 544630895404237656686592 false (interior .b41472_40420Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 183721046573472748966450 1633892686212712970059776 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 183721046574268534638898 1633892686212712970059776 false (interior .b124416_103090Path 20 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 551163139720420055224114 4901678058638138910179328 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 26508633022303841 43283374739030016 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1653489419161113598104370 14705034175914416730537984 false (from127 .of243_195 18 (by decide +kernel) 108579360859354769041 177288702931066945536 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4960468257483785746122802 44115102527743250191613952 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18667992335951056690 166020696663385964544 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 168011931022848331570 1494186269970473680896 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 8080668502454 13194139533312 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1512107379205356687922 13447676429734263128064 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4536322137616223747890 40343029289202789384192 false (interior .b41472_29874Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 13608966412849544317234 121029087867608368152576 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 13608966412853931294514 121029087867608368152576 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 13608966412855501689394 121029087867608368152576 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_4 : List Checked := [
  check 40826899238547308824882 363087263602825104457728 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 40826899238549652840754 363087263602825104457728 false (interior .b41472_40420Path 6 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 122480697715650728167474 1089261790808475313373184 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 367442093146940493340978 3267785372425425940119552 false (interior .b41472_26596Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 367442093146944915507250 3267785372425425940119552 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 367442093146945519487026 3267785372425425940119552 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 367442093146951691670322 3267785372425425940119552 false (interior .b124416_113842Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 367442093146951769690674 3267785372425425940119552 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1102326279440869060547122 9803356117276277820358656 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1102326279440900306383666 9803356117276277820358656 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9920936514967052159116594 88230205055486500383227904 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9920936514967087587692338 88230205055486500383227904 false (called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 477155394401464972 779100745302540288 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9920936514967412694356530 88230205055486500383227904 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9920936514967553881294642 88230205055486500383227904 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 29762809544901155007271474 264690615166459501149683712 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 112007954015219556658 996124179980315787264 false (interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1008071586143533511218 8965117619822842085376 false (interior .b124416_103090Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1008071586144066700594 8965117619822842085376 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1163616264355020 1899956092796928 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3024214758413516546866 26895352859468526256128 false (called .of729_548 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 3490848793061102 5699868278390784 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3024214758427252789810 26895352859468526256128 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_5 : List Checked := [
  check 9072644275233269443378 80686058578405578768384 false (interior .b41472_13490Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 27217932825698369947954 242058175735216736305152 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 27217932825701427595570 242058175735216736305152 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 27217932825721502994994 242058175735216736305152 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 244961395431285227226418 2178523581616950626746368 false (called .of729_76 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 282758752237904980 461689330549653504 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 244961395431298340898610 2178523581616950626746368 false (interior .b41472_19684Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 734884186293904367125810 6535570744850851880239104 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 848276256713725260 1385067991648960512 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2204652558881612075618098 19606712234552555640717312 false (called .of729_212 .of729_504 0 0 (by decide +kernel) (by decide +kernel) 636207192535288592 1038800993736720384 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2204652558882593680001074 19606712234552555640717312 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676644701370748722 58820136703657666922151936 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 318103596267643105 519400496868360192 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676644835671286578 58820136703657666922151936 false (called .of729_548 .of243_27 0 0 (by decide +kernel) (by decide +kernel) 7634486310423463000 12465611924840644608 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676644879028483890 58820136703657666922151936 false (interior .b124416_60594Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676645055630275122 58820136703657666922151936 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676645194885484338 58820136703657666922151936 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6613957676645401987288882 58820136703657666922151936 false (called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 318103596267649292 519400496868360192 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19841873029934099188621618 176460410110973000766455808 false (interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19841873029935165823119922 176460410110973000766455808 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 74671969343481727282 664082786653543858176 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 672047724094261334578 5976745079881894723584 false (interior .b41472_2404Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2016143172282720913714 17930235239645684170752 false (interior .b124416_113842Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_6 : List Checked := [
  check 2016143172282780389170 17930235239645684170752 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 96968022029537 158329674399744 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2016143172288985731634 17930235239645684170752 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6048429516822020345650 53790705718937052512256 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6048429516823938040882 53790705718937052512256 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6048429516850218213682 53790705718937052512256 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550463199741234 161372117156811157536768 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 20945092758362828 34199209670344704 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550465664542002 161372117156811157536768 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550466310261042 161372117156811157536768 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550481560750386 161372117156811157536768 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550545181954866 161372117156811157536768 false (called .of729_170 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 3490848793063366 5699868278390784 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 18145288550551831851826 161372117156811157536768 false (interior .b41472_26596Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 54435865651396731507250 484116351470433472610304 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 54435865651398286133554 484116351470433472610304 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 54435865651400269377586 484116351470433472610304 false (interior .b13824_4274Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 54435865651781122167346 484116351470433472610304 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 163307596954194282320434 1452349054411300417830912 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 163307596954194619437106 1452349054411300417830912 false (interior .b13824_12466Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 163307596954207483867186 1452349054411300417830912 false (interior .b13824_4274Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 163307596954247432540722 1452349054411300417830912 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 489922790862506605449778 4357047163233901253492736 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_7 : List Checked := [
  check 489922790862552145477426 4357047163233901253492736 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 489922790862572940939058 4357047163233901253492736 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 489922790862584357729074 4357047163233901253492736 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1469768372587788084854578 13071141489701703760478208 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117763249553804082 39213424469105111281434624 false (interior .b41472_17586Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117763252683350322 39213424469105111281434624 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117763286943961650 39213424469105111281434624 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117763338928689714 39213424469105111281434624 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117765306762166578 39213424469105111281434624 false (interior .b41472_16050Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4409305117766974072555570 39213424469105111281434624 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 13227915353290105083383602 117640273407315333844303872 false (called .of729_212 .of243_102 0 0 (by decide +kernel) (by decide +kernel) 3817243155211754480 6232805962420322304 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 149343938687531312434 1328165573307087716352 false (interior .b124416_77490Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 448031816063449975090 3984496719921263149056 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 448031816064231051826 3984496719921263149056 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1344095448187781799730 11953490159763789447168 false (called .of729_653 .of81_28 3 1 (by decide +kernel) (by decide +kernel) 252520890700 412316860416 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4032286344565441827634 35860470479291368341504 false (interior .b124416_113842Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 36290577100931136350002 322744234313622315073536 false (interior .b124416_106674Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 36290577100931329084210 322744234313622315073536 false (interior .b41472_28338Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 108871731302797183212082 968232702940866945220608 false (interior .b41472_26596Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 108871731302847842101042 968232702940866945220608 false (called .of729_48 .of81_25 0 0 (by decide +kernel) (by decide +kernel) 3927204892193484 6412351813189632 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_8 : List Checked := [
  check 326615193908381338437682 2904698108822600835661824 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 326615193908381938984498 2904698108822600835661824 false (interior .b4608_1202Path 14 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 326615193908393230957618 2904698108822600835661824 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 188505834825271356 307792887033102336 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 326615193908396651807794 2904698108822600835661824 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 326615193908400264021298 2904698108822600835661824 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 377011669650544204 615585774066204672 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 326615193908406467633458 2904698108822600835661824 false (interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 979845581725145920928818 8714094326467802506985472 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 565517504475810492 923378661099307008 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 979845581725244770583602 8714094326467802506985472 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2939536745175482510595634 26142282979403407520956416 false (interior .b13824_178Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2939536745175501711493426 26142282979403407520956416 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2939536745175501744952114 26142282979403407520956416 false (called .of729_170 .of729_386 0 9 (by decide +kernel) (by decide +kernel) 565517504475812752 923378661099307008 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2939536745175576522560050 26142282979403407520956416 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 8818610235526485545112370 78426848938210222562869248 false (called .of729_170 .of6561_1110 0 0 (by decide +kernel) (by decide +kernel) 1696552513427437563 2770135983297921024 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 26455830706578939312328498 235280546814630667688607744 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 26455830706581787315703602 235280546814630667688607744 false (called .of729_600 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 1272414385070598753 2077601987473440768 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 8064572689096283146546 71720940958582736683008 false (interior .b124416_6322Path 19 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 8064572689152493373746 71720940958582736683008 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 24193718067286365774130 215162822875748210049024 false (interior .b41472_40420Path 6 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 24193718067307765450546 215162822875748210049024 false (interior .b41472_30052Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 72581154201862590792754 645488468627244630147072 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_9 : List Checked := [
  check 72581154201864778221874 645488468627244630147072 false (interior .b124416_113842Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 72581154201866029386034 645488468627244630147072 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 72581154201887583914290 645488468627244630147072 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 72581154201897251184946 645488468627244630147072 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 217743462605597889565234 1936465405881733890441216 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 217743462605600144372530 1936465405881733890441216 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 217743462605773047170098 1936465405881733890441216 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 653230387816760509452082 5809396217645201671323648 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 653230387816763933626930 5809396217645201671323648 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 653230387817341285994290 5809396217645201671323648 false (called .of729_357 .of243_223 0 19 (by decide +kernel) (by decide +kernel) 31417639137550125 51298814505517056 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1959691163450281554997810 17428188652935605013970944 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1959691163450334543385138 17428188652935605013970944 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1959691163451146253950770 17428188652935605013970944 false (called .of729_67 .of729_188 0 0 (by decide +kernel) (by decide +kernel) 2945403669145081 4809263859892224 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1959691163451247967304754 17428188652935605013970944 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1131035008951722300 1846757322198614016 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1959691163455292607878194 17428188652935605013970944 false (interior .b4608_1202Path 20 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5879073490350847552979506 52284565958806815041912832 false (interior .b124416_51378Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5879073490351003490095666 52284565958806815041912832 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5879073490351159915238194 52284565958806815041912832 false (called .of729_87 .of81_73 15 0 (by decide +kernel) (by decide +kernel) 736350917286217 1202315964973056 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5879073490353785410495282 52284565958806815041912832 false (from127 .of243_104 12 (by decide +kernel) 386059949722188379285 630359832643793584128 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5879073490355860297972786 52284565958806815041912832 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 3393105026855391164 5540271966595842048 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_10 : List Checked := [
  check 5879073490384725946321714 52284565958806815041912832 false (interior .b41472_28338Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 17637220471053482079118642 156853697876420445125738496 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 17637220471054535983141426 156853697876420445125738496 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5376381792730798641202 47813960639055157788672 false (interior .b124416_20146Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 16129145378192157522226 143441881917165473366016 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 2327232528707050 3799912185593856 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 48387436134574980895282 430325645751496420098048 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 48387436134597328146994 430325645751496420098048 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 48387436134598174975282 430325645751496420098048 false (called .of729_13 .of243_0 0 12 (by decide +kernel) (by decide +kernel) 436356099132607 712483534798848 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403719441109810 1290976937254489260294144 false (from127 .of729_719 18 (by decide +kernel) 9532344437583961121 15564440312192434176 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403724281071922 1290976937254489260294144 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403728668049202 1290976937254489260294144 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403728689711410 1290976937254489260294144 false (interior .b124416_23730Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403729556443954 1290976937254489260294144 false (interior .b124416_113842Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403729595595826 1290976937254489260294144 false (called .of729_220 .of243_23 0 0 (by decide +kernel) (by decide +kernel) 83780371033453858 136796838681378816 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403743333290290 1290976937254489260294144 false (interior .b124416_114354Path 9 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308403850430419506 1290976937254489260294144 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 145162308404355394521394 1290976937254489260294144 false (interior .b13824_12978Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 435486925211175419228722 3872930811763467780882432 false (interior .b13824_12978Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 435486925211188585111858 3872930811763467780882432 false (interior .b41472_17586Path 7 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 435486925211195245998898 3872930811763467780882432 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_11 : List Checked := [
  check 435486925211200136225074 3872930811763467780882432 false (interior .b41472_19684Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 435486925211544384647986 3872930811763467780882432 false (interior .b13824_10930Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1306460775633591146531122 11618792435290403342647296 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1306460775633627611547442 11618792435290403342647296 false (interior .b41472_19684Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900582863614002 34856377305871210027941888 false (interior .b13824_4274Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900583866114354 34856377305871210027941888 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900698177410866 34856377305871210027941888 false (interior .b41472_17074Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900765299216178 34856377305871210027941888 false (called .of729_114 .of243_223 0 19 (by decide +kernel) (by decide +kernel) 188505834825271767 307792887033102336 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900766641899826 34856377305871210027941888 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3919382326900785969252658 34856377305871210027941888 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 35274440942105200325443378 313707395752840890251476992 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 35274440942105252026159666 313707395752840890251476992 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 35274440942106922634220082 313707395752840890251476992 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 35274440942106922637689906 313707395752840890251476992 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 35274440942106964158237490 313707395752840890251476992 false (interior .b41472_28338Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1194751509501272541490 10625324586456701730816 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3584254528487122833970 31875973759370105192448 false (interior .b41472_2404Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3584254528487214417970 31875973759370105192448 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3584254528487861572402 31875973759370105192448 false (called .of729_413 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 689550378876188 1125899906842624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3584254528502724022066 31875973759370105192448 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_12 : List Checked := [
  check 10752763585460322472498 95627921278110315577344 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10752763585465389440818 95627921278110315577344 false (called .of729_653 .of81_28 3 1 (by decide +kernel) (by decide +kernel) 2020167125612 3298534883328 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10752763585469986148914 95627921278110315577344 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10752763585470288138802 95627921278110315577344 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10752763585470630815026 95627921278110315577344 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10752763585537119488050 95627921278110315577344 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 32258290756377797010226 286883763834330946732032 false (from127 .of243_104 12 (by decide +kernel) 2118298763907495061 3458764513820540928 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 32258290756384910886706 286883763834330946732032 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 32258290756384931521330 286883763834330946732032 false (from127 .of243_104 12 (by decide +kernel) 2118298763907581077 3458764513820540928 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 32258290756394155599154 286883763834330946732032 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 32258290756623023247922 286883763834330946732032 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 96774872269154698690354 860651291502992840196096 false (from127 .of729_105 5 (by decide +kernel) 6354896291722742076 10376293541461622784 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 96774872269172747500594 860651291502992840196096 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 55853580688971324 91197892454252544 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 96774872269192369223986 860651291502992840196096 false (called .of729_90 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 13963395172243350 22799473113563136 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 290324616807450275647282 2581953874508978520588288 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 13963395172242230 22799473113563136 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 290324616807465178251058 2581953874508978520588288 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 290324616807592031982130 2581953874508978520588288 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422347633939250 7745861623526935561764864 false (from127 .of729_719 18 (by decide +kernel) 57194066625504140321 93386641873154605056 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422370903675698 7745861623526935561764864 false (interior .b124416_42162Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422392593937202 7745861623526935561764864 false (interior .b41472_40420Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_13 : List Checked := [
  check 870973850422393140116530 7745861623526935561764864 false (called .of729_220 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 502682226200724804 820781032088272896 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422407600244018 7745861623526935561764864 false (called .of729_76 .of81_69 0 0 (by decide +kernel) (by decide +kernel) 1005364452401452674 1641562064176545792 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422419302352178 7745861623526935561764864 false (called .of729_76 .of243_23 0 0 (by decide +kernel) (by decide +kernel) 1005364452401455154 1641562064176545792 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850422446531683122 7745861623526935561764864 false (called .of729_548 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 1005364452401460924 1641562064176545792 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 870973850423121105145906 7745861623526935561764864 false (interior .b124416_20146Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267056422192434 23237584870580806685294592 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 3016093357204322764 4924686192529637376 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267163805547570 23237584870580806685294592 false (called .of729_220 .of27_13 0 23 (by decide +kernel) (by decide +kernel) 1508046678602172760 2462343096264818688 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267179340272178 23237584870580806685294592 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267182149765170 23237584870580806685294592 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267257912865330 23237584870580806685294592 false (interior .b124416_37554Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2612921551267339078373170 23237584870580806685294592 false (called .of729_114 .of27_13 0 23 (by decide +kernel) (by decide +kernel) 125670556550182610 205195258022068224 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7838764653801165911640370 69712754611742420055883776 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7838764653801338099896114 69712754611742420055883776 false (called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 377011669650541836 615585774066204672 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7838764653801338423909938 69712754611742420055883776 false (interior .b41472_18610Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7838764653801516439474738 69712754611742420055883776 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7838764653801537972340786 69712754611742420055883776 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 23516293961403499724720434 209138263835227260167651328 false (interior .b124416_23730Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 23516293961404600036300594 209138263835227260167651328 false (interior .b41472_40420Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 23516293961404811161257778 209138263835227260167651328 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7168509056973108556594 63751947518740210384896 false (interior .b41472_35506Path 9 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_14 : List Checked := [
  check 7168509056974469432626 63751947518740210384896 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 8274604546513996 13510798882111488 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7168509056977579952434 63751947518740210384896 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7168509056996220899890 63751947518740210384896 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 7168509057005272401202 63751947518740210384896 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 8274604546520524 13510798882111488 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21505527170921563310386 191255842556220631154688 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21505527170922688844338 191255842556220631154688 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21505527170924592367666 191255842556220631154688 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21505527170924599480114 191255842556220631154688 false (called .of729_114 .of6561_342 0 2 (by decide +kernel) (by decide +kernel) 1034325568314259 1688849860263936 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 21505527171015742416178 191255842556220631154688 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 64516581512756506360882 573767527668661893464064 false (called .of729_220 .of243_211 0 0 (by decide +kernel) (by decide +kernel) 37235720459311532 60798594969501696 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 64516581512769032146738 573767527668661893464064 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 64516581512931443880754 573767527668661893464064 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 64516581513136958116402 573767527668661893464064 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 193549744538306659258930 1721302583005985680392192 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 193549744538308773188146 1721302583005985680392192 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 193549744538321246357554 1721302583005985680392192 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 193549744539141057319474 1721302583005985680392192 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233614913911243826 5163907749017957041176576 false (interior .b41472_10468Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233614930375680818 5163907749017957041176576 false (interior .b41472_7858Path 9 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233614963777653554 5163907749017957041176576 false (interior .b41472_28338Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_15 : List Checked := [
  check 580649233615184215314226 5163907749017957041176576 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 27926790344486966 45598946227126272 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233615391637506098 5163907749017957041176576 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233615393625920306 5163907749017957041176576 false (called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 10472546379183305 17099604835172352 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233615395261384754 5163907749017957041176576 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 580649233615395748107058 5163907749017957041176576 false (called .of729_170 .of729_257 0 7 (by decide +kernel) (by decide +kernel) 111707161377955339 182395784908505088 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1741947700844785183109938 15491723247053871123529728 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1741947700844837500332850 15491723247053871123529728 false (interior .b41472_41138Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1741947700846190805160498 15491723247053871123529728 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1741947700846242143441458 15491723247053871123529728 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5225843102534084137664818 46475169741161613370589184 false (interior .b124416_89266Path 16 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5225843102534115406368562 46475169741161613370589184 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5225843102534364944106802 46475169741161613370589184 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 6032186714408698956 9849372385059274752 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 5225843102534479711929394 46475169741161613370589184 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307600212314949682 139425509223484840111767552 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307602227299321138 139425509223484840111767552 false (called .of729_76 .of27_9 0 0 (by decide +kernel) (by decide +kernel) 18096560143225913016 29548117155177824256 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307602311193965362 139425509223484840111767552 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307603058937710386 139425509223484840111767552 false (interior .b41472_19684Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307603075993473586 139425509223484840111767552 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307603094372389426 139425509223484840111767552 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 15677529307604025950430514 139425509223484840111767552 false (interior .b124416_77490Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_16 : List Checked := [
  check 4779006037986780854578 42501298345826806923264 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 689550378876266 1125899906842624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 4779006038008524126514 42501298345826806923264 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 689550378876842 1125899906842624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 14337018113947634799154 127503895037480420769792 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 14337018113948019643186 127503895037480420769792 false (called .of729_170 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 2758201515504632 4503599627370496 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 14337018113949625650994 127503895037480420769792 false (called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 689550378876172 1125899906842624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 43011054341845701232690 382511685112441262309376 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 43011054341845752729394 382511685112441262309376 false (called .of729_212 .of243_84 0 0 (by decide +kernel) (by decide +kernel) 12411906819770938 20266198323167232 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 43011054341847119598130 382511685112441262309376 false (interior .b41472_2404Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 43011054342033749348914 382511685112441262309376 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 43011054342166590968626 382511685112441262309376 false (called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 775744176236745 1266637395197952 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 129033163025543424247858 1147535055337323786928128 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 129033163025643633993010 1147535055337323786928128 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489076598952677170 3442605166011971360784384 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489076629713602354 3442605166011971360784384 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489076630553495602 3442605166011971360784384 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489076939791140914 3442605166011971360784384 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489078287334056242 3442605166011971360784384 false (interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 387099489078297110172466 3442605166011971360784384 false (called .of729_87 .of2187_1330 0 0 (by decide +kernel) (by decide +kernel) 6981697586126733 11399736556781568 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229794238351666 10327815498035914082353152 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229796512434226 10327815498035914082353152 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_17 : List Checked := [
  check 1161298467229800855206962 10327815498035914082353152 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 670242968267627068 1094374709451030528 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229825192315186 10327815498035914082353152 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229861742250034 10327815498035914082353152 false (interior .b41472_22194Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229919926468402 10327815498035914082353152 false (interior .b41472_29874Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467229936156139314 10327815498035914082353152 false (interior .b13824_8882Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 1161298467234852542053426 10327815498035914082353152 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 670242968268162364 1094374709451030528 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689408611676722 30983446494107742247059456 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689477142426418 30983446494107742247059456 false (interior .b41472_35506Path 9 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689483727751474 30983446494107742247059456 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689562802100530 30983446494107742247059456 false (interior .b4608_1202Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689563068666418 30983446494107742247059456 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689571765927730 30983446494107742247059456 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689575532677426 30983446494107742247059456 false (interior .b41472_10468Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689585156245810 30983446494107742247059456 false (interior .b124416_103090Path 20 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401689661415083826 30983446494107742247059456 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401692461767315250 30983446494107742247059456 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401702736074079282 30983446494107742247059456 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 2010728904804294076 3283124128353091584 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 3483895401704647493406514 30983446494107742247059456 false (called .of729_212 .of243_239 0 1 (by decide +kernel) (by decide +kernel) 1005364452402248308 1641562064176545792 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205066803153210162 92950339482323226741178368 false (interior .b41472_17586Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068202701108018 92950339482323226741178368 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_18 : List Checked := [
  check 10451686205068382141102386 92950339482323226741178368 false (called .of729_90 .of243_142 0 11 (by decide +kernel) (by decide +kernel) 1508046678602165526 2462343096264818688 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068455173181490 92950339482323226741178368 false (interior .b124416_20146Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068527637794610 92950339482323226741178368 false (called .of729_114 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 502682226200723126 820781032088272896 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068608575517490 92950339482323226741178368 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068672504379698 92950339482323226741178368 false (called .of729_90 .of2187_2182 0 0 (by decide +kernel) (by decide +kernel) 1508046678602173218 2462343096264818688 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068698699131698 92950339482323226741178368 false (interior .b13824_8882Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068729162025266 92950339482323226741178368 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205068843744136242 92950339482323226741178368 false (interior .b13824_12466Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205069030577719602 92950339482323226741178368 false (interior .b124416_23730Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 10451686205069351999004466 92950339482323226741178368 false (interior .b41472_3762Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615204609426871090 278851018446969680223535104 false (from127 .of729_719 18 (by decide +kernel) 2058986398518150192161 3361919107433565782016 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615204667348749106 278851018446969680223535104 false (interior .b41472_17586Path 8 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615205353360161842 278851018446969680223535104 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 18096560143226008252 29548117155177824256 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615206187664083250 278851018446969680223535104 false (called .of729_220 .of729_507 3 8 (by decide +kernel) (by decide +kernel) 282758752237907759 461689330549653504 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615206189657457970 278851018446969680223535104 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 36193120286452193740 59096234310355648512 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615207064220173618 278851018446969680223535104 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 36193120286452379084 59096234310355648512 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615207105347264818 278851018446969680223535104 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 31355058615219941681173042 278851018446969680223535104 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9558012075964157606194 85002596691653613846528 false (called .of729_90 .of2187_114 0 0 (by decide +kernel) (by decide +kernel) 1379100757752284 2251799813685248 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 9558012075965138953522 85002596691653613846528 false (interior .b124416_77490Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_19 : List Checked := [
  check 9558012076003794603826 85002596691653613846528 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 28674036227992437107506 255007790074960841539584 false (interior .b41472_41138Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 28674036228020765598514 255007790074960841539584 false (called .of729_548 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 33098418186082030 54043195528445952 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108683677551527218 765023370224882524618752 false (called .of729_76 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 99295254558164556 162129586585337856 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108683688631062322 765023370224882524618752 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108683693221390642 765023370224882524618752 false (interior .b41472_13490Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108683730978001714 765023370224882524618752 false (called .of729_87 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 1551488352471497 2533274790395904 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108683761746331954 765023370224882524618752 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108684066152139058 765023370224882524618752 false (interior .b41472_100Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108684156118203442 765023370224882524618752 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 49647627279132988 81064793292668928 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 86022108684333292593970 765023370224882524618752 false (called .of729_548 .of729_86 0 0 (by decide +kernel) (by decide +kernel) 99295254558303525 162129586585337856 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051032237118002 2295070110674647573856256 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051061185679922 2295070110674647573856256 false (interior .b41472_21682Path 10 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051072849444914 2295070110674647573856256 false (interior .b41472_10468Path 13 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051074787207986 2295070110674647573856256 false (interior .b13824_8882Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051076066338098 2295070110674647573856256 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051079287095090 2295070110674647573856256 false (interior .b4608_2738Path 5 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051079505463602 2295070110674647573856256 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051082669429298 2295070110674647573856256 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326051134882859314 2295070110674647573856256 false (interior .b41472_18610Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_20 : List Checked := [
  check 258066326052980229556018 2295070110674647573856256 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 258066326052984037950514 2295070110674647573856256 false (called .of243_123 .of729_435 13 0 (by decide +kernel) (by decide +kernel) 86193797359636 140737488355328 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153097266090802 6885210332023942721568768 false (interior .b124416_42162Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153097914012466 6885210332023942721568768 false (called .of729_656 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 148942881837246833 243194379878006784 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153201663775282 6885210332023942721568768 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153237807070258 6885210332023942721568768 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 446828645511755324 729583139634020352 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153238890957106 6885210332023942721568768 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153254473752370 6885210332023942721568768 false (called .of729_67 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 1163616264353533 1899956092796928 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153258108814642 6885210332023942721568768 false (called .of729_76 .of729_188 0 0 (by decide +kernel) (by decide +kernel) 893657291023514952 1459166279268040704 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153285012984370 6885210332023942721568768 false (interior .b41472_23140Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153459704017714 6885210332023942721568768 false (interior .b41472_26596Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 774198978153859555411762 6885210332023942721568768 false (interior .b41472_19684Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459289271833138 20655630996071828164706304 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459589282550578 20655630996071828164706304 false (called .of729_413 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 446828645511750940 729583139634020352 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459593945699122 20655630996071828164706304 false (called .of729_87 .of243_157 0 2 (by decide +kernel) (by decide +kernel) 41890185516726665 68398419340689408 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459602627002930 20655630996071828164706304 false (interior .b124416_51378Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459655644975922 20655630996071828164706304 false (interior .b41472_10468Path 7 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459714836505394 20655630996071828164706304 false (called .of729_548 .of243_23 0 0 (by decide +kernel) (by decide +kernel) 2680971873070532250 4377498837804122112 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934459749507892274 20655630996071828164706304 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934461580626773810 20655630996071828164706304 false (interior .b41472_19684Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_21 : List Checked := [
  check 2322596934461589226820146 20655630996071828164706304 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 2322596934461638608832306 20655630996071828164706304 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378766986776370 61966892988215484494118912 false (called .of729_600 .of27_9 0 0 (by decide +kernel) (by decide +kernel) 335121484133813197 547187354725515264 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378780288881202 61966892988215484494118912 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378782143138098 61966892988215484494118912 false (interior .b124416_6322Path 19 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378805134477618 61966892988215484494118912 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378806709519666 61966892988215484494118912 false (called .of729_76 .of243_157 0 1 (by decide +kernel) (by decide +kernel) 8042915619211525165 13132496513412366336 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378821441931570 61966892988215484494118912 false (interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803378959228727858 61966892988215484494118912 false (interior .b124416_75954Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379137240928818 61966892988215484494118912 false (interior .b41472_33508Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379204262185266 61966892988215484494118912 false (interior .b41472_1714Path 14 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379345820449842 61966892988215484494118912 false (called .of729_220 .of81_64 0 0 (by decide +kernel) (by decide +kernel) 4021457809605819708 6566248256706183168 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379570294428210 61966892988215484494118912 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379570562487090 61966892988215484494118912 false (called .of729_87 .of81_28 0 0 (by decide +kernel) (by decide +kernel) 125670556550182609 205195258022068224 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803379573355013426 61966892988215484494118912 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 6967790803381579945399090 61966892988215484494118912 false (called .of729_413 .of729_269 0 0 (by decide +kernel) (by decide +kernel) 1340485936535352148 2188749418902061056 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410136345984180530 185900678964646453482356736 false (interior .b4608_1202Path 2 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410136346018072370 185900678964646453482356736 false (interior .b41472_30052Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410136346806768434 185900678964646453482356736 false (called .of729_170 .of243_22 0 0 (by decide +kernel) (by decide +kernel) 4021457809605759992 6566248256706183168 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410137056642322226 185900678964646453482356736 false (interior .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
private def segment0_22 : List Checked := [
  check 20903372410137411927034162 185900678964646453482356736 false (interior .b124416_103090Path 20 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410137432118039090 185900678964646453482356736 false (interior .b41472_12772Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410137450285316402 185900678964646453482356736 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 3016093357204349226 4924686192529637376 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 20903372410229055688946482 185900678964646453482356736 false (interior .b4608_1202Path 21 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19116024151929968019250 170005193383307227693056 false (interior .b41472_40420Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19116024151931564555314 170005193383307227693056 false (called .of729_220 .of81_25 0 0 (by decide +kernel) (by decide +kernel) 11032806062018624 18014398509481984 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19116024152020442749234 170005193383307227693056 false (interior .b4608_1202Path 3 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 19116024152060575450162 170005193383307227693056 false (interior .b13824_11442Path 12 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 57348072455790833712946 510015580149921683079168 false (called .of729_653 .of81_28 0 1 (by decide +kernel) (by decide +kernel) 16161337004908 26388279066624 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 57348072455792709915442 510015580149921683079168 false (called .of729_170 .of19683_10707 0 6 (by decide +kernel) (by decide +kernel) 11032806062018554 18014398509481984 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 57348072455794465531186 510015580149921683079168 false (interior .b41472_28338Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 57348072455795445422386 510015580149921683079168 false (interior .b124416_8370Path 1 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel),
  check 57348072455796888647986 510015580149921683079168 false (called .of729_90 .of729_491 0 12 (by decide +kernel) (by decide +kernel) 8274604546514026 13510798882111488 _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel)]
def page0 : List Checked := segment0_0 ++ segment0_1 ++ segment0_2 ++ segment0_3 ++ segment0_4 ++ segment0_5 ++ segment0_6 ++ segment0_7 ++ segment0_8 ++ segment0_9 ++ segment0_10 ++ segment0_11 ++ segment0_12 ++ segment0_13 ++ segment0_14 ++ segment0_15 ++ segment0_16 ++ segment0_17 ++ segment0_18 ++ segment0_19 ++ segment0_20 ++ segment0_21 ++ segment0_22

theorem size0 : page0.length=453 := by decide +kernel
#print axioms size0
end CollatzConjecture.RaySiblingShift
