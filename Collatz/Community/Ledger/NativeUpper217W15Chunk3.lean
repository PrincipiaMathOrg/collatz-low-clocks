import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.NativeUpper217W15C3
def chunk : List CollatzConjecture.NativeUpperPathAPI.Form := [
  ⟨1552105913343005741211339058,1566767862220559410419204096,84⟩,
  ⟨4656317740029017223668844850,4700303586661678231257612288,84⟩,
  ⟨18625270960116068893878274354,18801214346646712925030449152,86⟩,
  ⟨12416847306744045928963262770,12534142897764475283353632768,87⟩,
  ⟨466157542302404510549840434,470561093629261335377215488,68⟩,
  ⟨13968953220087051669708509746,14100910759985034693772836864,84⟩,
  ⟨14352717637207964368890890290,14488300402817981343319719936,46⟩,
  ⟨945034906153610822646106162,953962166440690129601298432,50⟩,
  ⟨8505314155382497403730004018,8585659497966211166411685888,50⟩,
  ⟨1493388493674841793791920178,1507495769190226377641558016,57⟩,
  ⟨349618156726803382902327346,352920820221946001532911616,66⟩,
  ⟨18879380463247382678125807666,19057724291985084082777227264,67⟩,
  ⟨1398472626907213532030437426,1411683280887784006131646464,68⟩,
  ⟨16781671522886562379869587506,16940199370653408073579757568,70⟩,
  ⟨138120753274786521674811442,139425509223484840111767552,71⟩,
  ⟨1243086779473078694686361650,1254829583011363561005907968,71⟩,
  ⟨4972347117892314779166574642,5019318332045454244023631872,73⟩,
  ⟨14917041353676944337780475954,15057954996136362732070895616,73⟩,
  ⟨3314898078594876519800244274,3346212221363636162682421248,74⟩,
  ⟨491096011643685410355415090,495735143905723875952951296,76⟩,
  ⟨982192023287370820851206194,991470287811447751905902592,77⟩,
  ⟨8839728209586337385159985202,8923232590303029767153123328,77⟩,
  ⟨24251654895984464575465522,24480747847196240787800064,78⟩,
  ⟨15715072372597933129383151666,15863524604983164030494441472,81⟩,
  ⟨388026478335751435313088562,391691965555139852604801024,82⟩,
  ⟨20953429830130577504683034674,21151366139977552040659255296,83⟩,
  ⟨9312635480058034447118895154,9400607173323356462515224576,85⟩,
  ⟨2069474551124007654906791986,2089023816294079213892272128,86⟩,
  ⟨2069474551124007655510771762,2089023816294079213892272128,86⟩,
  ⟨6208423653372022964699138098,6267071448882237641676816384,86⟩,
  ⟨12416847306744045925914773554,12534142897764475283353632768,87⟩,
  ⟨2759299401498676874061154354,2785365088392105618523029504,88⟩,
  ⟨5518598802997353746752735282,5570730176784211237046059008,89⟩,
  ⟨16555796408992061238727018546,16712190530352633711138177024,89⟩,
  ⟨16555796408992061239029008434,16712190530352633711138177024,89⟩,
  ⟨11037197605994707492739876914,11141460353568422474092118016,90⟩,
  ⟨11340418873843329871695876658,11447545997288281555215581184,52⟩,
  ⟨3360124110768394036040208946,3391865480678009349693505536,55⟩,
  ⟨10080372332305182107980567090,10175596442034028049080516608,55⟩,
  ⟨5973553974699367175195234866,6029983076760905510566232064,59⟩,
  ⟨1398472626907213531636863538,1411683280887784006131646464,68⟩,
  ⟨1964384046574741642657174066,1982940575622895503811805184,78⟩,
  ⟨1309589364383161094121493042,1321960383748597002541203456,79⟩,
  ⟨582039717503627151438287410,587537948332709778907201536,81⟩,
  ⟨258684318890500956837679666,261127977036759901736534016,83⟩,
  ⟨2328158870014508612186837554,2350151793330839115628806144,83⟩,
  ⟨6984476610043525835212493362,7050455379992517346886418432,83⟩,
  ⟨9312635480058034445517361714,9400607173323356462515224576,85⟩,
  ⟨689824850374669218318422578,696341272098026404630757376,86⟩,
  ⟨18625270960116068893984592434,18801214346646712925030449152,86⟩,
  ⟨8277898204496030619654722098,8356095265176316855569088512,88⟩,
  ⟨11037197605994707492648292914,11141460353568422474092118016,90⟩,
  ⟨4719845115811845669334585906,4764431072996271020694306816,65⟩,
  ⟨9439690231623691338599141938,9528862145992542041388613632,66⟩,
  ⟨2796945253814427063203697202,2823366561775568012263292928,69⟩,
  ⟨2796945253814427064411656754,2823366561775568012263292928,69⟩,
  ⟨828724519648719129753195058,836553055340909040670605312,72⟩,
  ⟨218264894063860182512603698,220326730624766167090200576,78⟩,
  ⟨5893152139724224924811563570,5948821726868686511435415552,78⟩,
  ⟨97006619583937858933396018,97922991388784963151200256,80⟩,
  ⟨13968953220087051670354956850,14100910759985034693772836864,84⟩,
  ⟨1379649700749338436566815282,1392682544196052809261514752,87⟩,
  ⟨8960330962049050762798523698,9044974615141358265849348096,58⟩,
  ⟨15929477265864979133878592818,16079954871362414694843285504,62⟩,
  ⟨155385847434134836850812210,156853697876420445125738496,68⟩,
]
theorem ready_chunk {f : CollatzConjecture.NativeUpperPathAPI.Form} (hf : f ∈ chunk) : CollatzConjecture.NativeProfileFlow.Ready 19780642372698807634 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 1552105913343005741211339058 1566767862220559410419204096 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 4656317740029017223668844850 4700303586661678231257612288 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 18625270960116068893878274354 18801214346646712925030449152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 12416847306744045928963262770 12534142897764475283353632768 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_21682Path 10 (by decide) 466157542302404510549840434 470561093629261335377215488 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_21682Path 10 (by decide) 13968953220087051669708509746 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 14352717637207964368890890290 14488300402817981343319719936 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 945034906153610822646106162 953962166440690129601298432 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 8505314155382497403730004018 8585659497966211166411685888 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1493388493674841793791920178 1507495769190226377641558016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 349618156726803382902327346 352920820221946001532911616 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 18879380463247382678125807666 19057724291985084082777227264 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1398472626907213532030437426 1411683280887784006131646464 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 16781671522886562379869587506 16940199370653408073579757568 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 138120753274786521674811442 139425509223484840111767552 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 1243086779473078694686361650 1254829583011363561005907968 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 4972347117892314779166574642 5019318332045454244023631872 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 14917041353676944337780475954 15057954996136362732070895616 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 3314898078594876519800244274 3346212221363636162682421248 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 491096011643685410355415090 495735143905723875952951296 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 982192023287370820851206194 991470287811447751905902592 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 8839728209586337385159985202 8923232590303029767153123328 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 24251654895984464575465522 24480747847196240787800064 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 15715072372597933129383151666 15863524604983164030494441472 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 388026478335751435313088562 391691965555139852604801024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 20953429830130577504683034674 21151366139977552040659255296 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 9312635480058034447118895154 9400607173323356462515224576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 2069474551124007654906791986 2089023816294079213892272128 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 2069474551124007655510771762 2089023816294079213892272128 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 6208423653372022964699138098 6267071448882237641676816384 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 12416847306744045925914773554 12534142897764475283353632768 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 2759299401498676874061154354 2785365088392105618523029504 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 5518598802997353746752735282 5570730176784211237046059008 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 16555796408992061238727018546 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 16555796408992061239029008434 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_22194Path 0 (by decide) 11037197605994707492739876914 11141460353568422474092118016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 11340418873843329871695876658 11447545997288281555215581184 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 3360124110768394036040208946 3391865480678009349693505536 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 10080372332305182107980567090 10175596442034028049080516608 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 5973553974699367175195234866 6029983076760905510566232064 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 1398472626907213531636863538 1411683280887784006131646464 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 1964384046574741642657174066 1982940575622895503811805184 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 1309589364383161094121493042 1321960383748597002541203456 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 582039717503627151438287410 587537948332709778907201536 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 258684318890500956837679666 261127977036759901736534016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 2328158870014508612186837554 2350151793330839115628806144 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 6984476610043525835212493362 7050455379992517346886418432 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 9312635480058034445517361714 9400607173323356462515224576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 689824850374669218318422578 696341272098026404630757376 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 18625270960116068893984592434 18801214346646712925030449152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 8277898204496030619654722098 8356095265176316855569088512 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_23140Path 0 (by decide) 11037197605994707492648292914 11141460353568422474092118016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 4719845115811845669334585906 4764431072996271020694306816 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 9439690231623691338599141938 9528862145992542041388613632 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 2796945253814427063203697202 2823366561775568012263292928 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 2796945253814427064411656754 2823366561775568012263292928 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 828724519648719129753195058 836553055340909040670605312 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 218264894063860182512603698 220326730624766167090200576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 5893152139724224924811563570 5948821726868686511435415552 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 97006619583937858933396018 97922991388784963151200256 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 13968953220087051670354956850 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_2404Path 0 (by decide) 1379649700749338436566815282 1392682544196052809261514752 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 8960330962049050762798523698 9044974615141358265849348096 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 15929477265864979133878592818 16079954871362414694843285504 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 155385847434134836850812210 156853697876420445125738496 (by decide) (by decide)
end CollatzConjecture.NativeUpper217W15C3
