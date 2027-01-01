import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.NativeUpper217W15C4
def chunk : List CollatzConjecture.NativeUpperPathAPI.Form := [
  ⟨207181129912179782531507506,209138263835227260167651328,70⟩,
  ⟨621543389736539347373090098,627414791505681780502953984,70⟩,
  ⟨7458520676838472168769152306,7528977498068181366035447808,72⟩,
  ⟨184161004366382028895642930,185900678964646453482356736,73⟩,
  ⟨736644017465528115552412978,743602715858585813929426944,75⟩,
  ⟨6629796157189753038482007346,6692424442727272325364842496,75⟩,
  ⟨8839728209586337387525006642,8923232590303029767153123328,77⟩,
  ⟨1309589364383161093860189490,1321960383748597002541203456,79⟩,
  ⟨2619178728766322188515632434,2643920767497194005082406912,80⟩,
  ⟨7857536186298966564721485106,7931762302491582015247220736,80⟩,
  ⟨776052956671502872527594802,783383931110279705209602048,83⟩,
  ⟨4656317740029017223438361906,4700303586661678231257612288,84⟩,
  ⟨13968953220087051671905592626,14100910759985034693772836864,84⟩,
  ⟨3104211826686011482228483378,3133535724441118820838408192,85⟩,
  ⟨9312635480058034447067997490,9400607173323356462515224576,85⟩,
  ⟨6208423653372022964648240434,6267071448882237641676816384,86⟩,
  ⟨18625270960116068901575025970,18801214346646712925030449152,86⟩,
  ⟨12416847306744045929487754546,12534142897764475283353632768,87⟩,
  ⟨5518598802997353746399847730,5570730176784211237046059008,89⟩,
  ⟨11037197605994707492990969138,11141460353568422474092118016,90⟩,
  ⟨2520093083076295527048071986,2543899110508507012270129152,53⟩,
  ⟨1048854470180410148745562930,1058762460665838004598734848,66⟩,
  ⟨4195417880721640594921933618,4235049842663352018394939392,68⟩,
  ⟨414362259824359565063015218,418276527670454520335302656,71⟩,
  ⟨14917041353676944335122385714,15057954996136362732070895616,73⟩,
  ⟨14917041353676944337538304818,15057954996136362732070895616,73⟩,
  ⟨2759299401498676876234902322,2785365088392105618523029504,88⟩,
  ⟨11037197605994707500047452978,11141460353568422474092118016,90⟩,
  ⟨98330106579413451444472114,99258980687422312931131392,61⟩,
  ⟨8390835761443281189855447346,8470099685326704036789878784,69⟩,
  ⟨13259592314379506077801007410,13384848885454544650729684992,76⟩,
  ⟨11786304279448449846917613874,11897643453737373022870831104,79⟩,
  ⟨1746119152510881458787076402,1762613844998129336721604608,81⟩,
  ⟨20953429830130577504069896498,21151366139977552040659255296,83⟩,
  ⟨4656317740029017223480101170,4700303586661678231257612288,84⟩,
  ⟨6208423653372022964689979698,6267071448882237641676816384,86⟩,
  ⟨2359922557905922834667330866,2382215536498135510347153408,64⟩,
  ⟨17010628310764994807508800050,17171318995932422332823371776,51⟩,
  ⟨9711615464633427309662770,9803356117276277820358656,64⟩,
  ⟨58269692787800563809817138,58820136703657666922151936,65⟩,
  ⟨155385847434134836810125874,156853697876420445125738496,68⟩,
  ⟨16781671522886562379778003506,16940199370653408073579757568,70⟩,
  ⟨184161004366382028854956594,185900678964646453482356736,73⟩,
  ⟨9944694235784629558381941298,10038636664090908488047263744,74⟩,
  ⟨2209932052396584346395120178,2230808147575757441788280832,75⟩,
  ⟨2209932052396584348811039282,2230808147575757441788280832,75⟩,
  ⟨4041942482664077623333426,4080124641199373464633344,77⟩,
  ⟨8839728209586337383860441650,8923232590303029767153123328,77⟩,
  ⟨17679456419172674770368762418,17846465180606059534306246656,78⟩,
  ⟨15715072372597933133217436210,15863524604983164030494441472,81⟩,
  ⟨3492238305021762917641261618,3525227689996258673443209216,82⟩,
  ⟨20953429830130577505799410226,21151366139977552040659255296,83⟩,
  ⟨1552105913343005741581898290,1566767862220559410419204096,84⟩,
  ⟨344912425187334609194226226,348170636049013202315378688,85⟩,
  ⟨3104211826686011483395756594,3133535724441118820838408192,85⟩,
  ⟨9312635480058034447027311154,9400607173323356462515224576,85⟩,
  ⟨6208423653372022964607554098,6267071448882237641676816384,86⟩,
  ⟨4138949102248015311674315314,4178047632588158427784544256,87⟩,
  ⟨12416847306744045929447068210,12534142897764475283353632768,87⟩,
  ⟨5518598802997353746963141170,5570730176784211237046059008,89⟩,
  ⟨16555796408992061238937424434,16712190530352633711138177024,89⟩,
  ⟨8390835761443281189990604594,8470099685326704036789878784,69⟩,
  ⟨17920661924098101525645348658,18089949230282716531698696192,59⟩,
  ⟨2486173558946157389621219122,2509659166022727122011815936,72⟩,
  ⟨17679456419172674770568466226,17846465180606059534306246656,78⟩,
]
theorem ready_chunk {f : CollatzConjecture.NativeUpperPathAPI.Form} (hf : f ∈ chunk) : CollatzConjecture.NativeProfileFlow.Ready 19780642372698807634 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 207181129912179782531507506 209138263835227260167651328 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 621543389736539347373090098 627414791505681780502953984 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 7458520676838472168769152306 7528977498068181366035447808 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 184161004366382028895642930 185900678964646453482356736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 736644017465528115552412978 743602715858585813929426944 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 6629796157189753038482007346 6692424442727272325364842496 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 8839728209586337387525006642 8923232590303029767153123328 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 1309589364383161093860189490 1321960383748597002541203456 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 2619178728766322188515632434 2643920767497194005082406912 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 7857536186298966564721485106 7931762302491582015247220736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 776052956671502872527594802 783383931110279705209602048 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 4656317740029017223438361906 4700303586661678231257612288 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 13968953220087051671905592626 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 3104211826686011482228483378 3133535724441118820838408192 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 9312635480058034447067997490 9400607173323356462515224576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 6208423653372022964648240434 6267071448882237641676816384 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 18625270960116068901575025970 18801214346646712925030449152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 12416847306744045929487754546 12534142897764475283353632768 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 5518598802997353746399847730 5570730176784211237046059008 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 0 (by decide) 11037197605994707492990969138 11141460353568422474092118016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 2520093083076295527048071986 2543899110508507012270129152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 1048854470180410148745562930 1058762460665838004598734848 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 4195417880721640594921933618 4235049842663352018394939392 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 414362259824359565063015218 418276527670454520335302656 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 14917041353676944335122385714 15057954996136362732070895616 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 14917041353676944337538304818 15057954996136362732070895616 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 2759299401498676876234902322 2785365088392105618523029504 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_28338Path 4 (by decide) 11037197605994707500047452978 11141460353568422474092118016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 98330106579413451444472114 99258980687422312931131392 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 8390835761443281189855447346 8470099685326704036789878784 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 13259592314379506077801007410 13384848885454544650729684992 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 11786304279448449846917613874 11897643453737373022870831104 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 1746119152510881458787076402 1762613844998129336721604608 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 20953429830130577504069896498 21151366139977552040659255296 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 4656317740029017223480101170 4700303586661678231257612288 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 0 (by decide) 6208423653372022964689979698 6267071448882237641676816384 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_31204Path 3 (by decide) 2359922557905922834667330866 2382215536498135510347153408 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 17010628310764994807508800050 17171318995932422332823371776 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 9711615464633427309662770 9803356117276277820358656 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 58269692787800563809817138 58820136703657666922151936 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 155385847434134836810125874 156853697876420445125738496 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 16781671522886562379778003506 16940199370653408073579757568 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 184161004366382028854956594 185900678964646453482356736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 9944694235784629558381941298 10038636664090908488047263744 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 2209932052396584346395120178 2230808147575757441788280832 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 2209932052396584348811039282 2230808147575757441788280832 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 4041942482664077623333426 4080124641199373464633344 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 8839728209586337383860441650 8923232590303029767153123328 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 17679456419172674770368762418 17846465180606059534306246656 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 15715072372597933133217436210 15863524604983164030494441472 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 3492238305021762917641261618 3525227689996258673443209216 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 20953429830130577505799410226 21151366139977552040659255296 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 1552105913343005741581898290 1566767862220559410419204096 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 344912425187334609194226226 348170636049013202315378688 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 3104211826686011483395756594 3133535724441118820838408192 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 9312635480058034447027311154 9400607173323356462515224576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 6208423653372022964607554098 6267071448882237641676816384 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 4138949102248015311674315314 4178047632588158427784544256 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 12416847306744045929447068210 12534142897764475283353632768 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 5518598802997353746963141170 5570730176784211237046059008 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_33508Path 0 (by decide) 16555796408992061238937424434 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_34660Path 14 (by decide) 8390835761443281189990604594 8470099685326704036789878784 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 17920661924098101525645348658 18089949230282716531698696192 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 2486173558946157389621219122 2509659166022727122011815936 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_37042Path 0 (by decide) 17679456419172674770568466226 17846465180606059534306246656 (by decide) (by decide)
end CollatzConjecture.NativeUpper217W15C4
