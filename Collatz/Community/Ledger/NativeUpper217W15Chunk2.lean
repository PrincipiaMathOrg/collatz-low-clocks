import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000

namespace CollatzConjecture.NativeUpper217W15C2
def chunk : List CollatzConjecture.NativeUpperPathAPI.Form := [
  ⟨6984476610043525835747903794,7050455379992517346886418432,83⟩,
  ⟨18625270960116068893916023090,18801214346646712925030449152,86⟩,
  ⟨16555796408992061236150946098,16712190530352633711138177024,89⟩,
  ⟨16555796408992061239170844978,16712190530352633711138177024,89⟩,
  ⟨2654912877644163188962773298,2679992478560402449140547584,61⟩,
  ⟨2796945253814427063286122802,2823366561775568012263292928,69⟩,
  ⟨14917041353676944337469327666,15057954996136362732070895616,73⟩,
  ⟨368322008732764057722308914,371801357929292906964713472,74⟩,
  ⟨436529788127720364433623346,440653461249532334180401152,79⟩,
  ⟨15715072372597933129977973042,15863524604983164030494441472,81⟩,
  ⟨6984476610043525835294918962,7050455379992517346886418432,83⟩,
  ⟨20953429830130577505579845938,21151366139977552040659255296,83⟩,
  ⟨517368637781001913687755058,522255954073519803473068032,84⟩,
  ⟨13968953220087051670437382450,14100910759985034693772836864,84⟩,
  ⟨18625270960116068894067018034,18801214346646712925030449152,86⟩,
  ⟨12416847306744045929227503922,12534142897764475283353632768,87⟩,
  ⟨11037197605994707492730718514,11141460353568422474092118016,90⟩,
  ⟨24006373676614612193842,24233149581890213117952,49⟩,
  ⟨1417552359230416233947763250,1430943249661035194401947648,49⟩,
  ⟨20160744664610364216193094194,20351192884068056098161033216,56⟩,
  ⟨663728219411040797272609330,669998119640100612285136896,59⟩,
  ⟨21851134795425211434701362,22057551263871625095806976,62⟩,
  ⟨5309825755288326377992655410,5359984957120804898281095168,62⟩,
  ⟨3146563410541230446548390450,3176287381997514013796204544,66⟩,
  ⟨18879380463247382677430243890,19057724291985084082777227264,67⟩,
  ⟨8390835761443281192188940850,8470099685326704036789878784,69⟩,
  ⟨5593890507628854126639354418,5646733123551136024526585856,70⟩,
  ⟨552483013099146086424810034,557702036893939360447070208,73⟩,
  ⟨1657449039297438259738350130,1673106110681818081341210624,73⟩,
  ⟨3314898078594876521520599602,3346212221363636162682421248,74⟩,
  ⟨245548005821842705015935538,247867571952861937976475648,75⟩,
  ⟨4419864104793168692418220594,4461616295151514883576561664,76⟩,
  ⟨13259592314379506077718581810,13384848885454544650729684992,76⟩,
  ⟨2946576069862112462138806834,2974410863434343255717707776,77⟩,
  ⟨1964384046574741641147224626,1982940575622895503811805184,78⟩,
  ⟨17679456419172674770972742194,17846465180606059534306246656,78⟩,
  ⟨7857536186298966564680798770,7931762302491582015247220736,80⟩,
  ⟨7857536186298966565888758322,7931762302491582015247220736,80⟩,
  ⟨15715072372597933130197537330,15863524604983164030494441472,81⟩,
  ⟨1164079435007254305524453938,1175075896665419557814403072,82⟩,
  ⟨10476714915065288752783725106,10575683069988776020329627648,82⟩,
  ⟨6984476610043525834910503474,7050455379992517346886418432,83⟩,
  ⟨13968953220087051670656946738,14100910759985034693772836864,84⟩,
  ⟨13968953220087051673072865842,14100910759985034693772836864,84⟩,
  ⟨1034737275562003827442618930,1044511908147039606946136064,85⟩,
  ⟨3104211826686011480375857714,3133535724441118820838408192,85⟩,
  ⟨9312635480058034447631290930,9400607173323356462515224576,85⟩,
  ⟨4138949102248015309862375986,4178047632588158427784544256,87⟩,
  ⟨2759299401498676878197428786,2785365088392105618523029504,88⟩,
  ⟨16555796408992061241957323314,16712190530352633711138177024,89⟩,
  ⟨19889388471569259117826989874,20077273328181816976094527488,75⟩,
  ⟨10080372332305182108176238898,10175596442034028049080516608,55⟩,
  ⟨2240082740512262690711161138,2261243653785339566462337024,56⟩,
  ⟨3146563410541230446177831218,3176287381997514013796204544,66⟩,
  ⟨699236313453606765822626098,705841640443892003065823232,67⟩,
  ⟨8390835761443281189893196082,8470099685326704036789878784,69⟩,
  ⟨4419864104793168692576143666,4461616295151514883576561664,76⟩,
  ⟨8839728209586337384999831858,8923232590303029767153123328,77⟩,
  ⟨11786304279448449846955362610,11897643453737373022870831104,79⟩,
  ⟨2619178728766322188783864114,2643920767497194005082406912,80⟩,
  ⟨7857536186298966565027465522,7931762302491582015247220736,80⟩,
  ⟨1746119152510881458673830194,1762613844998129336721604608,81⟩,
  ⟨3492238305021762917534943538,3525227689996258673443209216,82⟩,
  ⟨2328158870014508611740780850,2350151793330839115628806144,83⟩,
  ⟨20953429830130577505466599730,21151366139977552040659255296,83⟩,
]
theorem ready_chunk {f : CollatzConjecture.NativeUpperPathAPI.Form} (hf : f ∈ chunk) : CollatzConjecture.NativeProfileFlow.Ready 19780642372698807634 19967499960663932928 f.a f.s := by
  unfold chunk at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_100Path 0 (by decide) 6984476610043525835747903794 7050455379992517346886418432 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_100Path 0 (by decide) 18625270960116068893916023090 18801214346646712925030449152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_100Path 0 (by decide) 16555796408992061236150946098 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_100Path 0 (by decide) 16555796408992061239170844978 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 2654912877644163188962773298 2679992478560402449140547584 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 2796945253814427063286122802 2823366561775568012263292928 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 14917041353676944337469327666 15057954996136362732070895616 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 368322008732764057722308914 371801357929292906964713472 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 436529788127720364433623346 440653461249532334180401152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 15715072372597933129977973042 15863524604983164030494441472 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 6984476610043525835294918962 7050455379992517346886418432 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 20953429830130577505579845938 21151366139977552040659255296 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 517368637781001913687755058 522255954073519803473068032 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 13968953220087051670437382450 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 18625270960116068894067018034 18801214346646712925030449152 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 12416847306744045929227503922 12534142897764475283353632768 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_10468Path 0 (by decide) 11037197605994707492730718514 11141460353568422474092118016 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 24006373676614612193842 24233149581890213117952 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1417552359230416233947763250 1430943249661035194401947648 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 20160744664610364216193094194 20351192884068056098161033216 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 663728219411040797272609330 669998119640100612285136896 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 21851134795425211434701362 22057551263871625095806976 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 5309825755288326377992655410 5359984957120804898281095168 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 3146563410541230446548390450 3176287381997514013796204544 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 18879380463247382677430243890 19057724291985084082777227264 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 8390835761443281192188940850 8470099685326704036789878784 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 5593890507628854126639354418 5646733123551136024526585856 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 552483013099146086424810034 557702036893939360447070208 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1657449039297438259738350130 1673106110681818081341210624 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 3314898078594876521520599602 3346212221363636162682421248 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 245548005821842705015935538 247867571952861937976475648 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 4419864104793168692418220594 4461616295151514883576561664 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 13259592314379506077718581810 13384848885454544650729684992 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 2946576069862112462138806834 2974410863434343255717707776 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1964384046574741641147224626 1982940575622895503811805184 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 17679456419172674770972742194 17846465180606059534306246656 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 7857536186298966564680798770 7931762302491582015247220736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 7857536186298966565888758322 7931762302491582015247220736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 15715072372597933130197537330 15863524604983164030494441472 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1164079435007254305524453938 1175075896665419557814403072 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 10476714915065288752783725106 10575683069988776020329627648 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 6984476610043525834910503474 7050455379992517346886418432 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 13968953220087051670656946738 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 13968953220087051673072865842 14100910759985034693772836864 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 1034737275562003827442618930 1044511908147039606946136064 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 3104211826686011480375857714 3133535724441118820838408192 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 9312635480058034447631290930 9400607173323356462515224576 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 4138949102248015309862375986 4178047632588158427784544256 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 2759299401498676878197428786 2785365088392105618523029504 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_12772Path 0 (by decide) 16555796408992061241957323314 16712190530352633711138177024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_15538Path 0 (by decide) 19889388471569259117826989874 20077273328181816976094527488 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 10080372332305182108176238898 10175596442034028049080516608 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 2240082740512262690711161138 2261243653785339566462337024 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 3146563410541230446177831218 3176287381997514013796204544 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 699236313453606765822626098 705841640443892003065823232 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 8390835761443281189893196082 8470099685326704036789878784 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 4419864104793168692576143666 4461616295151514883576561664 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 8839728209586337384999831858 8923232590303029767153123328 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 11786304279448449846955362610 11897643453737373022870831104 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 2619178728766322188783864114 2643920767497194005082406912 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 7857536186298966565027465522 7931762302491582015247220736 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 1746119152510881458673830194 1762613844998129336721604608 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 3492238305021762917534943538 3525227689996258673443209216 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 2328158870014508611740780850 2350151793330839115628806144 (by decide) (by decide)
  · exact CollatzConjecture.NativeProfileFlow.interior CollatzConjecture.Row314JointInterior.PathData.b41472_18610Path 0 (by decide) 20953429830130577505466599730 21151366139977552040659255296 (by decide) (by decide)
end CollatzConjecture.NativeUpper217W15C2
