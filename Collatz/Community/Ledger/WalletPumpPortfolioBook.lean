import Collatz.Community.Ledger.WalletPumpPortfolioCore
import Collatz.Community.Ledger.WalletPortAtlasTable

namespace CollatzConjecture.WalletPortPumpBook
open WalletPortPumpSeries (Sheet checked)
open WalletCriticalSampleCheck (Row)
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
namespace p0
def f0 : Sheet := ⟨⟨1136,26,54,false,⟨13,22,818939778184354923⟩,⟨4,19,30331102895716849⟩⟩,WalletPortAtlasTable.p0.e0,0,29,80,188899563154761⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1136,26,53,false,⟨13,20,3685229001829624491⟩,⟨4,17,136489963030726833⟩⟩,WalletPortAtlasTable.p0.e1,2,29,81,188899563154761⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1136,26,54,true,⟨13,16,818939778184381869⟩,⟨4,25,30331102895717847⟩⟩,WalletPortAtlasTable.p0.e2,0,29,80,188899563154761⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1136,26,54,true,⟨13,15,2456819334553145607⟩,⟨4,24,90993308687153541⟩⟩,WalletPortAtlasTable.p0.e3,1,29,81,188899563154761⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨1136,26,54,true,⟨13,16,818939778184381113⟩,⟨4,25,30331102895717819⟩⟩,WalletPortAtlasTable.p0.e4,0,29,80,188899563154761⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨16,23,50,true,⟨19,11,12437647881175021203⟩,⟨6,24,5687081792946969⟩⟩,WalletPortAtlasTable.p0.e5,0,30,73,566698491059643⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨1136,26,54,false,⟨13,24,90993308687150337⟩,⟨4,21,3370122543968531⟩⟩,WalletPortAtlasTable.p0.e6,0,31,80,1700096068392849⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨16,23,48,false,⟨19,18,1036470656764423809⟩,⟨6,19,473923482745507⟩⟩,WalletPortAtlasTable.p0.e7,0,31,71,1700095473178929⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p0
namespace p1
def f0 : Sheet := ⟨⟨16,23,54,true,⟨19,12,66334122032934848283⟩,⟨6,25,30331102895717809⟩⟩,WalletPortAtlasTable.p1.e0,0,31,77,1700095473178929⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨16,23,51,true,⟨19,12,8291765254116680802⟩,⟨6,25,3791387861964646⟩⟩,WalletPortAtlasTable.p1.e1,0,31,74,1700095473178929⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1136,26,54,true,⟨13,13,22111374010978311921⟩,⟨4,22,818939778184381923⟩⟩,WalletPortAtlasTable.p1.e2,6,32,86,5100288205178547⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨16,23,52,false,⟨19,20,1842614500914471195⟩,⟨6,21,842530635991985⟩⟩,WalletPortAtlasTable.p1.e3,0,33,75,15300859258610361⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨16,23,54,false,⟨19,20,7370458003657952577⟩,⟨6,21,3370122543967971⟩⟩,WalletPortAtlasTable.p1.e4,0,33,77,15300859258610361⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨16,23,52,true,⟨19,14,1842614500914816741⟩,⟨6,27,842530635992143⟩⟩,WalletPortAtlasTable.p1.e5,0,33,75,15300859258610361⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨16,23,54,false,⟨19,21,2456819334552856437⟩,⟨6,22,1123374181322751⟩⟩,WalletPortAtlasTable.p1.e6,0,34,77,45902577775831083⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨12,29,50,true,⟨25,9,111938830930575190827⟩,⟨10,24,5687081792946969⟩⟩,WalletPortAtlasTable.p1.e7,0,34,79,45902577718435455⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p1
namespace p2
def f0 : Sheet := ⟨⟨12,29,50,true,⟨25,10,37312943643525063609⟩,⟨10,25,1895693930982323⟩⟩,WalletPortAtlasTable.p2.e0,0,35,79,137707733155306365⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨12,29,51,true,⟨25,10,74625887287050127218⟩,⟨10,25,3791387861964646⟩⟩,WalletPortAtlasTable.p2.e1,0,35,80,137707733155306365⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨12,29,49,false,⟨25,17,6218823940556198229⟩,⟨10,20,315948988495463⟩⟩,WalletPortAtlasTable.p2.e2,0,36,78,413123199465919095⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨22,33,50,true,⟨28,8,335816492791725572481⟩,⟨12,24,5687081792946969⟩⟩,WalletPortAtlasTable.p2.e3,0,36,83,413123200757320725⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨12,29,54,true,⟨25,11,199002366098798692437⟩,⟨10,26,10110367631905639⟩⟩,WalletPortAtlasTable.p2.e4,0,36,83,413123199465919095⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨22,33,51,true,⟨28,9,223877661861150381654⟩,⟨12,25,3791387861964646⟩⟩,WalletPortAtlasTable.p2.e5,0,37,84,1239369602271962175⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨22,33,50,true,⟨28,9,111938830930575190827⟩,⟨12,25,1895693930982323⟩⟩,WalletPortAtlasTable.p2.e6,0,37,83,1239369602271962175⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨12,29,49,false,⟨25,19,690980437842814341⟩,⟨10,22,35105443166327⟩⟩,WalletPortAtlasTable.p2.e7,0,38,78,3718108795193271855⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p2
namespace p3
def f0 : Sheet := ⟨⟨27280,40,52,false,⟨16,24,22748327171788365⟩,⟨14,14,1842614500914857565⟩⟩,WalletPortAtlasTable.p3.e0,5,39,97,11154421463216862033⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨12,29,54,false,⟨25,21,2456819334552134727⟩,⟨10,24,124819353480269⟩⟩,WalletPortAtlasTable.p3.e1,0,40,83,33462979156739446695⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨439824,52,46,true,⟨21,19,118480870686353⟩,⟨22,18,259117664191054011⟩⟩,WalletPortAtlasTable.p3.e2,0,40,98,33467579745602364531⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨27280,40,54,false,⟨16,25,30331102895717847⟩,⟨14,15,2456819334553145607⟩⟩,WalletPortAtlasTable.p3.e3,6,41,100,100389793168951758297⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨27280,40,53,true,⟨16,18,45496654343575611⟩,⟨14,20,3685229001829624491⟩⟩,WalletPortAtlasTable.p3.e4,7,41,100,100389793168951758297⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨22,33,53,true,⟨28,13,11055687005487529197⟩,⟨12,29,187229030220453⟩⟩,WalletPortAtlasTable.p3.e5,0,41,86,100388937784028936175⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨27280,40,54,false,⟨16,24,90993308687153541⟩,⟨14,14,7370458003659436821⟩⟩,WalletPortAtlasTable.p3.e6,8,42,102,301169379506855274891⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨27280,40,54,false,⟨16,24,90993308687153457⟩,⟨14,14,7370458003659430017⟩⟩,WalletPortAtlasTable.p3.e7,8,42,102,301169379506855274891⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p3
namespace p4
def f0 : Sheet := ⟨⟨22,33,54,false,⟨28,20,7370458003656404181⟩,⟨12,24,124819353480269⟩⟩,WalletPortAtlasTable.p4.e0,0,42,87,301166813352086808525⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨27280,40,53,true,⟨16,17,136489963030726833⟩,⟨14,19,11055687005488873473⟩⟩,WalletPortAtlasTable.p4.e1,9,42,102,301169379506855274891⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨439824,52,49,true,⟨21,21,105316329498981⟩,⟨22,20,230326812614271447⟩⟩,WalletPortAtlasTable.p4.e2,0,42,101,301208217710421280779⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨49064,52,46,true,⟨23,19,118480870686353⟩,⟨24,18,259117664191054011⟩⟩,WalletPortAtlasTable.p4.e3,0,42,98,301171430321862842259⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨439824,52,50,true,⟨21,22,70210886332654⟩,⟨22,21,153551208409514298⟩⟩,WalletPortAtlasTable.p4.e4,0,43,102,903624653131263842337⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨49064,52,50,false,⟨23,24,5687081792946969⟩,⟨24,11,12437647881175021203⟩⟩,WalletPortAtlasTable.p4.e5,3,44,105,2710542872896765580331⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨49064,52,52,false,⟨23,27,842530635992143⟩,⟨24,14,1842614500914816741⟩⟩,WalletPortAtlasTable.p4.e6,0,44,104,2710542872896765580331⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨49064,52,49,true,⟨23,21,105316329498981⟩,⟨24,20,230326812614271447⟩⟩,WalletPortAtlasTable.p4.e7,0,44,101,2710542872896765580331⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p4
namespace p5
def f0 : Sheet := ⟨⟨49064,52,54,true,⟨23,22,1123374181322751⟩,⟨24,21,2456819334552856437⟩⟩,WalletPortAtlasTable.p5.e0,0,45,106,8131628618690296740993⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨49064,52,50,true,⟨23,22,70210886332654⟩,⟨24,21,153551208409514298⟩⟩,WalletPortAtlasTable.p5.e1,0,45,102,8131628618690296740993⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨439824,52,52,false,⟨21,27,842530635992143⟩,⟨22,14,1842614500914816741⟩⟩,WalletPortAtlasTable.p5.e2,4,46,108,24397865634544123743099⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨439824,52,50,false,⟨21,24,5687081792946969⟩,⟨22,11,12437647881175021203⟩⟩,WalletPortAtlasTable.p5.e3,8,47,110,73193596903632371229297⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨439824,52,54,true,⟨21,22,1123374181322751⟩,⟨22,21,2456819334552856437⟩⟩,WalletPortAtlasTable.p5.e4,4,47,110,73193596903632371229297⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨49064,52,54,false,⟨23,25,30331102895717809⟩,⟨24,12,66334122032934848283⟩⟩,WalletPortAtlasTable.p5.e5,7,49,113,658661918113914036020433⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨439824,52,54,false,⟨21,25,30331102895717809⟩,⟨22,12,66334122032934848283⟩⟩,WalletPortAtlasTable.p5.e6,12,52,118,17786044047582666208719171⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨72167,70,50,false,⟨34,25,1895693930982323⟩,⟨38,9,111938830930575190827⟩⟩,WalletPortAtlasTable.p5.e7,1,54,121,160056001980467532943196040⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p5
namespace p6
def f0 : Sheet := ⟨⟨72167,70,50,false,⟨34,24,5687081792946969⟩,⟨38,8,335816492791725572481⟩⟩,WalletPortAtlasTable.p6.e0,4,56,124,1440504017824207796488764360⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨72167,70,53,false,⟨34,29,187229030220453⟩,⟨38,13,11055687005487529197⟩⟩,WalletPortAtlasTable.p6.e1,0,57,123,4321512053472623389466293080⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨72167,70,54,true,⟨34,24,124819353480269⟩,⟨38,20,7370458003656404181⟩⟩,WalletPortAtlasTable.p6.e2,0,58,124,12964536160417870168398879240⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨574595,65,54,false,⟨33,21,2456819334553064769⟩,⟨23,19,30331102895716849⟩⟩,WalletPortAtlasTable.p6.e3,13,61,132,350097451495153862038382398932⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨574595,65,53,false,⟨33,20,3685229001829624491⟩,⟨23,18,45496654343575611⟩⟩,WalletPortAtlasTable.p6.e4,14,61,132,350097451495153862038382398932⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨574595,65,54,true,⟨33,15,2456819334553145607⟩,⟨23,25,30331102895717847⟩⟩,WalletPortAtlasTable.p6.e5,13,61,132,350097451495153862038382398932⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨574595,65,54,true,⟨33,15,2456819334553143339⟩,⟨23,25,30331102895717819⟩⟩,WalletPortAtlasTable.p6.e6,13,61,132,350097451495153862038382398932⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨1723920,65,54,false,⟨32,21,2456819334553064769⟩,⟨22,19,30331102895716849⟩⟩,WalletPortAtlasTable.p6.e7,16,63,135,3152008885273536937325672545713⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p6
namespace p7
def f0 : Sheet := ⟨⟨574595,65,53,false,⟨33,19,11055687005488873473⟩,⟨23,17,136489963030726833⟩⟩,WalletPortAtlasTable.p7.e0,17,63,135,3150877063456384758345441590388⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1723920,65,53,false,⟨32,20,3685229001829624491⟩,⟨22,18,45496654343575611⟩⟩,WalletPortAtlasTable.p7.e1,17,63,135,3152008885273536937325672545713⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨574595,65,54,true,⟨33,14,7370458003659436821⟩,⟨23,24,90993308687153541⟩⟩,WalletPortAtlasTable.p7.e2,16,63,135,3150877063456384758345441590388⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1723920,65,54,true,⟨32,15,2456819334553145607⟩,⟨22,25,30331102895717847⟩⟩,WalletPortAtlasTable.p7.e3,16,63,135,3152008885273536937325672545713⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨574595,65,54,true,⟨33,14,7370458003659430017⟩,⟨23,24,90993308687153457⟩⟩,WalletPortAtlasTable.p7.e4,16,63,135,3150877063456384758345441590388⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨1723920,65,54,true,⟨32,15,2456819334553143339⟩,⟨22,25,30331102895717819⟩⟩,WalletPortAtlasTable.p7.e5,16,63,135,3152008885273536937325672545713⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨1723920,65,53,false,⟨32,19,11055687005488873473⟩,⟨22,17,136489963030726833⟩⟩,WalletPortAtlasTable.p7.e6,19,64,137,9456026655820610811977017637139⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨1723920,65,54,true,⟨32,14,7370458003659436821⟩,⟨22,24,90993308687153541⟩⟩,WalletPortAtlasTable.p7.e7,18,64,137,9456026655820610811977017637139⟩
theorem f7_ok : checked .r29 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p7
namespace p8
def f0 : Sheet := ⟨⟨1723920,65,54,true,⟨32,14,7370458003659430017⟩,⟨22,24,90993308687153457⟩⟩,WalletPortAtlasTable.p8.e0,18,64,137,9456026655820610811977017637139⟩
theorem f0_ok : checked .r29 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1360734,79,52,false,⟨37,24,22748327171788365⟩,⟨34,15,614204833638285855⟩⟩,WalletPortAtlasTable.p8.e1,15,70,146,6892661240597551722408330522514389⟩
theorem f1_ok : checked .r29 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1360734,79,52,true,⟨37,18,22748327171787795⟩,⟨34,21,614204833638270465⟩⟩,WalletPortAtlasTable.p8.e2,15,70,146,6892661240597551722408330522514389⟩
theorem f2_ok : checked .r29 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1360734,79,54,false,⟨37,25,30331102895717847⟩,⟨34,16,818939778184381869⟩⟩,WalletPortAtlasTable.p8.e3,15,71,148,20677983721792655167224991567543167⟩
theorem f3_ok : checked .r29 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨1360734,79,54,false,⟨37,24,90993308687153541⟩,⟨34,15,2456819334553145607⟩⟩,WalletPortAtlasTable.p8.e4,18,73,151,186101853496133896505024924107888503⟩
theorem f4_ok : checked .r29 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨1360734,79,53,true,⟨37,17,136489963030726833⟩,⟨34,20,3685229001829624491⟩⟩,WalletPortAtlasTable.p8.e5,19,73,151,186101853496133896505024924107888503⟩
theorem f5_ok : checked .r29 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨1360734,79,54,false,⟨37,22,818939778184381923⟩,⟨34,13,22111374010978311921⟩⟩,WalletPortAtlasTable.p8.e6,23,76,156,5024750044395615205635672950912989581⟩
theorem f6_ok : checked .r29 f6=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6]
theorem all : sheets.all (checked .r29)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,Bool.and_self]
end p8
namespace p9
def f0 : Sheet := ⟨⟨1136,26,53,false,⟨13,19,310962705481043739⟩,⟨4,23,11517137240038657⟩⟩,WalletPortAtlasTable.p9.e0,0,29,79,188899563154761⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1136,26,45,false,⟨13,19,1214698068285327⟩,⟨4,23,44988817343901⟩⟩,WalletPortAtlasTable.p9.e1,0,29,71,188899563154761⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1136,26,54,true,⟨13,20,621925410958818561⟩,⟨4,22,23034274479956243⟩⟩,WalletPortAtlasTable.p9.e2,0,29,80,188899563154761⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1136,26,53,false,⟨13,20,103654235160347931⟩,⟨4,24,3839045746679553⟩⟩,WalletPortAtlasTable.p9.e3,0,30,79,566698689464283⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨1136,26,54,false,⟨13,21,69102823440231954⟩,⟨4,25,2559363831119702⟩⟩,WalletPortAtlasTable.p9.e4,0,31,80,1700096068392849⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨1136,26,52,true,⟨13,22,17275705859966607⟩,⟨4,24,639840957776541⟩⟩,WalletPortAtlasTable.p9.e5,0,31,78,1700096068392849⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨16,23,50,false,⟨19,16,1049499130998524715⟩,⟨6,24,479880718334945⟩⟩,WalletPortAtlasTable.p9.e6,0,32,73,5100286419536787⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨16,23,47,false,⟨19,16,131187391374813129⟩,⟨6,24,59985089791867⟩⟩,WalletPortAtlasTable.p9.e7,0,32,70,5100286419536787⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p9
namespace p10
def f0 : Sheet := ⟨⟨1136,26,53,true,⟨13,23,11517137239977738⟩,⟨4,25,426560638517694⟩⟩,WalletPortAtlasTable.p10.e0,0,32,79,5100288205178547⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨16,23,50,true,⟨19,17,1049499130992720417⟩,⟨6,23,479880718332291⟩⟩,WalletPortAtlasTable.p10.e1,0,32,73,5100286419536787⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨16,23,52,false,⟨19,17,1399332174664582251⟩,⟨6,25,639840957779873⟩⟩,WalletPortAtlasTable.p10.e2,0,33,75,15300859258610361⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨16,23,54,false,⟨19,17,5597328698658322443⟩,⟨6,25,2559363831119489⟩⟩,WalletPortAtlasTable.p10.e3,0,33,77,15300859258610361⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨1136,26,54,true,⟨13,24,7678091493318492⟩,⟨4,26,284373759011796⟩⟩,WalletPortAtlasTable.p10.e4,0,33,80,15300864615535641⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨16,23,51,true,⟨19,18,699666087328480278⟩,⟨6,24,319920478888194⟩⟩,WalletPortAtlasTable.p10.e5,0,33,74,15300859258610361⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨16,23,52,true,⟨19,19,466444058218986852⟩,⟨6,25,213280319258796⟩⟩,WalletPortAtlasTable.p10.e6,0,34,75,45902577775831083⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨12,29,45,false,⟨25,13,885514891775161365⟩,⟨10,23,44988817343655⟩⟩,WalletPortAtlasTable.p10.e7,0,35,74,137707733155306365⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p10
namespace p11
def f0 : Sheet := ⟨⟨27280,40,53,true,⟨16,23,11517137240038657⟩,⟨14,18,932888116443131217⟩⟩,WalletPortAtlasTable.p11.e0,0,35,93,137708906953294593⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨16,23,53,true,⟨19,20,310962705479324568⟩,⟨6,26,142186879505864⟩⟩,WalletPortAtlasTable.p11.e1,0,35,76,137707733327493249⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨12,29,53,true,⟨25,14,226691812294273196937⟩,⟨10,22,11517137239967139⟩⟩,WalletPortAtlasTable.p11.e2,0,35,82,137707733155306365⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨27280,40,53,true,⟨16,24,3839045746679553⟩,⟨14,19,310962705481043793⟩⟩,WalletPortAtlasTable.p11.e3,0,36,93,413126720859883779⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨12,29,54,true,⟨25,15,151127874862852754241⟩,⟨10,23,7678091493311627⟩⟩,WalletPortAtlasTable.p11.e4,0,36,83,413123199465919095⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨12,29,54,true,⟨25,15,151127874862848797958⟩,⟨10,23,7678091493311426⟩⟩,WalletPortAtlasTable.p11.e5,0,36,83,413123199465919095⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨27280,40,52,false,⟨16,24,639840957776541⟩,⟨14,21,51827117579899821⟩⟩,WalletPortAtlasTable.p11.e6,0,37,92,1239380162579651337⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨27280,40,54,false,⟨16,24,2559363831106161⟩,⟨14,21,207308470319599041⟩⟩,WalletPortAtlasTable.p11.e7,0,37,94,1239380162579651337⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p11
namespace p12
def f0 : Sheet := ⟨⟨22,33,51,false,⟨28,12,170018859220744121001⟩,⟨12,23,2879284309992449⟩⟩,WalletPortAtlasTable.p12.e0,0,37,84,1239369602271962175⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨27280,40,54,true,⟨16,25,2559363831119702⟩,⟨14,20,207308470320695862⟩⟩,WalletPortAtlasTable.p12.e1,0,37,94,1239380162579651337⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨27280,40,53,true,⟨16,25,1279681915559851⟩,⟨14,20,103654235160347931⟩⟩,WalletPortAtlasTable.p12.e2,0,37,93,1239380162579651337⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨22,33,51,true,⟨28,13,170018859220643501505⟩,⟨12,22,2879284309990745⟩⟩,WalletPortAtlasTable.p12.e3,0,37,84,1239369602271962175⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨27280,40,53,false,⟨16,25,426560638517694⟩,⟨14,22,34551411719933214⟩⟩,WalletPortAtlasTable.p12.e4,0,38,93,3718140487738954011⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨27280,40,54,false,⟨16,25,853121277035387⟩,⟨14,22,69102823439866347⟩⟩,WalletPortAtlasTable.p12.e5,0,38,94,3718140487738954011⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨12,29,50,false,⟨25,16,1049499130992877881⟩,⟨10,26,53320079814707⟩⟩,WalletPortAtlasTable.p12.e6,0,38,79,3718108795193271855⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨12,29,54,true,⟨25,17,16791986095877838285⟩,⟨10,25,853121277034895⟩⟩,WalletPortAtlasTable.p12.e7,0,38,83,3718108795193271855⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p12
namespace p13
def f0 : Sheet := ⟨⟨22,33,53,true,⟨28,14,226691812294191473121⟩,⟨12,23,3839045746654329⟩⟩,WalletPortAtlasTable.p13.e0,0,38,86,3718108806815886525⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨12,29,52,false,⟨25,17,1399332174664577877⟩,⟨10,27,71093439753319⟩⟩,WalletPortAtlasTable.p13.e1,0,39,81,11154326385579815565⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨12,29,52,false,⟨25,17,1399332174664538511⟩,⟨10,27,71093439753317⟩⟩,WalletPortAtlasTable.p13.e2,0,39,81,11154326385579815565⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨22,33,51,false,⟨28,14,18890984357497135953⟩,⟨12,25,319920478881897⟩⟩,WalletPortAtlasTable.p13.e3,0,39,84,11154326420447659575⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨22,33,54,true,⟨28,15,151127874862794315414⟩,⟨12,24,2559363831102886⟩⟩,WalletPortAtlasTable.p13.e4,0,39,87,11154326420447659575⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨22,33,53,true,⟨28,15,75563937431397157707⟩,⟨12,24,1279681915551443⟩⟩,WalletPortAtlasTable.p13.e5,0,39,86,11154326420447659575⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨22,33,52,false,⟨28,15,12593989571664757302⟩,⟨12,26,213280319254598⟩⟩,WalletPortAtlasTable.p13.e6,0,40,85,33462979261342978725⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨22,33,52,false,⟨28,16,4197996523993615533⟩,⟨12,27,71093439753317⟩⟩,WalletPortAtlasTable.p13.e7,0,41,85,100388937784028936175⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p13
namespace p14
def f0 : Sheet := ⟨⟨439824,52,50,false,⟨21,23,479880718332291⟩,⟨22,17,1049499130992720417⟩⟩,WalletPortAtlasTable.p14.e0,0,41,102,100402739236807093593⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨439824,52,50,true,⟨21,24,479880718334945⟩,⟨22,16,1049499130998524715⟩⟩,WalletPortAtlasTable.p14.e1,0,41,102,100402739236807093593⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨439824,52,47,true,⟨21,24,59985089791867⟩,⟨22,16,131187391374813129⟩⟩,WalletPortAtlasTable.p14.e2,0,41,99,100402739236807093593⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨439824,52,51,false,⟨21,24,319920478888194⟩,⟨22,18,699666087328480278⟩⟩,WalletPortAtlasTable.p14.e3,0,42,103,301208217710421280779⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨439824,52,52,true,⟨21,25,639840957779873⟩,⟨22,17,1399332174664582251⟩⟩,WalletPortAtlasTable.p14.e4,0,42,104,301208217710421280779⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨49064,52,50,false,⟨23,23,479880718332291⟩,⟨24,17,1049499130992720417⟩⟩,WalletPortAtlasTable.p14.e5,0,43,102,903514290965588526777⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨439824,52,52,false,⟨21,25,213280319258796⟩,⟨22,19,466444058218986852⟩⟩,WalletPortAtlasTable.p14.e6,0,43,104,903624653131263842337⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨49064,52,50,true,⟨23,24,479880718334945⟩,⟨24,16,1049499130998524715⟩⟩,WalletPortAtlasTable.p14.e7,0,43,102,903514290965588526777⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p14
namespace p15
def f0 : Sheet := ⟨⟨49064,52,47,true,⟨23,24,59985089791867⟩,⟨24,16,131187391374813129⟩⟩,WalletPortAtlasTable.p15.e0,0,43,99,903514290965588526777⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨49064,52,51,false,⟨23,24,319920478888194⟩,⟨24,18,699666087328480278⟩⟩,WalletPortAtlasTable.p15.e1,0,44,103,2710542872896765580331⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨439824,52,53,false,⟨21,26,142186879505864⟩,⟨22,20,310962705479324568⟩⟩,WalletPortAtlasTable.p15.e2,0,44,105,2710873959393791527011⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨49064,52,52,true,⟨23,25,639840957779873⟩,⟨24,17,1399332174664582251⟩⟩,WalletPortAtlasTable.p15.e3,0,44,104,2710542872896765580331⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨49064,52,54,true,⟨23,25,2559363831119489⟩,⟨24,17,5597328698658322443⟩⟩,WalletPortAtlasTable.p15.e4,0,44,106,2710542872896765580331⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨439824,52,54,true,⟨21,25,2559363831119489⟩,⟨22,17,5597328698658322443⟩⟩,WalletPortAtlasTable.p15.e5,2,44,108,2710873959393791527011⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨49064,52,52,false,⟨23,25,213280319258796⟩,⟨24,19,466444058218986852⟩⟩,WalletPortAtlasTable.p15.e6,0,45,104,8131628618690296740993⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨49064,52,53,false,⟨23,26,142186879505864⟩,⟨24,20,310962705479324568⟩⟩,WalletPortAtlasTable.p15.e7,0,46,105,24394885856070890222979⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p15
namespace p16
def f0 : Sheet := ⟨⟨574595,65,52,true,⟨33,21,51827117579899821⟩,⟨23,24,639840957776541⟩⟩,WalletPortAtlasTable.p16.e0,0,50,117,1976310360859364607012156⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1723920,65,52,true,⟨32,22,17275705859966607⟩,⟨22,25,213280319258847⟩⟩,WalletPortAtlasTable.p16.e1,0,50,117,1977020268335548654397931⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨574595,65,53,false,⟨33,20,103654235160347931⟩,⟨23,25,1279681915559851⟩⟩,WalletPortAtlasTable.p16.e2,1,51,119,5928931082578093821036468⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1723920,65,52,true,⟨32,21,51827117579899821⟩,⟨22,24,639840957776541⟩⟩,WalletPortAtlasTable.p16.e3,2,51,119,5931060805006645963193793⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨574595,65,53,true,⟨33,22,34551411719933214⟩,⟨23,25,426560638517694⟩⟩,WalletPortAtlasTable.p16.e4,0,51,118,5928931082578093821036468⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨574595,65,52,true,⟨33,22,17275705859966607⟩,⟨23,25,213280319258847⟩⟩,WalletPortAtlasTable.p16.e5,0,51,117,5928931082578093821036468⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨574595,65,54,true,⟨33,23,23034274479955476⟩,⟨23,26,284373759011796⟩⟩,WalletPortAtlasTable.p16.e6,0,52,119,17786793247734281463109404⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨574595,65,53,false,⟨33,19,310962705481043793⟩,⟨23,24,3839045746679553⟩⟩,WalletPortAtlasTable.p16.e7,4,53,122,53360379743202844389328212⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p16
namespace p17
def f0 : Sheet := ⟨⟨1723920,65,53,false,⟨32,20,103654235160347931⟩,⟨22,25,1279681915559851⟩⟩,WalletPortAtlasTable.p17.e0,4,53,122,53379547245059813668744137⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨72167,70,51,false,⟨34,22,2879284309990745⟩,⟨38,13,170018859220643501505⟩⟩,WalletPortAtlasTable.p17.e1,0,53,121,53352000660155844314398680⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨72167,70,51,true,⟨34,23,2879284309992449⟩,⟨38,12,170018859220744121001⟩⟩,WalletPortAtlasTable.p17.e2,0,53,121,53352000660155844314398680⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1723920,65,53,false,⟨32,19,310962705481043793⟩,⟨22,24,3839045746679553⟩⟩,WalletPortAtlasTable.p17.e3,6,54,124,160138641735179441006232411⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨574595,65,53,false,⟨33,18,932888116443131217⟩,⟨23,23,11517137240038657⟩⟩,WalletPortAtlasTable.p17.e4,6,54,124,160081139229608533167984636⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨72167,70,53,false,⟨34,23,3839045746654329⟩,⟨38,14,226691812294191473121⟩⟩,WalletPortAtlasTable.p17.e5,0,54,123,160056001980467532943196040⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨72167,70,54,false,⟨34,24,2559363831102886⟩,⟨38,15,151127874862794315414⟩⟩,WalletPortAtlasTable.p17.e6,0,55,124,480168005941402598829588120⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨72167,70,53,false,⟨34,24,1279681915551443⟩,⟨38,15,75563937431397157707⟩⟩,WalletPortAtlasTable.p17.e7,0,55,123,480168005941402598829588120⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p17
namespace p18
def f0 : Sheet := ⟨⟨72167,70,48,true,⟨34,25,39990059860825⟩,⟨38,14,2361373044721855425⟩⟩,WalletPortAtlasTable.p18.e0,0,55,118,480168005941402598829588120⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨72167,70,51,true,⟨34,25,319920478881897⟩,⟨38,14,18890984357497135953⟩⟩,WalletPortAtlasTable.p18.e1,0,55,121,480168005941402598829588120⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1723920,65,53,false,⟨32,18,932888116443131217⟩,⟨22,23,11517137240038657⟩⟩,WalletPortAtlasTable.p18.e2,9,56,127,1441247775616614969056091699⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨72167,70,52,true,⟨34,27,71093439753317⟩,⟨38,16,4197996523993615533⟩⟩,WalletPortAtlasTable.p18.e3,0,57,122,4321512053472623389466293080⟩
theorem f3_ok : checked .r40 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨1360734,79,51,false,⟨37,24,319920478888271⟩,⟨34,22,8637852929983317⟩⟩,WalletPortAtlasTable.p18.e4,0,58,130,12969758149253730371590318629⟩
theorem f4_ok : checked .r40 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨1360734,79,52,false,⟨37,24,639840957776541⟩,⟨34,22,17275705859966607⟩⟩,WalletPortAtlasTable.p18.e5,2,60,133,116727823343283573344312867661⟩
theorem f5_ok : checked .r40 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨1360734,79,54,true,⟨37,27,284373759013299⟩,⟨34,23,7678091493359073⟩⟩,WalletPortAtlasTable.p18.e6,0,60,133,116727823343283573344312867661⟩
theorem f6_ok : checked .r40 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨1360734,79,54,false,⟨37,24,2559363831106161⟩,⟨34,22,69102823439866347⟩⟩,WalletPortAtlasTable.p18.e7,5,63,138,3151651230268656480296447426847⟩
theorem f7_ok : checked .r40 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p18
namespace p19
def f0 : Sheet := ⟨⟨1360734,79,53,true,⟨37,24,3839045746679553⟩,⟨34,20,103654235160347931⟩⟩,WalletPortAtlasTable.p19.e0,6,63,138,3151651230268656480296447426847⟩
theorem f0_ok : checked .r40 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1360734,79,53,true,⟨37,23,11517137240038657⟩,⟨34,19,310962705481043739⟩⟩,WalletPortAtlasTable.p19.e1,9,65,141,28364861072417908322668026841623⟩
theorem f1_ok : checked .r40 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1360734,79,54,false,⟨37,22,23034274479956243⟩,⟨34,20,621925410958818561⟩⟩,WalletPortAtlasTable.p19.e2,10,66,143,85094583217253724968004080524869⟩
theorem f2_ok : checked .r40 f2=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2]
theorem all : sheets.all (checked .r40)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,Bool.and_self]
end p19
namespace p20
def f0 : Sheet := ⟨⟨1136,26,54,true,⟨13,26,19707770503444449537⟩,⟨4,22,729917426053498131⟩⟩,WalletPortAtlasTable.p20.e0,0,25,80,2332093372281⟩
theorem f0_ok : checked .k24 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1136,26,54,false,⟨13,21,2189752278160494393⟩,⟨4,31,81101936228166459⟩⟩,WalletPortAtlasTable.p20.e1,0,27,80,20988840350529⟩
theorem f1_ok : checked .k24 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1136,26,54,false,⟨13,21,2189752278160492449⟩,⟨4,31,81101936228166387⟩⟩,WalletPortAtlasTable.p20.e2,0,27,80,20988840350529⟩
theorem f2_ok : checked .k24 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1136,26,54,false,⟨13,21,2189752278160490019⟩,⟨4,31,81101936228166297⟩⟩,WalletPortAtlasTable.p20.e3,0,27,80,20988840350529⟩
theorem f3_ok : checked .k24 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨12,29,54,false,⟨25,15,1596329410778997223851⟩,⟨10,31,81101936228166297⟩⟩,WalletPortAtlasTable.p20.e4,0,33,83,15300859239478485⟩
theorem f4_ok : checked .k24 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨27280,40,54,true,⟨16,31,81101936228166297⟩,⟨14,20,6569256834481470057⟩⟩,WalletPortAtlasTable.p20.e5,0,33,94,15300989661477177⟩
theorem f5_ok : checked .k24 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨27280,40,54,true,⟨16,32,27033978742722099⟩,⟨14,21,2189752278160490019⟩⟩,WalletPortAtlasTable.p20.e6,0,34,94,45902968984431531⟩
theorem f6_ok : checked .k24 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨22,33,54,false,⟨28,14,4788988232336991671553⟩,⟨12,31,81101936228166297⟩⟩,WalletPortAtlasTable.p20.e7,0,35,87,137707733585773575⟩
theorem f7_ok : checked .k24 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .k24)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p20
namespace p21
def f0 : Sheet := ⟨⟨22,33,54,false,⟨28,15,1596329410778997223851⟩,⟨12,32,27033978742722099⟩⟩,WalletPortAtlasTable.p21.e0,0,36,87,413123200757320725⟩
theorem f0_ok : checked .k24 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1723920,65,54,false,⟨32,20,6569256834481470057⟩,⟨22,31,81101936228166297⟩⟩,WalletPortAtlasTable.p21.e1,0,45,119,8135885877924068536617⟩
theorem f1_ok : checked .k24 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨574595,65,54,false,⟨33,20,6569256834481470057⟩,⟨23,31,81101936228166297⟩⟩,WalletPortAtlasTable.p21.e2,0,46,119,24398893343942772926076⟩
theorem f2_ok : checked .k24 f2=true := by decide +kernel
def f3 : Sheet := ⟨⟨1723920,65,54,false,⟨32,21,2189752278160490019⟩,⟨22,32,27033978742722099⟩⟩,WalletPortAtlasTable.p21.e3,0,46,119,24407657633772205609851⟩
theorem f3_ok : checked .k24 f3=true := by decide +kernel
def f4 : Sheet := ⟨⟨574595,65,54,false,⟨33,21,2189752278160490019⟩,⟨23,32,27033978742722099⟩⟩,WalletPortAtlasTable.p21.e4,0,47,119,73196680031828318778228⟩
theorem f4_ok : checked .k24 f4=true := by decide +kernel
def f5 : Sheet := ⟨⟨72167,70,54,true,⟨34,31,81101936228166297⟩,⟨38,14,4788988232336991671553⟩⟩,WalletPortAtlasTable.p21.e5,0,51,124,5928000073350649368266520⟩
theorem f5_ok : checked .k24 f5=true := by decide +kernel
def f6 : Sheet := ⟨⟨1360734,79,54,false,⟨37,22,729917426053498131⟩,⟨34,26,19707770503444449537⟩⟩,WalletPortAtlasTable.p21.e6,0,52,133,17791163442049012855405101⟩
theorem f6_ok : checked .k24 f6=true := by decide +kernel
def f7 : Sheet := ⟨⟨72167,70,54,true,⟨34,32,27033978742722099⟩,⟨38,15,1596329410778997223851⟩⟩,WalletPortAtlasTable.p21.e7,0,52,124,17784000220051948104799560⟩
theorem f7_ok : checked .k24 f7=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2,f3,f4,f5,f6,f7]
theorem all : sheets.all (checked .k24)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,f3_ok,f4_ok,f5_ok,f6_ok,f7_ok,Bool.and_self]
end p21
namespace p22
def f0 : Sheet := ⟨⟨1360734,79,54,true,⟨37,31,81101936228166459⟩,⟨34,21,2189752278160494393⟩⟩,WalletPortAtlasTable.p22.e0,0,54,133,160120470978441115698645909⟩
theorem f0_ok : checked .k24 f0=true := by decide +kernel
def f1 : Sheet := ⟨⟨1360734,79,54,true,⟨37,31,81101936228166387⟩,⟨34,21,2189752278160492449⟩⟩,WalletPortAtlasTable.p22.e1,0,54,133,160120470978441115698645909⟩
theorem f1_ok : checked .k24 f1=true := by decide +kernel
def f2 : Sheet := ⟨⟨1360734,79,54,true,⟨37,31,81101936228166297⟩,⟨34,21,2189752278160490019⟩⟩,WalletPortAtlasTable.p22.e2,0,54,133,160120470978441115698645909⟩
theorem f2_ok : checked .k24 f2=true := by decide +kernel
def sheets : List Sheet := [f0,f1,f2]
theorem all : sheets.all (checked .k24)=true := by simp only [sheets,List.all_cons,List.all_nil,f0_ok,f1_ok,f2_ok,Bool.and_self]
end p22
def r29 : List Sheet := p0.sheets ++ p1.sheets ++ p2.sheets ++ p3.sheets ++ p4.sheets ++ p5.sheets ++ p6.sheets ++ p7.sheets ++ p8.sheets
theorem r29_ok : r29.all (checked .r29)=true := by simp only [r29,List.all_append,p0.all,p1.all,p2.all,p3.all,p4.all,p5.all,p6.all,p7.all,p8.all,Bool.and_self]
def r40 : List Sheet := p9.sheets ++ p10.sheets ++ p11.sheets ++ p12.sheets ++ p13.sheets ++ p14.sheets ++ p15.sheets ++ p16.sheets ++ p17.sheets ++ p18.sheets ++ p19.sheets
theorem r40_ok : r40.all (checked .r40)=true := by simp only [r40,List.all_append,p9.all,p10.all,p11.all,p12.all,p13.all,p14.all,p15.all,p16.all,p17.all,p18.all,p19.all,Bool.and_self]
def k24 : List Sheet := p20.sheets ++ p21.sheets ++ p22.sheets
theorem k24_ok : k24.all (checked .k24)=true := by simp only [k24,List.all_append,p20.all,p21.all,p22.all,Bool.and_self]
def book : Row → List Sheet | .r29=>r29 | .r40=>r40 | .k24=>k24
theorem all (z:Row) : (book z).all (checked z)=true := by cases z with | r29=>exact r29_ok | r40=>exact r40_ok | k24=>exact k24_ok
theorem member {z f} (inside:f∈book z) : checked z f=true := List.all_eq_true.mp (all z) f inside
#print axioms member
end CollatzConjecture.WalletPortPumpBook
