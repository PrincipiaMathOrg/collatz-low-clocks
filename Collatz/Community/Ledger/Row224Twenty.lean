import Collatz.Community.Ledger.Row224PartialDAG

/-! Forty-three disjoint leaves exhaust the 314 helper progression.
Each path uses only residual 224 gates outside the entire entry progression. -/
namespace CollatzConjecture.Row224Twenty
open Row224PartialDAG
open ThreeHeightSixGateCertificates (Gate)
open MenuGateCertificates (Leaf)
open ThreeLowPairRank (Q)

set_option maxRecDepth 45000
set_option maxHeartbeats 6000000

private def Covers (a m : ℕ) := ∀ u, Certified (a+m*u)

private theorem branch {a m : ℕ} (l : Covers a (2*m)) (r : Covers (a+m) (2*m)) :
    Covers a m := by
  intro u
  rcases Nat.even_or_odd u with ⟨v,h⟩ | ⟨v,h⟩
  · rw [h, show a + m*(v+v) = a+2*m*v by ring]
    exact l v
  · rw [h, show a + m*(2*v+1) = a+m+2*m*v by ring]
    exact r v

private def g0_16 : List Gate := [
  ⟨⟨10707796,226492416⟩,23,false⟩,
  ⟨⟨650498644,13759414272⟩,21,false⟩,
  ⟨⟨13877304436,293534171136⟩,27,true⟩,
  ⟨⟨6776020,143327232⟩,16,true⟩]
private theorem p0_16 : Covers 0 16 := by
  have ok : (⟨111538,147456,0,16,18,g0_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨0,16,18,g0_16,u,rfl,ok⟩

private def g2_16 : List Gate := [
  ⟨⟨39019348,226492416⟩,23,false⟩,
  ⟨⟨843769684,4897760256⟩,10,false⟩,
  ⟨⟨3745857844,21743271936⟩,28,true⟩,
  ⟨⟨24691924,143327232⟩,16,true⟩]
private theorem p2_16 : Covers 2 16 := by
  have ok : (⟨111538,147456,2,16,18,g2_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨2,16,18,g2_16,u,rfl,ok⟩

private def g4_16 : List Gate := [
  ⟨⟨67330900,226492416⟩,23,false⟩,
  ⟨⟨1533882196,5159780352⟩,18,true⟩,
  ⟨⟨196336938196,660451885056⟩,25,false⟩,
  ⟨⟨7271738452,24461180928⟩,25,true⟩]
private theorem p4_16 : Covers 4 16 := by
  have ok : (⟨111538,147456,4,16,18,g4_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨4,16,18,g4_16,u,rfl,ok⟩

private def g10_16 : List Gate := [
  ⟨⟨152265556,226492416⟩,23,false⟩,
  ⟨⟨24667020820,36691771392⟩,24,true⟩,
  ⟨⟨58469975380,86973087744⟩,30,true⟩,
  ⟨⟨1218125332,1811939328⟩,26,false⟩]
private theorem p10_16 : Covers 10 16 := by
  have ok : (⟨111538,147456,10,16,18,g10_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨10,16,18,g10_16,u,rfl,ok⟩

private def g12_16 : List Gate := [
  ⟨⟨180577108,226492416⟩,23,false⟩,
  ⟨⟨4113772372,5159780352⟩,18,true⟩,
  ⟨⟨526562880724,660451885056⟩,25,false⟩,
  ⟨⟨19502328916,24461180928⟩,25,true⟩]
private theorem p12_16 : Covers 12 16 := by
  have ok : (⟨111538,147456,12,16,18,g12_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨12,16,18,g12_16,u,rfl,ok⟩

private def g13_16 : List Gate := [
  ⟨⟨194732884,226492416⟩,23,false⟩,
  ⟨⟨9085457316052,10567230160896⟩,29,false⟩,
  ⟨⟨112166139700,130459631616⟩,29,true⟩,
  ⟨⟨123229396,143327232⟩,16,true⟩]
private theorem p13_16 : Covers 13 16 := by
  have ok : (⟨111538,147456,13,16,18,g13_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨13,16,18,g13_16,u,rfl,ok⟩

private def g14_16 : List Gate := [
  ⟨⟨208888660,226492416⟩,23,false⟩,
  ⟨⟨2436477409684,2641807540224⟩,27,false⟩,
  ⟨⟨9517489876,10319560704⟩,19,true⟩,
  ⟨⟨132187348,143327232⟩,16,true⟩]
private theorem p14_16 : Covers 14 16 := by
  have ok : (⟨111538,147456,14,16,18,g14_16⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨14,16,18,g14_16,u,rfl,ok⟩

private def g1_32 : List Gate := [
  ⟨⟨24863572,452984832⟩,24,false⟩,
  ⟨⟨403244884,7346640384⟩,9,false⟩,
  ⟨⟨18125553268,330225942528⟩,24,false⟩,
  ⟨⟨23600980,429981696⟩,16,true⟩]
private theorem p1_32 : Covers 1 32 := by
  have ok : (⟨111538,147456,1,32,19,g1_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨1,32,19,g1_32,u,rfl,ok⟩

private def g3_32 : List Gate := [
  ⟨⟨1134400852,9663676416⟩,30,false⟩,
  ⟨⟨116293812436,990677827584⟩,24,true⟩,
  ⟨⟨2552401972,21743271936⟩,28,true⟩,
  ⟨⟨16824916,143327232⟩,16,true⟩]
private theorem p3_32 : Covers 3 32 := by
  have ok : (⟨111538,147456,3,32,19,g3_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨3,32,19,g3_32,u,rfl,ok⟩

private def g5_32 : List Gate := [
  ⟨⟨81486676,452984832⟩,24,false⟩,
  ⟨⟨9900631252,55037657088⟩,23,false⟩,
  ⟨⟨51565780,286654464⟩,17,true⟩]
private theorem p5_32 : Covers 5 32 := by
  have ok : (⟨111538,147456,5,32,19,g5_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨5,32,19,g5_32,u,rfl,ok⟩

private def g11_32 : List Gate := [
  ⟨⟨443790676,1207959552⟩,27,false⟩,
  ⟨⟨35947044820,97844723712⟩,27,true⟩,
  ⟨⟨1263763252,3439853568⟩,19,false⟩,
  ⟨⟨266575060,725594112⟩,12,true⟩]
private theorem p11_32 : Covers 11 32 := by
  have ok : (⟨111538,147456,11,32,19,g11_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨11,32,19,g11_32,u,rfl,ok⟩

private def g17_32 : List Gate := [
  ⟨⟨251355988,452984832⟩,24,false⟩,
  ⟨⟨159061204,286654464⟩,17,true⟩]
private theorem p17_32 : Covers 17 32 := by
  have ok : (⟨111538,147456,17,32,19,g17_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨17,32,19,g17_32,u,rfl,ok⟩

private def g19_32 : List Gate := [
  ⟨⟨745780564,1207959552⟩,27,false⟩,
  ⟨⟨3669799723732,5944066965504⟩,25,false⟩,
  ⟨⟨1834899861844,2972033482752⟩,24,true⟩,
  ⟨⟨559335412,905969664⟩,25,false⟩]
private theorem p19_32 : Covers 19 32 := by
  have ok : (⟨111538,147456,19,32,19,g19_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨19,32,19,g19_32,u,rfl,ok⟩

private def g21_32 : List Gate := [
  ⟨⟨307979092,452984832⟩,24,false⟩,
  ⟨⟨3695749012,5435817984⟩,26,false⟩,
  ⟨⟨133046965396,195689447424⟩,28,true⟩,
  ⟨⟨194893012,286654464⟩,17,true⟩]
private theorem p21_32 : Covers 21 32 := by
  have ok : (⟨111538,147456,21,32,19,g21_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨21,32,19,g21_32,u,rfl,ok⟩

private def g22_32 : List Gate := [
  ⟨⟨322134868,452984832⟩,24,false⟩,
  ⟨⟨6965970004,9795520512⟩,11,false⟩,
  ⟨⟨30924947764,43486543872⟩,29,true⟩,
  ⟨⟨203850964,286654464⟩,17,true⟩]
private theorem p22_32 : Covers 22 32 := by
  have ok : (⟨111538,147456,22,32,19,g22_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨22,32,19,g22_32,u,rfl,ok⟩

private def g23_32 : List Gate := [
  ⟨⟨7174198612,9663676416⟩,30,false⟩,
  ⟨⟨735467454676,990677827584⟩,24,true⟩,
  ⟨⟨21522595924,28991029248⟩,30,true⟩]
private theorem p23_32 : Covers 23 32 := by
  have ok : (⟨111538,147456,23,32,19,g23_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨23,32,19,g23_32,u,rfl,ok⟩

private def g25_32 : List Gate := [
  ⟨⟨364602196,452984832⟩,24,false⟩,
  ⟨⟨1890097845652,2348273369088⟩,30,false⟩,
  ⟨⟨78754076884,97844723712⟩,27,true⟩]
private theorem p25_32 : Covers 25 32 := by
  have ok : (⟨111538,147456,25,32,19,g25_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨25,32,19,g25_32,u,rfl,ok⟩

private def g27_32 : List Gate := [
  ⟨⟨1047770452,1207959552⟩,27,false⟩,
  ⟨⟨84869406676,97844723712⟩,27,true⟩,
  ⟨⟨31826027764,36691771392⟩,24,true⟩]
private theorem p27_32 : Covers 27 32 := by
  have ok : (⟨111538,147456,27,32,19,g27_32⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨27,32,19,g27_32,u,rfl,ok⟩

private def g7_64 : List Gate := [
  ⟨⟨292795732,2415919104⟩,28,false⟩,
  ⟨⟨219596788,1811939328⟩,26,false⟩,
  ⟨⟨8893672660,73383542784⟩,25,true⟩]
private theorem p7_64 : Covers 7 64 := by
  have ok : (⟨111538,147456,7,64,20,g7_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨7,64,20,g7_64,u,rfl,ok⟩

private def g8_64 : List Gate := [
  ⟨⟨7747156,56623104⟩,21,false⟩,
  ⟨⟨627519700,4586471424⟩,21,true⟩]
private theorem p8_64 : Covers 8 64 := by
  have ok : (⟨111538,147456,8,64,20,g8_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨8,64,20,g8_64,u,rfl,ok⟩

private def g9_64 : List Gate := [
  ⟨⟨138109780,905969664⟩,25,false⟩,
  ⟨⟨9943904116,65229815808⟩,28,false⟩,
  ⟨⟨1812276525268,11888133931008⟩,26,true⟩,
  ⟨⟨414329140,2717908992⟩,25,true⟩]
private theorem p9_64 : Covers 9 64 := by
  have ok : (⟨111538,147456,9,64,20,g9_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨9,64,20,g9_64,u,rfl,ok⟩

private def g15_64 : List Gate := [
  ⟨⟨223044436,905969664⟩,25,false⟩,
  ⟨⟨1734393625300,7044820107264⟩,30,false⟩,
  ⟨⟨32118400468,130459631616⟩,29,true⟩]
private theorem p15_64 : Covers 15 64 := by
  have ok : (⟨111538,147456,15,64,20,g15_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨15,64,20,g15_64,u,rfl,ok⟩

private def g24_64 : List Gate := [
  ⟨⟨350446420,905969664⟩,25,false⟩,
  ⟨⟨56772319060,146767085568⟩,26,false⟩,
  ⟨⟨227089276372,587068342272⟩,28,true⟩,
  ⟨⟨221766868,573308928⟩,18,true⟩]
private theorem p24_64 : Covers 24 64 := by
  have ok : (⟨111538,147456,24,64,20,g24_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨24,64,20,g24_64,u,rfl,ok⟩

private def g31_64 : List Gate := [
  ⟨⟨449536852,905969664⟩,25,false⟩,
  ⟨⟨1165199549140,2348273369088⟩,30,true⟩,
  ⟨⟨64733308372,130459631616⟩,29,true⟩]
private theorem p31_64 : Covers 31 64 := by
  have ok : (⟨111538,147456,31,64,20,g31_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨31,64,20,g31_64,u,rfl,ok⟩

private def g40_64 : List Gate := [
  ⟨⟨576938836,905969664⟩,25,false⟩,
  ⟨⟨1682353633492,2641807540224⟩,27,false⟩,
  ⟨⟨124618787668,195689447424⟩,28,true⟩,
  ⟨⟨4615511572,7247757312⟩,28,false⟩]
private theorem p40_64 : Covers 40 64 := by
  have ok : (⟨111538,147456,40,64,20,g40_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨40,64,20,g40_64,u,rfl,ok⟩

private def g41_64 : List Gate := [
  ⟨⟨591094612,905969664⟩,25,false⟩,
  ⟨⟨374052052,573308928⟩,18,true⟩]
private theorem p41_64 : Covers 41 64 := by
  have ok : (⟨111538,147456,41,64,20,g41_64⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨41,64,20,g41_64,u,rfl,ok⟩

private def g6_128 : List Gate := [
  ⟨⟨255046996,4831838208⟩,29,false⟩,
  ⟨⟨2117850497236,40122452017152⟩,23,false⟩,
  ⟨⟨3346726711636,63403380965376⟩,30,true⟩,
  ⟨⟨191285236,3623878656⟩,27,false⟩]
private theorem p6_128 : Covers 6 128 := by
  have ok : (⟨111538,147456,6,128,21,g6_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨6,128,21,g6_128,u,rfl,ok⟩

private def g38_128 : List Gate := [
  ⟨⟨548627284,1811939328⟩,26,false⟩,
  ⟨⟨1199847883060,3962711310336⟩,26,false⟩,
  ⟨⟨12498415444,41278242816⟩,21,true⟩,
  ⟨⟨154301428,509607936⟩,21,true⟩]
private theorem p38_128 : Covers 38 128 := by
  have ok : (⟨111538,147456,38,128,21,g38_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨38,128,21,g38_128,u,rfl,ok⟩

private def g39_128 : List Gate := [
  ⟨⟨562783060,1811939328⟩,26,false⟩,
  ⟨⟨34189068340,110075314176⟩,24,false⟩,
  ⟨⟨7597570708,24461180928⟩,25,false⟩,
  ⟨⟨1688348980,5435817984⟩,26,true⟩]
private theorem p39_128 : Covers 39 128 := by
  have ok : (⟨111538,147456,39,128,21,g39_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨39,128,21,g39_128,u,rfl,ok⟩

private def g56_128 : List Gate := [
  ⟨⟨803431252,1811939328⟩,26,false⟩,
  ⟨⟨762632020,1719926784⟩,18,true⟩]
private theorem p56_128 : Covers 56 128 := by
  have ok : (⟨111538,147456,56,128,21,g56_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨56,128,21,g56_128,u,rfl,ok⟩

private def g63_128 : List Gate := [
  ⟨⟨902521684,1811939328⟩,26,false⟩,
  ⟨⟨5921444845684,11888133931008⟩,26,false⟩,
  ⟨⟨7895259794260,15850845241344⟩,28,true⟩,
  ⟨⟨856690516,1719926784⟩,18,true⟩]
private theorem p63_128 : Covers 63 128 := by
  have ok : (⟨111538,147456,63,128,21,g63_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨63,128,21,g63_128,u,rfl,ok⟩

private def g70_128 : List Gate := [
  ⟨⟨2670966100,4831838208⟩,29,false⟩,
  ⟨⟨216348254164,391378894848⟩,29,true⟩,
  ⟨⟨16025796820,28991029248⟩,30,true⟩]
private theorem p70_128 : Covers 70 128 := by
  have ok : (⟨111538,147456,70,128,21,g70_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨70,128,21,g70_128,u,rfl,ok⟩

private def g102_128 : List Gate := [
  ⟨⟨3878925652,4831838208⟩,29,false⟩,
  ⟨⟨314192977876,391378894848⟩,29,true⟩,
  ⟨⟨11636776468,14495514624⟩,29,false⟩]
private theorem p102_128 : Covers 102 128 := by
  have ok : (⟨111538,147456,102,128,21,g102_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨102,128,21,g102_128,u,rfl,ok⟩

private def g103_128 : List Gate := [
  ⟨⟨1468752724,1811939328⟩,26,false⟩,
  ⟨⟨19828161748,24461180928⟩,25,false⟩,
  ⟨⟨929445076,1146617856⟩,19,true⟩]
private theorem p103_128 : Covers 103 128 := by
  have ok : (⟨111538,147456,103,128,21,g103_128⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨103,128,21,g103_128,u,rfl,ok⟩

private def g47_256 : List Gate := [
  ⟨⟨676029268,3623878656⟩,27,false⟩,
  ⟨⟨2028087604,10871635968⟩,27,true⟩]
private theorem p47_256 : Covers 47 256 := by
  have ok : (⟨111538,147456,47,256,22,g47_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨47,256,22,g47_256,u,rfl,ok⟩

private def g120_256 : List Gate := [
  ⟨⟨1709400916,3623878656⟩,27,false⟩,
  ⟨⟨1282050676,2717908992⟩,25,false⟩,
  ⟨⟨2738129716,5804752896⟩,15,true⟩,
  ⟨⟨1081730260,2293235712⟩,20,true⟩]
private theorem p120_256 : Covers 120 256 := by
  have ok : (⟨111538,147456,120,256,22,g120_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨120,256,22,g120_256,u,rfl,ok⟩

private def g127_256 : List Gate := [
  ⟨⟨1808491348,3623878656⟩,27,false⟩,
  ⟨⟨109865849428,220150628352⟩,25,false⟩,
  ⟨⟨1144435924,2293235712⟩,20,true⟩]
private theorem p127_256 : Covers 127 256 := by
  have ok : (⟨111538,147456,127,256,22,g127_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨127,256,22,g127_256,u,rfl,ok⟩

private def g175_256 : List Gate := [
  ⟨⟨2487968596,3623878656⟩,27,false⟩,
  ⟨⟨1865976436,2717908992⟩,25,false⟩,
  ⟨⟨3985244596,5804752896⟩,15,true⟩,
  ⟨⟨1574417620,2293235712⟩,20,true⟩]
private theorem p175_256 : Covers 175 256 := by
  have ok : (⟨111538,147456,175,256,22,g175_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨175,256,22,g175_256,u,rfl,ok⟩

private def g239_256 : List Gate := [
  ⟨⟨3393938260,3623878656⟩,27,false⟩,
  ⟨⟨412363498708,440301256704⟩,26,false⟩,
  ⟨⟨10181814580,10871635968⟩,27,true⟩]
private theorem p239_256 : Covers 239 256 := by
  have ok : (⟨111538,147456,239,256,22,g239_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨239,256,22,g239_256,u,rfl,ok⟩

private def g248_256 : List Gate := [
  ⟨⟨3521340244,3623878656⟩,27,false⟩,
  ⟨⟨10564020532,10871635968⟩,27,true⟩]
private theorem p248_256 : Covers 248 256 := by
  have ok : (⟨111538,147456,248,256,22,g248_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨248,256,22,g248_256,u,rfl,ok⟩

private def g255_256 : List Gate := [
  ⟨⟨3620430676,3623878656⟩,27,false⟩,
  ⟨⟨23753645718868,23776267862016⟩,27,false⟩,
  ⟨⟨586509770836,587068342272⟩,28,true⟩,
  ⟨⟨10861291828,10871635968⟩,27,true⟩]
private theorem p255_256 : Covers 255 256 := by
  have ok : (⟨111538,147456,255,256,22,g255_256⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨255,256,22,g255_256,u,rfl,ok⟩

private def g111_512 : List Gate := [
  ⟨⟨1581998932,7247757312⟩,28,false⟩,
  ⟨⟨4745996596,21743271936⟩,28,true⟩]
private theorem p111_512 : Covers 111 512 := by
  have ok : (⟨111538,147456,111,512,23,g111_512⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨111,512,23,g111_512,u,rfl,ok⟩

private def g367_512 : List Gate := [
  ⟨⟨5205877588,7247757312⟩,28,false⟩,
  ⟨⟨16677618580,23219011584⟩,17,false⟩,
  ⟨⟨3294344404,4586471424⟩,21,true⟩]
private theorem p367_512 : Covers 367 512 := by
  have ok : (⟨111538,147456,367,512,23,g367_512⟩ : Leaf).Valid menu := by decide +kernel
  exact fun u => ⟨367,512,23,g367_512,u,rfl,ok⟩

private theorem all : Covers 0 1 :=
  
    (branch (a:=0) (m:=1) 
    (branch (a:=0) (m:=2) 
    (branch (a:=0) (m:=4) 
    (branch (a:=0) (m:=8) p0_16 
    (branch (a:=8) (m:=16) 
    (branch (a:=8) (m:=32) p8_64 p40_64) 
    (branch (a:=24) (m:=32) p24_64 
    (branch (a:=56) (m:=64) p56_128 
    (branch (a:=120) (m:=128) p120_256 p248_256))))) 
    (branch (a:=4) (m:=8) p4_16 p12_16)) 
    (branch (a:=2) (m:=4) 
    (branch (a:=2) (m:=8) p2_16 p10_16) 
    (branch (a:=6) (m:=8) 
    (branch (a:=6) (m:=16) 
    (branch (a:=6) (m:=32) 
    (branch (a:=6) (m:=64) p6_128 p70_128) 
    (branch (a:=38) (m:=64) p38_128 p102_128)) p22_32) p14_16))) 
    (branch (a:=1) (m:=2) 
    (branch (a:=1) (m:=4) 
    (branch (a:=1) (m:=8) 
    (branch (a:=1) (m:=16) p1_32 p17_32) 
    (branch (a:=9) (m:=16) 
    (branch (a:=9) (m:=32) p9_64 p41_64) p25_32)) 
    (branch (a:=5) (m:=8) 
    (branch (a:=5) (m:=16) p5_32 p21_32) p13_16)) 
    (branch (a:=3) (m:=4) 
    (branch (a:=3) (m:=8) 
    (branch (a:=3) (m:=16) p3_32 p19_32) 
    (branch (a:=11) (m:=16) p11_32 p27_32)) 
    (branch (a:=7) (m:=8) 
    (branch (a:=7) (m:=16) 
    (branch (a:=7) (m:=32) p7_64 
    (branch (a:=39) (m:=64) p39_128 p103_128)) p23_32) 
    (branch (a:=15) (m:=16) 
    (branch (a:=15) (m:=32) p15_64 
    (branch (a:=47) (m:=64) 
    (branch (a:=47) (m:=128) p47_256 p175_256) 
    (branch (a:=111) (m:=128) 
    (branch (a:=111) (m:=256) p111_512 p367_512) p239_256))) 
    (branch (a:=31) (m:=32) p31_64 
    (branch (a:=63) (m:=64) p63_128 
    (branch (a:=127) (m:=128) p127_256 p255_256))))))))

theorem certified (k : ℕ) : Certified k := by simpa using all k

abbrev chosen : ℕ → Prop := fun _ => True

theorem entry_iff {b : ℕ} : Entry chosen b ↔ b % 15552 = 11764 := by
  constructor
  · rintro ⟨k,_,rfl⟩
    unfold B
    omega
  · intro h
    exact ⟨b/15552, trivial, by unfold B; omega⟩

theorem helper_iff {c : ℕ} : Helper chosen c ↔ c % 147456 = 111538 := by
  constructor
  · rintro ⟨k,_,rfl⟩
    unfold C
    omega
  · intro h
    exact ⟨c/147456, trivial, by unfold C; omega⟩

theorem remaining_zero {b : ℕ} (r : b%576=244) (off : b%15552≠11764) :
    level chosen b = 0 := untouched r (fun h => off (entry_iff.mp h))

theorem open_steps_iff_rest :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ b, Row224HeightThreeMerged.Rest b → b%15552≠11764 →
      TriplingAgreementBelowWith (weight chosen) ReachesOne b → Q ReachesOne b) := by
  rw [Row224PartialDAG.open_steps_iff_rest (S:=chosen) (fun k _ => certified k)]
  exact ⟨fun f b r off => f b ⟨r, fun h => off (entry_iff.mp h)⟩,
    fun f b r => f b r.1 (fun h => r.2 (entry_iff.mpr h))⟩

#print axioms certified
#print axioms remaining_zero
#print axioms open_steps_iff_rest
end CollatzConjecture.Row224Twenty
