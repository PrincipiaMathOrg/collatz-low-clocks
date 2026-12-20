import Collatz.Community.Ledger.OriginalStrictIntervalSample
namespace CollatzConjecture.OriginalStrictMerge
open Function OriginalStrictIntervalSample
set_option maxRecDepth 150000
set_option maxHeartbeats 6000000
private def l1 : ℕ := 547737737394210288117701803395269130673855501207449595454764320737655861654110209998986352536243
private theorem lstep0 : run 128 x=l1 := by decide_cbv
private theorem lend1 : shortcutStep^[9145] b=l1 := by
  rw [show 9145=128+9017 by decide +kernel,iterate_add_apply,lo,←correct];exact lstep0
private def l2 : ℕ := 2527229820741409429606426389931599332133042396255198065520291140703398485585694094947
private theorem lstep1 : run 128 l1=l2 := by decide_cbv
private theorem lend2 : shortcutStep^[9273] b=l2 := by
  rw [show 9273=128+9145 by decide +kernel,iterate_add_apply,lend1,←correct];exact lstep1
private def l3 : ℕ := 688540290971736445455726473826602606453022970995664275778862203924200762626327
private theorem lstep2 : run 128 l2=l3 := by decide_cbv
private theorem lend3 : shortcutStep^[9401] b=l3 := by
  rw [show 9401=128+9273 by decide +kernel,iterate_add_apply,lend2,←correct];exact lstep2
private def l4 : ℕ := 15194940325744197873469394663109885065794507470776729800820577322191836834
private theorem lstep3 : run 128 l3=l4 := by decide_cbv
private theorem lend4 : shortcutStep^[9529] b=l4 := by
  rw [show 9529=128+9401 by decide +kernel,iterate_add_apply,lend3,←correct];exact lstep3
private def l5 : ℕ := 1892931232845061291530215520539947105906131161402090742549401462
private theorem lstep4 : run 128 l4=l5 := by decide_cbv
private theorem lend5 : shortcutStep^[9657] b=l5 := by
  rw [show 9657=128+9529 by decide +kernel,iterate_add_apply,lend4,←correct];exact lstep4
private def l6 : ℕ := 57302945838418349698340536184513197004529549578561851289
private theorem lstep5 : run 128 l5=l6 := by decide_cbv
private theorem lend6 : shortcutStep^[9785] b=l6 := by
  rw [show 9785=128+9657 by decide +kernel,iterate_add_apply,lend5,←correct];exact lstep5
private def l7 : ℕ := 64247361442423199489584470170328099545070342181
private theorem lstep6 : run 128 l6=l7 := by decide_cbv
private theorem lend7 : shortcutStep^[9913] b=l7 := by
  rw [show 9913=128+9785 by decide +kernel,iterate_add_apply,lend6,←correct];exact lstep6
private def l8 : ℕ := 5834701772229362976130049387600056974620
private theorem lstep7 : run 128 l7=l8 := by decide_cbv
private theorem lend8 : shortcutStep^[10041] b=l8 := by
  rw [show 10041=128+9913 by decide +kernel,iterate_add_apply,lend7,←correct];exact lstep7
private def l9 : ℕ := 1589656478018894849817056499265802
private theorem lstep8 : run 128 l8=l9 := by decide_cbv
private theorem lend9 : shortcutStep^[10169] b=l9 := by
  rw [show 10169=128+10041 by decide +kernel,iterate_add_apply,lend8,←correct];exact lstep8
private def l10 : ℕ := 144366574148650425288842980
private theorem lstep9 : run 128 l9=l10 := by decide_cbv
private theorem lend10 : shortcutStep^[10297] b=l10 := by
  rw [show 10297=128+10169 by decide +kernel,iterate_add_apply,lend9,←correct];exact lstep9
private def l11 : ℕ := 353992272248389166401
private theorem lstep10 : run 128 l10=l11 := by decide_cbv
private theorem lend11 : shortcutStep^[10425] b=l11 := by
  rw [show 10425=128+10297 by decide +kernel,iterate_add_apply,lend10,←correct];exact lstep10
private def l12 : ℕ := 396891802516
private theorem lstep11 : run 128 l11=l12 := by decide_cbv
private theorem lend12 : shortcutStep^[10553] b=l12 := by
  rw [show 10553=128+10425 by decide +kernel,iterate_add_apply,lend11,←correct];exact lstep11
private def l13 : ℕ := 155
private theorem lstep12 : run 128 l12=l13 := by decide_cbv
private theorem lend13 : shortcutStep^[10681] b=l13 := by
  rw [show 10681=128+10553 by decide +kernel,iterate_add_apply,lend12,←correct];exact lstep12
private def l14 : ℕ := 2
private theorem lstep13 : run 54 l13=l14 := by decide_cbv
private theorem lend14 : shortcutStep^[10735] b=l14 := by
  rw [show 10735=54+10681 by decide +kernel,iterate_add_apply,lend13,←correct];exact lstep13
theorem ldone : shortcutStep^[10735] b=2 := lend14
private def u1 : ℕ := 79406643636464067141506996136886052458262569564477304663512227300772960852762352538883402415
private theorem ustep0 : run 128 y=u1 := by decide_cbv
private theorem uend1 : shortcutStep^[8183] (9*b-1)=u1 := by
  rw [show 8183=128+8055 by decide +kernel,iterate_add_apply,hi,←correct];exact ustep0
private def u2 : ℕ := 64902692741849805565179507140661557068276338375212446672265852195353897255280275485130
private theorem ustep1 : run 128 u1=u2 := by decide_cbv
private theorem uend2 : shortcutStep^[8311] (9*b-1)=u2 := by
  rw [show 8311=128+8183 by decide +kernel,iterate_add_apply,uend1,←correct];exact ustep1
private def u3 : ℕ := 654912941794848822214253972842760679434532144948400803744203053656681419234137
private theorem ustep2 : run 128 u2=u3 := by decide_cbv
private theorem uend3 : shortcutStep^[8439] (9*b-1)=u3 := by
  rw [show 8439=128+8311 by decide +kernel,iterate_add_apply,uend2,←correct];exact ustep2
private def u4 : ℕ := 178430130811091537843198181323867690921455881847013135034311702272841699
private theorem ustep3 : run 128 u3=u4 := by decide_cbv
private theorem uend4 : shortcutStep^[8567] (9*b-1)=u4 := by
  rw [show 8567=128+8439 by decide +kernel,iterate_add_apply,uend3,←correct];exact ustep3
private def u5 : ℕ := 5401449320714321572877268360871890357009363276579780464067749885
private theorem ustep4 : run 128 u4=u5 := by decide_cbv
private theorem uend5 : shortcutStep^[8695] (9*b-1)=u5 := by
  rw [show 8695=128+8567 by decide +kernel,iterate_add_apply,uend4,←correct];exact ustep4
private def u6 : ℕ := 74765911858515047439141053682673775893903648953096188
private theorem ustep5 : run 128 u5=u6 := by decide_cbv
private theorem uend6 : shortcutStep^[8823] (9*b-1)=u6 := by
  rw [show 8823=128+8695 by decide +kernel,iterate_add_apply,uend5,←correct];exact ustep5
private def u7 : ℕ := 20369869919755353917672821523684953323400327355
private theorem ustep6 : run 128 u6=u7 := by decide_cbv
private theorem uend7 : shortcutStep^[8951] (9*b-1)=u7 := by
  rw [show 8951=128+8823 by decide +kernel,iterate_add_apply,uend6,←correct];exact ustep6
private def u8 : ℕ := 68515346434017922595941781304101947513
private theorem ustep7 : run 128 u7=u8 := by decide_cbv
private theorem uend8 : shortcutStep^[9079] (9*b-1)=u8 := by
  rw [show 9079=128+8951 by decide +kernel,iterate_add_apply,uend7,←correct];exact ustep7
private def u9 : ℕ := 2074101329031405661689183233012
private theorem ustep8 : run 128 u8=u9 := by decide_cbv
private theorem uend9 : shortcutStep^[9207] (9*b-1)=u9 := by
  rw [show 9207=128+9079 by decide +kernel,iterate_add_apply,uend8,←correct];exact ustep8
private def u10 : ℕ := 62787339581398488447421
private theorem ustep9 : run 128 u9=u10 := by decide_cbv
private theorem uend10 : shortcutStep^[9335] (9*b-1)=u10 := by
  rw [show 9335=128+9207 by decide +kernel,iterate_add_apply,uend9,←correct];exact ustep9
private def u11 : ℕ := 461870757921387952
private theorem ustep10 : run 128 u10=u11 := by decide_cbv
private theorem uend11 : shortcutStep^[9463] (9*b-1)=u11 := by
  rw [show 9463=128+9335 by decide +kernel,iterate_add_apply,uend10,←correct];exact ustep10
private def u12 : ℕ := 2131049
private theorem ustep11 : run 128 u11=u12 := by decide_cbv
private theorem uend12 : shortcutStep^[9591] (9*b-1)=u12 := by
  rw [show 9591=128+9463 by decide +kernel,iterate_add_apply,uend11,←correct];exact ustep11
private def u13 : ℕ := 2
private theorem ustep12 : run 128 u12=u13 := by decide_cbv
private theorem uend13 : shortcutStep^[9719] (9*b-1)=u13 := by
  rw [show 9719=128+9591 by decide +kernel,iterate_add_apply,uend12,←correct];exact ustep12
private def u14 : ℕ := 2
private theorem ustep13 : run 128 u13=u14 := by decide_cbv
private theorem uend14 : shortcutStep^[9847] (9*b-1)=u14 := by
  rw [show 9847=128+9719 by decide +kernel,iterate_add_apply,uend13,←correct];exact ustep13
private def u15 : ℕ := 2
private theorem ustep14 : run 128 u14=u15 := by decide_cbv
private theorem uend15 : shortcutStep^[9975] (9*b-1)=u15 := by
  rw [show 9975=128+9847 by decide +kernel,iterate_add_apply,uend14,←correct];exact ustep14
private def u16 : ℕ := 2
private theorem ustep15 : run 128 u15=u16 := by decide_cbv
private theorem uend16 : shortcutStep^[10103] (9*b-1)=u16 := by
  rw [show 10103=128+9975 by decide +kernel,iterate_add_apply,uend15,←correct];exact ustep15
private def u17 : ℕ := 2
private theorem ustep16 : run 128 u16=u17 := by decide_cbv
private theorem uend17 : shortcutStep^[10231] (9*b-1)=u17 := by
  rw [show 10231=128+10103 by decide +kernel,iterate_add_apply,uend16,←correct];exact ustep16
private def u18 : ℕ := 2
private theorem ustep17 : run 128 u17=u18 := by decide_cbv
private theorem uend18 : shortcutStep^[10359] (9*b-1)=u18 := by
  rw [show 10359=128+10231 by decide +kernel,iterate_add_apply,uend17,←correct];exact ustep17
private def u19 : ℕ := 2
private theorem ustep18 : run 128 u18=u19 := by decide_cbv
private theorem uend19 : shortcutStep^[10487] (9*b-1)=u19 := by
  rw [show 10487=128+10359 by decide +kernel,iterate_add_apply,uend18,←correct];exact ustep18
private def u20 : ℕ := 2
private theorem ustep19 : run 128 u19=u20 := by decide_cbv
private theorem uend20 : shortcutStep^[10615] (9*b-1)=u20 := by
  rw [show 10615=128+10487 by decide +kernel,iterate_add_apply,uend19,←correct];exact ustep19
private def u21 : ℕ := 2
private theorem ustep20 : run 120 u20=u21 := by decide_cbv
private theorem uend21 : shortcutStep^[10735] (9*b-1)=u21 := by
  rw [show 10735=120+10615 by decide +kernel,iterate_add_apply,uend20,←correct];exact ustep20
theorem udone : shortcutStep^[10735] (9*b-1)=2 := uend21
theorem contact : shortcutStep^[10735] b=shortcutStep^[10735] (9*b-1) := ldone.trans udone.symm
#print axioms contact
end CollatzConjecture.OriginalStrictMerge
