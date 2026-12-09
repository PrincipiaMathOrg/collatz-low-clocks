-- Source by @kolpakovalexander (findings note n-14def22eb7), submitted unchanged.
import Collatz.Community.Ledger.TriplingClockThirteenFilledBands

/-! Disjoint ternary bands with both original-budget surcharge repairs.
For each phase the table omits rows already included in a broader recorded
band. The resulting residues can be used directly without a price guard. -/
namespace CollatzConjecture.TriplingClockThirteenEntireTernaryBands
open TriplingClockThirteenFilledBands TriplingClockThirteenSingleGateBands

private def cert (i : Fin 51) : Filled := match i.val with
  | 0 => ⟨2,2,⟨411326,8,"DDDDDIIDDDIIDIRHOHHHOHOHOHHHHOOHHOOHOHOHOHOH"⟩,⟨73501,4,"ODDIDDDDDIIDDIIDIDIIIIIRHHHHHOHOOHOOHOOHOOHOOHOOOOHOHHOHHHOHO"⟩⟩
  | 1 => ⟨5,2,⟨355862,4,"OODDDDIDIIDIRHOHHHHOHHOHOOHOHOHOHOHOH"⟩,⟨452670,4,"ODGOHHIDIIDDDIRHORHOHHOHOOHOHOHOHOHOH"⟩⟩
  | 2 => ⟨10,2,⟨35677,4,"ODGOHHIDIIDIDROOHODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨307448,8,"DDDDDIDDIIIDDIIIRHHHOOOOHOOOHOHOHHOHOHOHOHOHOHOH"⟩⟩
  | 3 => ⟨12,2,⟨176773,4,"ODGOHHIDIIDIDIDDIIDIRHOHHHOOOHHHHOHOOHOHOHOHOHOH"⟩,⟨225177,4,"ODDDDIIDIIRHHOOOHHHHOHOOHOHOHOHOHOH"⟩⟩
  | 4 => ⟨15,2,⟨76267,8,"ODDIIDIIDDIDIIDDIIDDDIIDIRHOHHHOHOHOHOHOHOHOOHHHOHHOHHHOHOOHOHOH"⟩,⟨173075,4,"ODDIDDDIDIIIIRHHHHOOHHHOHOHHOHHHOHOOHOHOH"⟩⟩
  | 5 => ⟨19,2,⟨433250,4,"ODDIDDDIDIRHOHOHHOOOHOHOHOHOHOHOHOH"⟩,⟨481654,4,"ODDIDDDIDIRHOHOHHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 6 => ⟨22,2,⟨158285,8,"ODDIIGHOHHHHIDDIDIIIDIIIIII"⟩,⟨182487,8,"ODDIIGHOHHHHIDDIDIIDDIIIIDDDIIIDIIIIDIDIDGOHOHHOOHHHHHOHHHHOOOOHOOHHHOHHOOHOHOHOHOH"⟩⟩
  | 7 => ⟨26,2,⟨366525,8,"ODDIIDIDIDIIIIIIIIII"⟩,⟨106855,4,"ODGOHHIDIIDIDIIDDIIDDIIIRHHHOOOOOOHOOOHHHHOHOHOHOHOHOHOH"⟩⟩
  | 8 => ⟨27,2,⟨217782,8,"ODDIIGHOHHHHIDDDDIIIIDIIIIIIII"⟩,⟨241984,8,"ODDIIDIDIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHOOHHHHHOHHOOHOHOHOHOH"⟩⟩
  | 9 => ⟨30,2,⟨518882,8,"DDDDDIIIDIIIIIIIIIIII"⟩,⟨259212,4,"ODDDDIIDROOOOHHIDIDDDDIDIIIRHHHOHOOOOOOHHOOHHHOHOHOHOHOH"⟩⟩
  | 10 => ⟨32,2,⟨402167,4,"ODGOHHIDIIDIDIIDIDIIIIIIIIIIIII"⟩,⟨272332,8,"ODDIIDDDIDROOHHOHHOHHHHHHHHHHHHHHH"⟩⟩
  | 11 => ⟨33,2,⟨108505,4,"ODDDDIIDIDDIIDIRHOHHHOOOHOHHHHOHOOHOHOHOHOHOH"⟩,⟨120606,8,"DDDIDIIDDDIDIRHOHOHHOHHHOOOOHHOHOHOHOHOHOH"⟩⟩
  | 12 => ⟨40,2,⟨67636,8,"ODDIIGHOHHHHIDDDDIIIDDIDIIIIIIIIIIII"⟩,⟨339407,8,"DDDIDIDIIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHHOHHOOHHHOHHOOHOHOHOHOH"⟩⟩
  | 13 => ⟨42,2,⟨353721,8,"DDDIDIIIDDIDIIDDIIDDDIIDIRHOHHHOHOHOHOHOHOHOOOHOOHOHHHHOOHOHOHOHOH"⟩,⟨377923,4,"ODDDDIIDIIIDROOOHHHHHOHHOHOOHOHOHOHOHOH"⟩⟩
  | 14 => ⟨45,2,⟨506147,4,"ODGOHHIDIIDIDRDIDIDIDDIIDDDIIDIRHOHHHOHOHOHOOHHHOOOOOHOOOOHOHHOHHHOHO"⟩,⟨376312,8,"ODDIIDIIIDDIIDDDDDIRHOOHHOHHOHHHHOOOHHOHHOOHOHOHOHOH"⟩⟩
  | 15 => ⟨46,2,⟨23013,8,"ODDIIGHOHHHHIDDIDIIIDIDIIIIIII"⟩,⟨35114,4,"ODDIDDDIDIDIDIIRHHOOHHOOHHOHHHOHOOHOHOHOHOHOH"⟩⟩
  | 16 => ⟨49,2,⟨219992,8,"ODDIIGHOHHHHIDDIDIIDDIDIIIIIIIIII"⟩,⟨232093,4,"ODDDDIIDIDIIRHHOOHHHOOOHHHOOHOHOHOHOHOH"⟩⟩
  | 17 => ⟨51,2,⟨260721,4,"ODGOHHIDIIDIDRDIDDDIIDIRHOHHHOHOOHHOOHHOHHOOHOHOHOHOH"⟩,⟨309125,4,"ODGOHHIDIIDIDROOHODDIIDDIDIIIIRHHHHOOHHOHHHOOOOHOHHOHOHOHOH"⟩⟩
  | 18 => ⟨52,2,⟨416972,8,"ODDIIGHOHHHHIDDDDIIIIIDIIIIIII"⟩,⟨157302,4,"ODGOHHIDIIDDDIIRHHOHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 19 => ⟨55,2,⟨469032,8,"DDDDDIDDIDIIIIIIIIIIIIIIII"⟩,⟨339197,8,"ODDIIDIDIDDDIIRHHOHOOHOHOOHHHOOHOHOHOHOHOH"⟩⟩
  | 20 => ⟨56,2,⟨517338,8,"DDDIDIIIDIIIIIIIII"⟩,⟨387503,8,"DDDIDIIDDIIIIDDDIIDDIIIRHHHOOOOOOOOOOOOHHOOOOHHOHHOOHOHHOHHHOH"⟩⟩
  | 21 => ⟨59,2,⟨37957,8,"DDDDDIIIIGHOOHHHOOOHHOHODDIIDDIDIDIIIRHHHOHOHHOHOOHOHOHOHOHOH"⟩,⟨439563,8,"DDDDDIIIIDDDIIIRHHHOOHHHHHHOOHOHOOHOHHHOOHOHOH"⟩⟩
  | 22 => ⟨63,2,⟨331549,8,"ODDIIDIDIRHOHOOOHHHOOHOHOHOHOHOH"⟩,⟨201714,4,"ODGOHHIDIIDIDIRHOHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 23 => ⟨66,2,⟨93701,4,"ODGOHHIDIIDIDROOHODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨495307,4,"ODGOHHIDIIDIDROOHODDIRHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 24 => ⟨70,2,⟨383539,8,"ODDIDDIRHOOOOHOHOHOHOHOHOHOH"⟩,⟨253704,8,"ODDIDDIRHOOOOHOHOHOHOHOHOHOH"⟩⟩
  | 25 => ⟨71,2,⟨431846,8,"ODDIIGHOHHHHIDDIDIIIIDDGOOHOOOOHOHHHHOHHIDIIDIDDIIDIDDDIDIRHOHOHHOOHHHOHHHHHHHHHHHHH"⟩,⟨172176,8,"ODDIIDIDIDIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHOOHHOHOOOHOOOHOHHOHHHOH"⟩⟩
  | 26 => ⟨73,2,⟨97384,8,"ODDIIGHOHHHHIDDIDIIIDROOOHHHOHOOHOHOHOHOHOH"⟩,⟨498990,8,"DDGIDDIDIIRHHOOHOHHOHHHHHHHHHHHHHHH"⟩⟩
  | 27 => ⟨75,2,⟨387223,8,"ODDIIGHOHHHHIDDIDIIIIDIIIII"⟩,⟨399324,4,"ODGOHHIDIIDIDIIDDIIRHHOHHOOHOOHHHOOHOHOHOHOHOH"⟩⟩
  | 28 => ⟨77,2,⟨439283,4,"ODGOHHIDIIDDDIIRHHOHOOOHOHOHOHOHOHOHOH"⟩,⟨309448,8,"ODDIIGHOHHHHIDDIDIIRHHOOHOHHOOHOHOHOHOH"⟩⟩
  | 29 => ⟨78,2,⟨242234,4,"ODGOHHIDIIDDDIIIDIRHOHHOOOOOOHHHOHOHOHOHOHOH"⟩,⟨266436,4,"ODGOHHIDIIDDDIIIDIRHOHHOOOOOOHHHOHOHOHOHOHOH"⟩⟩
  | 30 => ⟨81,2,⟨104821,8,"DDDIDIDIIDIIIIIIIIIII"⟩,⟨506427,8,"DDDIDIDIDDIIRHHOHHHHOOHOHOHOOOOHHHOHOHOH"⟩⟩
  | 31 => ⟨83,2,⟨439213,8,"DDDDDIIDIIDDDIIDIRHOHHHOHOHOOHOOHOHHHOOHOHOHOHOHOH"⟩,⟨463415,4,"ODGOHHIDIIDIDIDDIDIIIIRHHHHOOHHOOOOOHOOOOHOHHOHHHOHO"⟩⟩
  | 32 => ⟨85,2,⟨442967,4,"ODDDDIIDIIIDDDIIDIRHOHHHOHOHHOOOOHHOOHHOHOHOHOHOHOH"⟩,⟨455068,4,"ODDDDIDDIIRHHOHHHOHHOHOOHOHOHOHOHOH"⟩⟩
  | 33 => ⟨4,3,⟨355862,4,"OODDDDIDIIDIRHOHHHHOHHOHOOHOHOHOHOHOH"⟩,⟨18037,2,"DIDDDDDDIIIDIIDIIDIIIRHHHOHHOHOOHOOHOOHOOOHOHOOOOHOHHOHHHOHO"⟩⟩
  | 34 => ⟨18,3,⟨303415,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨43745,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 35 => ⟨25,3,⟨57779,2,"ODDIIIIDDIIDDDIIDIRHOHHHOHOHOHOHHOHHHHOHHHHOOHHOOHOH"⟩,⟨154587,2,"DIIDDDDDDIIIDIIDIIDIIIRHHHOHHOHOOHOOHOOHOOOOHHHOOHOOHHHOHOHOHO"⟩⟩
  | 36 => ⟨29,3,⟨136184,2,"DIIIDIDIIIIIIIII"⟩,⟨407955,2,"ODDIIRHHOHHOHOOHOHOHOHOHOH"⟩⟩
  | 37 => ⟨32,3,⟨402167,2,"DIIDGOHHIDIIDIDIIIIIIIIIIIII"⟩,⟨272332,2,"DIIDGOHHIDIIDIDIIRHHOOHHHOHHOHHOOOOOHHHOHOHOH"⟩⟩
  | 38 => ⟨35,3,⟨301731,4,"ODDIDDDIDIIDIRHOHHHHOHHHHHOHOHHHOHOOHOHOH"⟩,⟨325933,2,"DIIDIDDDDDDIIIDIIDIIDIIIRHHHOHHOHOOHOOHOOHOOOHOHHHOOOHOOHHHOHOHOHO"⟩⟩
  | 39 => ⟨38,3,⟨164319,4,"ODGOHHIDIIDIDIIIIDIIIIIIIIIII"⟩,⟨34484,4,"ODGOHHIDIIDIDIIIDDIIRHHOHHOHHHOOHOHOOOOHHHOHOHOH"⟩⟩
  | 40 => ⟨43,3,⟨71389,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨343160,2,"DIIDIDIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHOOHHHHOHHOHHOOHOHOHOHOH"⟩⟩
  | 41 => ⟨47,3,⟨26766,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨38867,2,"DDDDDIDIDIIIIRHHHHOOHOOOOOHHHHHOOHOHOHOHOHOH"⟩⟩
  | 42 => ⟨48,3,⟨513655,2,"DROOOHOHOHOHOHOHOHOH"⟩,⟨383820,2,"DROOOHOHOHOHOHOHOHOH"⟩⟩
  | 43 => ⟨50,3,⟨413218,4,"ODGOHHIDIIDIDIDDIIDIRHOHHHOOOHHHHOHOOHOHOHOHOHOH"⟩,⟨437420,4,"ODDDDIDDIIIIDDIRHOOOHOHHHHHOHHOHOOHOHOHOHOHOH"⟩⟩
  | 44 => ⟨54,3,⟨78756,4,"OODDDDIDIIDIIDIRHOHHHHHHHOHHHOHHHHOOHHOOHOH"⟩,⟨102958,2,"DIIIIIDDDIIDIDIDDIIRHHOHHHHOOOOOOOHHHHHOOHHHHHHOOHHOOHOH"⟩⟩
  | 45 => ⟨58,3,⟨521092,2,"DROOOHOHOHOHOHOHOHOH"⟩,⟨391257,2,"DROOOHOHOHOHOHOHOHOH"⟩⟩
  | 46 => ⟨59,3,⟨37957,2,"DIIIDIIDIIIIIIII"⟩,⟨439563,2,"DIIIDIDDIIIDDDIIDDIIIRHHHOOOOOOOOOOHOHHOHOHHHHHOOHOHOHOHOHOH"⟩⟩
  | 47 => ⟨63,3,⟨331549,4,"ODGOHHIDIIDIDIRHOHOOOHOHOHOHOHOHOHOH"⟩,⟨201714,4,"ODGOHHIDIIDIDIRHOHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 48 => ⟨66,3,⟨93701,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩,⟨495307,2,"ODDIRHOOOHOHOHOHOHOHOHOH"⟩⟩
  | 49 => ⟨79,3,⟨431706,4,"ODDDDIIDIIDIRHOHHHHHHOHHHOHHHHOOHHOOHOH"⟩,⟨480110,2,"DIIIDDDDDDIIIDIIDIIDIIIRHHHOHHOHOOHOOHOOHOOOOOOHOHOOOOHHHHOHHHOH"⟩⟩
  | _ => ⟨80,3,⟨491343,2,"DROOOHOHOHOHOHOHOHOH"⟩,⟨231673,2,"DROOOHOHOHOHOHOHOHOH"⟩⟩

def entireTernaryBands : List (ℕ×ℕ×ℕ) := List.ofFn fun i : Fin 51 =>
  ((cert i).phase,(entry (cert i).original).modulus,(entry (cert i).original).residue)
set_option maxHeartbeats 3000000 in
private theorem valid0 : (cert 0).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid1 : (cert 1).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid2 : (cert 2).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid3 : (cert 3).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid4 : (cert 4).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid5 : (cert 5).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid6 : (cert 6).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid7 : (cert 7).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid8 : (cert 8).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid9 : (cert 9).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid10 : (cert 10).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid11 : (cert 11).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid12 : (cert 12).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid13 : (cert 13).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid14 : (cert 14).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid15 : (cert 15).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid16 : (cert 16).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid17 : (cert 17).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid18 : (cert 18).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid19 : (cert 19).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid20 : (cert 20).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid21 : (cert 21).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid22 : (cert 22).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid23 : (cert 23).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid24 : (cert 24).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid25 : (cert 25).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid26 : (cert 26).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid27 : (cert 27).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid28 : (cert 28).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid29 : (cert 29).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid30 : (cert 30).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid31 : (cert 31).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid32 : (cert 32).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid33 : (cert 33).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid34 : (cert 34).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid35 : (cert 35).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid36 : (cert 36).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid37 : (cert 37).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid38 : (cert 38).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid39 : (cert 39).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid40 : (cert 40).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid41 : (cert 41).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid42 : (cert 42).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid43 : (cert 43).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid44 : (cert 44).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid45 : (cert 45).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid46 : (cert 46).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid47 : (cert 47).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid48 : (cert 48).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid49 : (cert 49).Valid := by decide +kernel
set_option maxHeartbeats 3000000 in
private theorem valid50 : (cert 50).Valid := by decide +kernel

private theorem checked (i : Fin 51) : (cert i).Valid := by
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50

/-- For every physical clock-thirteen parent of depth at least eighteen,
membership in the ternary table gives original-budget tripling agreement. -/
theorem entireTernaryAgreement {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B d δ M u v : ℕ} (depth : 18≤d) (base : B=2^d*u)
    (physical : 3^(d+δ)*u=1+2^13*v) (odd : Odd v)
    (row : (δ,M,B%M)∈entireTernaryBands) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp row
  have ph : (cert i).phase=δ := congrArg Prod.fst hi
  have md : (entry (cert i).original).modulus=M := congrArg (fun t : ℕ×ℕ×ℕ => t.2.1) hi
  have re : (entry (cert i).original).residue=B%M := congrArg (fun t : ℕ×ℕ×ℕ => t.2.2) hi
  exact wholeBand hp hw (checked i) depth base (by rwa [ph]) odd (by rw [md,re]) below

#print axioms entireTernaryAgreement
end CollatzConjecture.TriplingClockThirteenEntireTernaryBands
