import Collatz.Community.Ledger.TriplingClockEightThirdIntervalBank
import Collatz.Community.Ledger.TriplingClockNinePairReduction
import Collatz.Community.Ledger.TriplingLowerFirstHeightOneSandwich
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/-! Complete comparison on the odd third-exponent clock-eight progression.
Both ordinary starting points and all gate prices use the same parent. -/
namespace CollatzConjecture.TriplingClockEightZeroThird
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute TriplingClockEightThirdPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
open private contains from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private def fund (l r : String) : Route := .interval (decode l) (decode r)
private def join (l r : String) : Route := .join (decode l) (decode r)
private def defaultRoute : Route := (.split ((.split ((.split (fund "OOHHOOHODDIIIDGOHHIDIIGHOHOOHHHHHHII" "HOHHHHHH") ((.split ((.split (fund "OOHHOOHODDIIIDGOHHOOHHOHHHHI" "HOHHHHHH") ((.split (fund "OOHHOOHOOOOHHHODDDDDDDDIIRHHOHOHHH" "HOHHHHHH") (fund "OOHHOOHOOOOHHHH" "HOHHHHHH"))))) ((.split ((.split ((.split (fund "OOHHOOHOOOOHODDIIIIDGOHHOHHHHHHI" "HOHHHHHH") ((.split ((.split (join "OOHHOOHODDIIIDGOHHOOHHOHHOHOHHODDDDDDIIIDIIDROOOOOOHODDII" "HOHHHHHHODDDGOOO") (fund "OOHHOOHODDIIIDGOHHOOHHOHHOHOHHH" "HOHHHHHH"))) ((.split (fund "OOHHOOHOOOOHOOHHHH" "HOHHHHHH") (fund "OOHHOOHOOOOHOOHHHODDIDDIDDDDDIIRHHOHOHHOOOHHH" "HOHHHHHH"))))))) (fund "OOHHOOHODDIIIDGOHHOOHHOHHOHHIDDDDDIRHOOHH" "HOHHHHHH"))) ((.split ((.split ((.split (fund "OOHHOOHOOOOHOHHODDDDIDRDIDIDROOHODDIRH" "HOHHHHHH") ((.split (fund "OOHHOOHOOOOHOHHODDDDIDRDIDIDROOHODDIRH" "HOHHHHHH") (join "OOHHOOHOOOOHOHHOHHIDIDIDIDDDIDIDGOHOHHHH" "HOHHHHHHDDIDGOHOOOOHHHHOHHIDIDDD"))))) (fund "OOHHOOHODDIIIDGOHHOOHHOHHOOHHIDIDDDDIRHOOHH" "HOHHHHHH"))) ((.split ((.split (fund "OOHHOOHOOOOHOHOHODDIDDIDRDIDIDROOHODDIRH" "HOHHHHHH") ((.split (join "OOHHOOHOOOOHOHOHGIDDDD" "HOHHHHHHODDDGOOOOO") (fund "OOHHOOHOOOOHOHOHHH" "HOHHHHHH"))))) ((.split (join "OOHHOOHOOOOHODDIIIIDGOHHOHHHOHHODDDD" "HOHHHHHHODDDGOOOOOHH") (fund "OOHHOOHODDIIIDGOHHOOHHOHHOOOHHIDIR" "HOHHHHHH"))))))))))))) ((.split ((.split ((.split (fund "OOHHOOHOOOHOHHI" "HOHHHHHH") (join "OOHHOOHOOOHOHODDIDDIDID" "HOHHHHHHOHODDIIDGOHHIDIIDIDDGOOHH"))) ((.split ((.split (join "OOHHOOHOOOHOOHODDIIDDIDIDDDIIRHHOHOOHODDIRH" "HOHHHHHHOHODDII") ((.split ((.split ((.split (join "OOHHOOHOOOHOOHHHODDDDDDDDIRHORHORDID" "HOHHHHHHO") (join "OOHHOOHOOOHODDIIIDGOHHOOHHHHOHODDIIIDDDID" "HOHHHHHHODDDGOOOOHHIDIIIIIGHOO"))) (fund "OOHHOOHOOOHOOHHHH" "HOHHHHHH"))) (fund "OOHHOOHODDIIIDGOHHIDIIGHOHOOHHHHOOHHHHI" "HOHHHHHH"))))) ((.split ((.split (join "OOHHOOHOOOHOOOHHIDDDDDIDIIDROO" "HOHHHHHHODDDGOOOOHHIDIII") (join "OOHHOOHOOOHOOOHODDIIIDDIDIDDDIIRHHOHOOHOHHORDI" "HOHHHHHHOH"))) ((.split ((.split (join "OOHHOOHOOOHOOOOHHIDIDDDDIDIIDROOOOOHODDIIII" "HOHHHHHHODDDG") (join "OOHHOOHOOOHOOOOHODDIIIIDDIDIDDDIIRHHOHOOHOHHORDIDI" "HOHHHHHH"))) (fund "OOHHOOHOOOHODDIIIDGOHHIDIIGHOHOOHHHHHHIII" "HOHHHHHH"))))))))) ((.split (fund "OOHHOOHOOOHHH" "HOHHHHHH") (join "OOHHOOHOOOHHODDDDIDIDDDIIRHHOHOOH" "HOHHHHHHOHODDIIDGOHHI"))))))) ((.split (fund "OOHHOOHOOHHI" "HOHHHHHH") ((.split ((.split (join "OOHHOOHOOHOHODDIDGIDD" "HOHHHHHHOOOHODDIIIIDGOHHIDIIGIDGOHO") (fund "OOHHOOHOOHOHH" "HOHHHHHH"))) ((.split ((.split ((.split (join "OOHHOOHOOHODDIIDGOHHHHHODDIDDIIDROOOOHODD" "HOHHHHHHODDDGOOO") ((.split (join "OOHHOOHODDIIIDGOHHIDIIGHOHOOHHHOHHOOHHIDIID" "HOHHHHHHDDIDGOHOOOHHHODDIDDIDIDROOHODDIRHOOHHO") (join "OOHHOOHOOHODDIIDGOHHHHHODDIDDIIDROOOOHODDIIIRH" "HOHHHHHHODD"))))) (join "OOHHOOHOOHODDIIDGOHHHHHODDIDDIIDR" "HOHHHHHHODDDGOOOHHIDIIII"))) ((.split (fund "OOHHOOHODDIIIDGOHHIDIIGHOHOOHHHOHHHHI" "HOHHHHHH") ((.split ((.split (fund "OOHHOOHODDIIIDGOHHOOHHHOOHHHHI" "HOHHHHHH") ((.split ((.split (join "OOHHOOHOOHOOOHHHOODDD" "HOHHHHHHOODDDGOOOHHHOH") (join "OOHHOOHODDIIIDGOHHOOHHHOOHHHOHODDIDD" "HOHHHHHHODDDGOOOHHIDIIIIGHOOHHOHO"))) (fund "OOHHOOHOOHOOOHHHH" "HOHHHHHH"))))) (join "OOHHOOHOOHOOOHODDIIIDGIDDIDIRHOHOHOOO" "HOHHHHHHOOOOHHIDDDDGOOOOHHIDII"))))))))))))
private def routes : Array Route := #[
  (.interval (decode "OOHHOOHOOIIDIIDDIIDDDIRHOOHOOOHOHHORH") (decode "HOHHHHHHOIIGIDDDDIIRHHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIGIDDDDIIRHHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDIDGOHOHHOHHIDDDIDDIDROOHHHOHOHODDIDDIDIIRHHOOHOHOH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDDGOOHHHHOHHIDDDIDDDDIIIRHHHOOHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDDGOOHHHHOHHOHHIDDDDDIDDIDIIIDIIRHHOOOOOHHHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDDGOOHHHHOHHIDDDIDDDDIIIRHHHR")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDDGOOHHHHOHHIDDDIDDDDIIIRHHHOOHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOIIDIDIDIDDGOOHHHHOHHIDDDIDDDDIIIRHHHOOHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHHIDIDDIDDDIDDDDIIIRHHHII")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHODDIIRH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHODDIIRH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHHIDIDDIDDDIDDDDIIIRHHHII")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHHIDIDDDDIDDDDIIRHHOHOHOHOHH")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHHHOHH") (decode "HOHHHHHHOOHODDIIRH")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDROOHODDIRHOR") (decode "HOHHHHHHOIIDDDIDDDDIRHOOHHHOHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOHHI") (decode "HOHHHHHHOIIDDDIDGOHOOHHOHHHHOOHOHHHHH")),
  (.interval (decode "OOHHOOHOOHOOHHHGOHHHHHHII") (decode "HOHHHHHHOOOOOHHIDIIDDDDDDIIDIRHOHHHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHGOHHHHHHII") (decode "HOHHHHHHOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHOHHI")),
  (.interval (decode "OOHHOOHOOHOOHHHGOHHHHHHII") (decode "HOHHHHHHOOOOOHHIDIIDDDDDDIIDIRHOHHHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOOOHHIDIIIDDDIDIIDIIIIIII") (decode "HOHHHHHHOOOOOHHIDIIDDDDDDIIDIRHOHHHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOOOHHIDIIIDDDIDIIDIIIIIII") (decode "HOHHHHHHOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHHHHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOOOHHIDIIIDDDIDIIDIIIIIII") (decode "HOHHHHHHOOOOOHHIDIIDDDDDDIIDIRHOHHHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOHHI") (decode "HOHHHHHHOOOOOHHIDIIIIDGOHHOHHOHHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOHHI") (decode "HOHHHHHHOOOOOHHIDIIDDDDDDIIDIRHOHHHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHHHOHHI") (decode "HOHHHHHHOOOOOHHIDIIIIDGOHHOHHOHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHGHOOHHHHHHIIDDIDIDDIIIDIIDIIIIIII") (decode "HOHHHHHHOOOOOOHHIDIIIIIDGOHHOHOHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHGHOOHHHHHHIIDDIDIDDIIIDIIDIIIIIII") (decode "HOHHHHHHOOOOOOHHIDIIIIIDGOHHOHOHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHGHOOHHHHHHIIDDIDIDDIIIDIIDIIIIIII") (decode "HOHHHHHHOIIDIDDDIDGOHOOHHHOHHOOHHHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHOOOOHHIDIDDDDIDIIIIDIDROOHOOHOOHHHHHHI") (decode "HOHHHHHHOIIDIDDDIDGOHOOHHHOHHOOHHHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHOOOOHHIDIDDDDIDIIIIDIDROOHODDIRHORH") (decode "HOHHHHHHOOOOOOHHIDIIIIIDGOHHOHOHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOHOOOOHHIDIDDDDIDIIIIDIDROOHODDIRHORH") (decode "HOHHHHHHOOOOOOHHIDIIIIIDGOHHOHOHHHH")),
  (.interval (decode "OOHHOOHOOHOOHOOHOHHORDIDIIIII") (decode "HOHHHHHHOIIDDDIDGOHOOHHOHHHHHHIII")),
  (.interval (decode "OOHHOOHOOHOOHOOHOHHHOHOHODDIDDDDIRHOOHHIDIIDIIIII") (decode "HOHHHHHHOIIDDDIDGOHOOHHOHHHHHHIII")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHOOHODDIDDDDIDIIDDIRHOOOHHHOHHHH")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHOOHHI")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHODDIIR")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHODDIIR")),
  (.interval (decode "OOHHOOHOOOOHHIDIIDGOHHHOHHHHIIDDDDDDDIDIRHOHOHHHOH") (decode "HOHHHHHHOHH")),
  (.interval (decode "OOHHOOHOOOOHHHHHODDIDDIIDDDIRHOR") (decode "HOHHHHHHOHH")),
  (.interval (decode "OOHHOOHOOOOHHIDIIDDDDIIDIRHOHHH") (decode "HOHHHHHHOHH")),
  (.interval (decode "OOHHOOHOOOOHHIDIIDDDDIIDIRHOHHH") (decode "HOHHHHHHOHH")),
  (.interval (decode "OOHHOOHOOIIDIIIDDGOOHOOHOHHHHOOHHIDIIDDIIDDDIDROOHHOHHOHHH") (decode "HOHHHHHHOHH")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDROOHODDIRHI") (decode "HOHHHHHHOIIDIDIDDDIIDGOHHHHOHHHOHHI")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHOOHOHH")),
  (.interval (decode "OOHHOOHOOHOOHHOHHOOHHIDII") (decode "HOHHHHHHOIIDDDIDGOHOOHHOHHHHOHOHHI")),
  (.interval (decode "OOHHOOHOOHOOHHOHHOHHH") (decode "HOHHHHHHOIIDDDIDGOHOOHHOHHHHOHOHHH")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHOOHOHH")),
  (.interval (decode "OOHHOOHOOHHHHH") (decode "HOHHHHHHOOHOOHOHH")),
  (.interval (decode "OOHHOOHOOIIDDDDDDDIIDIDIIRHHOOHHHOOOHODDIIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIODDIDDIDROOHHHOHHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDDIIIIGHOOHHHHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOHHOHODDIIDGOHHIDIIDIDROOHODDIRHOR") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOHHIDDDDDIIDIRHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDDIIIDIIGHOHOOHHHHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDDIDIDDDIDIIDROOOOOHODDIIIIRHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDDIIIIGHOOHHHHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIODDDDIDDDIIDIRHOHHHOHOOOHODDIIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIDDIIIDGOHHOOHHHHHHR") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDDDIIIIDIIDIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDDDIIIIDIDDIIIIGHOOHHHHHHII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDIDIDROOHODDIRHI") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIODDDDIDDDIIDIRHOHHHOHOOOHODDIIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDIDIDROOHODDIRHI") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDDIDDDIDDIIIDIIIRHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDIDIDROOHODDIRHI") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDDDIIIIIIIIDDDIDGOHOOHHOHHHHHHHOH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIOODDDDIDIDIRHOHOOHHHHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIODDIDDDDIIIRHHHII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIIDDIDDDIDIIDIRHOHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIDDIIIDGOHHOOHHIDIDDIDDDIDIIIRHHHIII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDROOHODDIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDROOHODDIRH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIDDIIIDGOHHIDIIDIDIRHOHOOOHOHHI") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDGOOHOOHOHHHOHHHODDIIDIDDIIIDDIIIGHOOOHHOHHHHHHII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOODDDDIDIDIDDDIIIIRHHHHOHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDDDDIDDDDIIIRHHHIII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIDDIIIDGOHHOOHHIDIDDIDDDDDIIIIRHHHIIII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDGIDDDDIIIRHHHIII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDDDDDDDIIDIDIRHORDIDIR") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDDDDDDDIIDIDIRHOROOOHHOOHOHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIDDIIDIDIDIIIIIII") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOHODDIIDGOHHIDIDDIDDIDIIRHHOOHOHOHHHH") (decode "HOHHHHHHOI")),
  (.interval (decode "OOHHOOHOOIIDIIIDDGIDDIDIIIDIIIIIRH") (decode "HOHHHHHHOI"))
]
private def books : Array TriplingDescentWords.Tree := #[
  (.three (.leaf [0]) (.leaf [1]) (.leaf [2])),
  (.three (.three (.leaf [3]) (.leaf [4]) (.leaf [5])) (.leaf [6]) (.leaf [7])),
  (.three (.two (.leaf [8]) (.leaf [9])) (.two (.leaf [10]) (.leaf [11])) (.two (.leaf [12]) (.leaf [13]))),
  (.leaf [14]),
  (.leaf [15]),
  (.three (.leaf [16]) (.leaf [17]) (.leaf [18])),
  (.three (.leaf [19]) (.leaf [20]) (.leaf [21])),
  (.three (.leaf [22]) (.leaf [23]) (.leaf [24])),
  (.three (.leaf [25]) (.leaf [26]) (.leaf [27])),
  (.three (.leaf [28]) (.leaf [29]) (.leaf [30])),
  (.leaf [31]),
  (.leaf [32]),
  (.three (.two (.leaf [33]) (.leaf [34])) (.leaf [35]) (.leaf [36])),
  (.leaf [37]),
  (.three (.leaf [38]) (.leaf [39]) (.leaf [40])),
  (.leaf [41]),
  (.leaf [42]),
  (.leaf [43]),
  (.leaf [44]),
  (.leaf [45]),
  (.leaf [46]),
  (.leaf [47]),
  (.leaf [48]),
  (.leaf [49]),
  (.leaf [50]),
  (.leaf [51]),
  (.three (.leaf [52]) (.leaf [53]) (.leaf [54])),
  (.leaf [55]),
  (.leaf [56]),
  (.leaf [57]),
  (.leaf [58]),
  (.leaf [59]),
  (.leaf [60]),
  (.leaf [61]),
  (.leaf [62]),
  (.leaf [63]),
  (.leaf [64]),
  (.leaf [65]),
  (.leaf [66]),
  (.leaf [67]),
  (.leaf [68]),
  (.leaf [69]),
  (.leaf [70]),
  (.leaf [71]),
  (.leaf [72]),
  (.leaf [73]),
  (.leaf [74]),
  (.leaf [75]),
  (.leaf [76]),
  (.leaf [77]),
  (.leaf [78]),
  (.leaf [79]),
  (.leaf [80]),
  (.leaf []),
  (.leaf [81]),
  (.leaf [82]),
  (.leaf [83]),
  (.leaf [84])
]
private def test (fee j h _ : ℕ) : List ℕ → Bool
  | [] => decide (fee=9 ∧ j=26 ∧ h=27)
  | i::_ => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(2323+4608*j),fee*4608*h) (2323+4608*j,4608*h) (20906+41472*j,41472*h)
private def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
private theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (test (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true := by
  exact (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (test (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i
private theorem default_checked :
    accepts rule defaultRoute (25553,50688) (2323,4608) (20906,41472)=true := by decide +kernel

private def Numbers (c : Cap) : Prop :=
  0<c.gate.2 ∧ (2323+4608*c.seed)%c.gate.2=c.gate.1%c.gate.2 ∧
    c.gate.2 / Nat.gcd c.gate.2 4608=c.stride ∧ c.seed<c.stride
private instance (c : Cap) : Decidable (Numbers c) := by unfold Numbers;infer_instance
private theorem numbers (i : Fin caps.length) : Numbers (caps.get i) :=
  (show ∀ j : Fin caps.length, Numbers (caps.get j) from by decide +kernel) i

private theorem coordinate (c : Cap) (k : ℕ) (nc : Numbers c)
    (hit : contains c.gate (2323+4608*k,0)=true) : k=c.seed+c.stride*(k/c.stride) := by
  have hm:=(of_decide_eq_true hit).1
  have same : 2323+4608*k ≡ 2323+4608*c.seed [MOD c.gate.2] := hm.trans nc.2.1.symm
  have short := (Nat.ModEq.add_left_cancel' 2323 same).cancel_left_div_gcd nc.1
  rw [nc.2.2.1] at short
  change k%c.stride=c.seed%c.stride at short
  rw [Nat.mod_eq_of_lt nc.2.2.2] at short
  rw [←short,Nat.mod_add_div]

private theorem flanks {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {B : ℕ} (i : ℕ)
    (bi : B=122131+124416*i) (room : 9*B≤V B)
    (below : TriplingAgreementBelowWith V P B)
    (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1)) : P B↔P (9*B-1) := by
  let a:=19322+19683*i
  let v:=12881+13122*i
  have money : value (1099179,1119744) i≤V B := by
    apply le_trans _ room
    dsimp only [value];rw [bi];omega
  have leftcheck : accepts rule (fund "DDDDIIDIRHOHHHOHH" "") (1099179,1119744)
      (57965,59049) (1,0)=true := by decide +kernel
  have rightcheck : accepts rule (join "IIDGOH" "ODDDDIDIDIIDDGOOHOHHOHHOHOD") (1099179,1119744)
      (521693,531441) (12881,13122)=true := by decide +kernel
  have lo:=sound hp pr below interval _ _ _ _ i money leftcheck
  have hi:=sound hp pr below interval _ _ _ _ i money rightcheck
  dsimp only [value,Nat.zero_mul,Nat.add_zero] at lo hi
  have vf : P v↔P 1 := interval v (by dsimp [v];omega)
    ((show 38*v<9*B by dsimp [v];rw [bi];omega).trans_le room)
  have labLo : P (3*a-1)↔P 1 := by rw [show 3*a-1=57965+59049*i by dsimp [a];omega];simpa using lo
  have labHi : P (27*a-1)↔P 1 := by rw [show 27*a-1=521693+531441*i by dsimp [a];omega];exact hi.trans vf
  have center : P (9*a-1)↔P 1 := by
    rcases TriplingLowerFirstHeightOneSandwich.neighbors hp (z:=3*a) (by dsimp [a];omega) with h|h
    · rw [show 3*(3*a)=9*a by ring] at h;exact h.symm.trans labLo
    · rw [show 9*(3*a)=27*a by ring,show 3*(3*a)=9*a by ring] at h;exact h.symm.trans labHi
  have lb:=link hp (122131,124416) (173897,177147) 9 0 (by decide) i
  have rb:=link hp (1099178,1119744) (12881,13122) 8 0 (by decide) i
  dsimp only [value] at lb rb
  rw [show 9*a-1=173897+177147*i by dsimp [a];omega] at center
  rw [bi,show 9*(122131+124416*i)-1=1099178+1119744*i by omega]
  exact (lb.trans center).trans ((rb.trans vf).symm)
private theorem row {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (interval : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (k t j h f : ℕ) (bk : B=2323+4608*k) (kt : k=j+h*t) (room : f*B≤V B)
    (word : List ℕ) (ok : test f j h 0 word=true) : P B↔P (9*B-1) := by
  cases word with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩:=of_decide_eq_true ok
    apply flanks hp pr t _ room below interval
    rw [bk,kt];ring
  | cons w ws =>
    have eq : value (f*(2323+4608*j),f*4608*h) t=f*B := by dsimp only [value];rw [bk,kt];ring
    have p:=sound hp pr below interval (routes[w]?.getD (.interval [] [])) _ _ _ t (eq.le.trans room) ok
    dsimp only [value] at p
    have small : 2323+4608*j+4608*h*t=B := by rw [bk,kt];ring
    have top : 20906+41472*j+41472*h*t=9*B-1 := by
      rw [←small];simp only [Nat.mul_add,Nat.mul_assoc];omega
    rwa [small,top] at p

/-- Every odd third-exponent clock-eight parent uses its own comparison budget. -/
theorem agreement_with_interval {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) {B v : ℕ}
    (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockEightThirdPriceBank.rank base) P B)
    (interval : ∀ n,0<n → 38*n<TriplingClockEightThirdPriceBank.rank base B → (P n↔P 1)) : P B↔P (9*B-1) := by
  let k:=B/4608
  obtain ⟨z,hz⟩:=odd
  have bk : B=2323+4608*k := by dsimp [k];clear * -adm shape hz;omega
  have mark : B%4608=2323 := by clear * -bk;omega
  have room := budget base mark
  have pr:=TriplingClockEightThirdPriceBank.prices hb
  rcases attained caps (B,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    have eq : value (25553,50688) k=11*B := by dsimp only [value];rw [bk];ring
    have h:=sound hp pr below interval _ _ _ _ k (eq.le.trans room) default_checked
    dsimp only [value] at h
    rw [←bk,show 20906+41472*k=9*B-1 by clear * -bk;omega] at h
    exact h
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have hit' : contains (caps.get i).gate (2323+4608*k,0)=true := by rw [←bk];exact hit
    have ci:=coordinate _ k (numbers i) hit'
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _ (k/(caps.get i).stride) (checked i)
    exact row hp pr below interval k t j h _ bk (ci.trans eq) room w valid
/-- Full depth-zero, third-exponent clock-eight agreement at the capped rank. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base) {B v : ℕ}
    (odd : Odd v) (adm : B%9=1) (shape : 27*B=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockEightThirdPriceBank.rank base) P B) :
    P B↔P (9*B-1) :=
  agreement_with_interval hp hb odd adm shape below
    (fun _ pos cost => TriplingClockEightThirdIntervalBank.initial_interval hp
      (TriplingClockEightThirdPriceBank.prices hb) below pos cost)

end CollatzConjecture.TriplingClockEightZeroThird
#print axioms CollatzConjecture.TriplingClockEightZeroThird.agreement_with_interval
#print axioms CollatzConjecture.TriplingClockEightZeroThird.agreement
