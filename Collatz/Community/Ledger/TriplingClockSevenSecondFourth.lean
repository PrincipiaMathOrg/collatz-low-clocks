import Collatz.Community.Ledger.TriplingClockSevenFourthPriceBank
import Collatz.Community.Ledger.TriplingClockNinePairReduction

namespace CollatzConjecture.TriplingClockSevenSecondFourth
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute TriplingClockSevenFourthPriceBank
open TriplingClockEightThirdPriceBank (Cap)
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private contains from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
open private avoids from Collatz.Ledger.TriplingIntervalRoute
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000

private def fund (l r : String) : Route := .interval (decode l) (decode r)
private def join (l r : String) : Route := .join (decode l) (decode r)
private def routes : Array Route := #[
  (join "HHOHOHHHODDIIDIDIIDDD" "OOHHHHHHHODDIIIGIDDDDIIIR"),
  (fund "HHOHOHHHOOODDDGOOOHHIDIIIIDIDIRHOHOOOOOOOOHODDIIIIIIIIDGOHHOHOOHOHHHHHHIDDDIDDIIDIIDIRH" "OOHHHHHHHOOHOOOHHHODDIDDIDDDIIDDIIIIDROOOHODDIIRHHOHH"),
  (fund "HHOHOHHHOOOOOOHOOOHHHHODDDDIDDDDDIDIIIIIDROOOHODDIIRHHOHOHOHH" "OOHHHHHHHOOHOOOHHHOOOHODDIIRH"),
  (fund "HHOHOHHHOOOOOOHOOOHHHHH" "OOHHHHHHHOOHOOOHHHOODDDDIDDDIIIRHHHIR"),
  (fund "HHOHOHHHOOOOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHI" "OOHHHHHHHOOHOOOHHHOODDDDIDDDIIIRHHHIR"),
  (fund "HHOHOHHHODDIDDIDGOHOOOOHHHOHOHHHOOHHIDDDIDIIDDDDIDIIRHHOOHOOHOHHHOHH" "OOHHHHHHHOOHOOOHHHOODDDDIDDDIIIRHHHIR"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOOOHOOOHHIDIDDDDIDDIIIRHHHR"),
  (fund "HHODDIIGHOHHOHHIGHOOOHHHOOHHOHHHHH" "OOHHHHHHHOOHOOOHOOOHHIDIDDDDIDDIIIRHHHR"),
  (fund "HHODDIIGHOHHOHHIGHOOOHHHOOHHOHHHHI" "OOHHHHHHHOOHOOOHOOOHHIDIDDDDIDDIIIRHHHR"),
  (fund "HHOHOHHHODDIDDIDGOHOOOOHHHOHOHHOOOHHIDIIDDIIDDDDIDIIRHHOOHOOHOHHOR" "OOHHHHHHHOOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"),
  (fund "HHOHOHHHOOOOOOHOHOOHODDIRHI" "OOHHHHHHHOOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"),
  (join "HHODD" "OOHHHHHHHODDIIDDIDDIDROO"),
  (fund "HHOHOHHHOOOOOOHOHOOHHHODDDDDDIDIDDIIDIRHOHHHOOOHHOOHHH" "OOHHHHHHHOOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"),
  (fund "HHOHOHHHOOOOOOHOHOOHHHH" "OOHHHHHHIDGOHOHOHOOOHHHHHHR"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHHOOOHHI" "OOHHHHHHHOOHOHHHOOOHHOH"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHHOOOHHOH"),
  (fund "HHOHOHHHOOODDDGOOOHHHHHOHHOOHHIDIDDIDDIIIIDIIDIRH" "OOHHHHHHHOOHOHHHOOOHHI"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHHOOOHHH"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHHOOOHHH" "OOHHHHHHHOOHOHHHOOOHHH"),
  (join "HHOHOHHHODDIDDIDGOHOOOOHHHOHHOHOHOHHHHIDDIDDIDDDIDIDIDIRH" "OOHHHHHHI"),
  (join "HHOHOHHHOOOOOHODDIIIIIDGOHHOHOHOOHODDIRHOOOHHIDIIIDD" "OOHHHHHHHOOHOH"),
  (join "HHOHOHHH" "OOHHHHHHHODDIIIGIDDDDIIIRHHHOOHOHOOHHI"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOOOHHHHH"),
  (fund "HHODDIIGHOHHOHHOOHHOHOOOHHHHH" "OOHHHHHHHOOHOOOHHHHH"),
  (fund "HHOHOHHHOOODDDGOOOHHIDIIIIDIDIRHOHOOOOOOOOHODDIIIIIIIIDGOHHOHOOHOHHHHOHHIDIDDIDDIIDIIDIRH" "OOHHHHHHHOOHOOOHHHHH"),
  (fund "HHOHOHHHOOODDDGOOOHHIDIIIIDIDIRHOHOOOOOOOOHODDIIIIIIIIDGOHHOHOOHOHHHHOOHHIDIIDDIDDIIDIIDIRH" "OOHHHHHHHOOHOOOHHHHOHH"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOOOHHHHI"),
  (fund "HHODDIIGHOHHOHHOOHHOHOOOHHHHI" "OOHHHHHHHOOHOOOHHHHI"),
  (fund "HHOHOHHHODDIDDIDGOHOOOOHHHOHOHHHOHHHODDDDDDIDIDIDIIDIIIDIDIIRHHOOHHHH" "OOHHHHHHHOOHOOOHHHHI"),
  (fund "HHOHOHHHODDIDDIDGOHOOOOHHHOHOHHHOHHHHII" "OOHHHHHHHOOHOOOHHHHI"),
  (join "HHOHO" "OOHHHHHHHODDIIIDIDDDIRHOOHOHOOHHIDDD"),
  (fund "HHOHOHHHOODDDGOOOHHOHOHHORDDDIIIIDIIDIRH" "OOHHHHHHHOOHOHHHOH"),
  (fund "HHOHOHGOOHOOOHOOHHHOHHHHIDDIIGHOHHHHI" "OOHHHHHHHOOHOHHHOH"),
  (fund "HHOHOHHHOOOOOHOOOHOOHHHHI" "OOHHHHHHHOOHOHHHOH"),
  (fund "HHOHOHHHOODDDGOOOHHOHOHHORHHHH" "OOHHHHHHHOOHOHHHOH"),
  (fund "HHOHOHHHOOODDDGOOOHHIDIIIIDIDIRHOHOOOOOOOHOOHHHHHHII" "OOHHHHHHHOOHOHHHOH"),
  (fund "HHOHOHHHODDDDDDIDDDIIIRHHHIIDIII" "OOHHHHHHHODDIIIGIDDIDIIIRHHHI"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHHOOOOHHIDII"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHHOOOOHHIDII" "OOHHHHHHHOOHOHHHOOOOHHIDII"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHHOOOOHHH" "OOHHHHHHHOOHOHHHOOOOHHH"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHHOOOOHHH"),
  (join "HHOHOHHHOOODDDGOOOHH" "OOHHHHHHHOOHOHHHOOOOHODDIIIIDGOHHOHHIDDDIDDD"),
  (fund "HHOHOHHHOOODDDGOOOHHHHHOHHHHIII" "OOHHHHHHIDGOHOHOHOHHHOHHHHI"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHOR"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHOR" "OOHHHHHHHOOHOHHOR"),
  (fund "HHOHOHHHOOOOOHOHOOOOOOOHODDIIIIIIRH" "OOHHHHHHHOOHOHHOR"),
  (fund "HHOHOHHHOODDDGOOOHHOHOOHHOHHHHHHII" "OOHHHHHHHOOHOHHOR"),
  (fund "HHOHOHHHOOOOOHOHOOOOOOHODDIIIIIRH" "OOHHHHHHHOOHOHHOR"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHOOHHOOOHHH"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHOR" "OOHHHHHHHOOHOHHOOHHOOOHHH"),
  (fund "HHOHOHHHOOOOOHOHGHOOHHHOHHODDDDIDIIIRH" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHGHOOHHHOHHH" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHGHOOHHHOHODDIDDIDIDDIIRHHOHH" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHOOOOHHHHI" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHGHOOHHHHODDDDIDIDDIIRHHOHH" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHGHOOHHHHHH" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHOR" "OOHHHHHHHOOHOHHOOHHOHH"),
  (fund "HHOHOHHHOOOOOHOHOOOOOHODDIIIIRH" "OOHHHHHHHOOHOHHOR"),
  (fund "HHOHOHHHOOOOOHOHODDIDGOHOOOHHHHORHODDDDIDIDDIRHORH" "OOHHHHHHHOOHOHHOOHHOOHH"),
  (fund "HHODDIIGHOHHOHHOOHHOHOHHOR" "OOHHHHHHHOOHOHHOOHHOOHH"),
  (fund "HHOHOHHHODDIIGHOHHHHR" "OOHHHHHHHOOHOHHOOHHOOHH"),
  (fund "HHOHOHHHOOOOOHOHOOOOOHHHHH" "OOHHHHHHHOOHOHHOOHHOOHH"),
  (fund "HHOHOHHHOOOOOHOHOOOOOHHHGIDDIDIDDIRHORH" "OOHHHHHHHOOHOHHOOHHOOHH"),
  (fund "HHOHOHHHODDIIDIDIR" "OOHHHHHHHODDIIIDIDDDIRHOR"),
  (fund "HHOHOHHH" "OOHHHHHHHOHODDDDDDIDIRHOROOHHI"),
  (fund "HHOHOHHH" "OOHHHHHHHOHHI"),
  (fund "HHOHOHHH" "OOHHHHHHHODDIIIGIDDDDIIIRHHHR"),
  (fund "HHOHOHHH" "OOHHHHHHHODDIIIGIDDDDIIIRHHHII"),
  (fund "HHOHOHHH" "OOHHHHHHIDGIDDIDIIIDIIRHHOOOOOHHHOOHHI"),
  (fund "HHOHOHHH" "OOHHHHHHHODDIIIDIDDDIRHOOHOHOOHHI"),
  (fund "HHOHOHHH" "OOHHHHHHHOHOOHHH"),
  (fund "HHOHOHHH" "OOHHHHHHHODDIIIDIDDDIRHOR"),
  (fund "HHOHOHHH" "OOHHHHHHIDDIDIDIDDDDDIIDDIIIRHHHIIDDIDROOHH"),
  (fund "HHOHOHH" "OOHHHHHHHOHODDDDDDIDIRHOROOHH"),
  (fund "HHOHOHH" "OOHHHHHHHOHH"),
  (fund "HHOHOHH" "OOHHHHHHIDDIDIDDDIIGHOHHOHHHOOHHHHH"),
  (fund "HHOHOHH" "OOHHHHHHHOOOHHIDDDDGIDDIDIIDIDIIRHHOOHHHOHH"),
  (fund "HHOHOHH" "OOHHHHHHHOOOHODDIIDDDDIDIRHOROOHH"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIDIDIDROOHODDIR"),
  (fund "HHOHOHH" "OOHHHHHHIDDIDIDDDIIGHOHHOHHHOOHHHGOHHIDIIDIDIIDDDDDDIIDIRHOHHHOHHH"),
  (fund "HHOHOHH" "OOHHHHHHHOOOOOHHOOHHHH"),
  (fund "HHOHOHH" "OOHHHHHHHOOOOOHHOOHHHODDIDDIDIDROOHOHHH"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIGHOOOHHOHOHOOHHHHI"),
  (fund "HHOHOHH" "OOHHHHHHHOOOOOHHOOHODDIIIDDDDIDDIDIRHOHOHOHOHHHH"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIDDIDDIDROOHHHOHH"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIGIDDDDIIIRHHHI"),
  (fund "HHOHOHH" "IDDIDIIRHHOOHOHHOR"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIDIDDDIIIIIIR"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIGIDDIDIIIDDIRHOOOHOOHHHOHH"),
  (fund "HHOHOHH" "OOHHHHHHHOHODDDDDDIDIRHOHOHHH"),
  (fund "HHOHOHH" "OOHHHHHHIDDIDIDIDDGOOHHHHOROOHHHHI"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIGIDDIDIIRHHOOHOH"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIDDDDDDDIDIRHOHOHHHOHOHH"),
  (fund "HHOHOHH" "OOHHHHHHIDDIDIDIDDGOOHHHHOHOHHORHI"),
  (fund "HHOHOHH" "OOHHHHHHHODDIIIDIDIDIIDDGOOHOHHOHHHHHOHHI"),
  (fund "HHOHOHH" "OOHHHHHHHOOHODDIDDDDIDIRHOR"),
  (fund "HHOHOHH" "OOHHHHHHHOOHH")
]
private def books : Array TriplingDescentWords.Tree := #[
  (.leaf [0]),
  (.two (.leaf [1]) (.two (.two (.two (.leaf [2]) (.leaf [3])) (.leaf [4])) (.leaf [5]))),
  (.two (.two (.two (.three (.leaf [6]) (.leaf [6]) (.leaf [7])) (.three (.leaf [8]) (.leaf [6]) (.leaf [6]))) (.leaf [9])) (.two (.leaf [10]) (.two (.three (.leaf [11]) (.leaf [11]) (.leaf [12])) (.two (.leaf [13]) (.leaf [14]))))),
  (.two (.two (.two (.three (.leaf [15]) (.leaf [16]) (.leaf [16])) (.leaf [17])) (.two (.three (.leaf [18]) (.leaf [18]) (.leaf [19])) (.leaf [20]))) (.leaf [21])),
  (.leaf [22]),
  (.two (.two (.two (.three (.leaf [23]) (.leaf [23]) (.leaf [24])) (.three (.leaf [24]) (.leaf [23]) (.leaf [23]))) (.leaf [25])) (.two (.two (.leaf [26]) (.three (.leaf [27]) (.leaf [28]) (.leaf [27]))) (.two (.leaf [29]) (.leaf [30])))),
  (.leaf [31]),
  (.two (.leaf [32]) (.two (.two (.two (.leaf [33]) (.leaf [34])) (.leaf [35])) (.leaf [36]))),
  (.leaf [37]),
  (.two (.two (.two (.three (.leaf [38]) (.leaf [38]) (.leaf [39])) (.three (.leaf [40]) (.leaf [41]) (.leaf [41]))) (.leaf [42])) (.leaf [43])),
  (.two (.two (.two (.three (.leaf [44]) (.leaf [44]) (.leaf [45])) (.leaf [46])) (.two (.leaf [47]) (.three (.leaf [44]) (.leaf [44]) (.leaf [45])))) (.two (.leaf [48]) (.two (.three (.leaf [49]) (.leaf [49]) (.leaf [50])) (.three (.leaf [45]) (.leaf [44]) (.leaf [44]))))),
  (.two (.two (.two (.two (.leaf [51]) (.leaf [52])) (.leaf [53])) (.leaf [54])) (.two (.leaf [55]) (.two (.leaf [56]) (.three (.leaf [57]) (.leaf [58]) (.leaf [57]))))),
  (.two (.leaf [59]) (.two (.two (.leaf [60]) (.three (.leaf [61]) (.leaf [62]) (.leaf [62]))) (.two (.three (.leaf [62]) (.leaf [61]) (.leaf [62])) (.two (.leaf [63]) (.leaf [64]))))),
  (.leaf [37]),
  (.leaf [37]),
  (.leaf [65]),
  (.two (.two (.leaf [66]) (.leaf [67])) (.two (.three (.three (.leaf [68]) (.leaf [69]) (.leaf [70])) (.leaf [69]) (.leaf [69])) (.three (.leaf [69]) (.three (.leaf [70]) (.leaf [68]) (.leaf [69])) (.leaf [69])))),
  (.leaf [71]),
  (.leaf [72]),
  (.leaf [73]),
  (.leaf [73]),
  (.leaf [74]),
  (.two (.two (.leaf [75]) (.leaf [76])) (.two (.leaf [77]) (.two (.two (.leaf [78]) (.leaf [79])) (.three (.leaf [80]) (.leaf [80]) (.leaf [81]))))),
  (.two (.two (.two (.leaf [82]) (.leaf [83])) (.leaf [84])) (.leaf [85])),
  (.leaf [86]),
  (.leaf [87]),
  (.leaf [88]),
  (.leaf [89]),
  (.leaf [88]),
  (.leaf [90])
]
private def defaultBook : TriplingDescentWords.Tree := (.two (.two (.leaf [76]) (.leaf [91])) (.three (.three (.leaf [92]) (.three (.leaf [93]) (.leaf [92]) (.three (.leaf [93]) (.leaf [94]) (.leaf [93]))) (.leaf [92])) (.leaf [92]) (.two (.three (.three (.leaf [95]) (.leaf [95]) (.leaf [96])) (.leaf [95]) (.leaf [95])) (.two (.leaf [97]) (.leaf [98])))))
private def test (fee j h _ : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [i] => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(3268+9216*j),fee*9216*h) (3268+9216*j,9216*h) (29411+82944*j,82944*h)
  | _ => false
private def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
private theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (test (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true := by
  exact (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (test (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i
private theorem default_checked : TriplingDescentWords.accepts (test 4) 0 defaultBook 0 1=true := by decide +kernel

private def Numbers (c : Cap) : Prop :=
  0<c.gate.2 ∧ (3268+9216*c.seed)%c.gate.2=c.gate.1%c.gate.2 ∧
    c.gate.2 / Nat.gcd c.gate.2 9216=c.stride ∧ c.seed<c.stride
private instance (c : Cap) : Decidable (Numbers c) := by unfold Numbers;infer_instance
private theorem numbers (i : Fin caps.length) : Numbers (caps.get i) :=
  (show ∀ j : Fin caps.length, Numbers (caps.get j) from by decide +kernel) i

private theorem coordinate (c : Cap) (k : ℕ) (nc : Numbers c)
    (hit : contains c.gate (3268+9216*k,0)=true) : k=c.seed+c.stride*(k/c.stride) := by
  have hm:=(of_decide_eq_true hit).1
  have same : 3268+9216*k ≡ 3268+9216*c.seed [MOD c.gate.2] := hm.trans nc.2.1.symm
  have short := (Nat.ModEq.add_left_cancel' 3268 same).cancel_left_div_gcd nc.1
  rw [nc.2.2.1] at short
  change k%c.stride=c.seed%c.stride at short
  rw [Nat.mod_eq_of_lt nc.2.2.2] at short
  rw [←short,Nat.mod_add_div]


private theorem row {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {parent : ℕ}
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1))
    (k t j h f : ℕ) (kt : k=j+h*t) (room : f*(3268+9216*k)≤V parent)
    (w : List ℕ) (ok : test f j h 0 w=true) :
    P (3268+9216*k) ↔ P (9*(3268+9216*k)-1) := by
  rcases w with _|⟨i,_|⟨m,ms⟩⟩
  · simp [test] at ok
  · have eq : value (f*(3268+9216*j),f*9216*h) t=f*(3268+9216*k) := by
      dsimp only [value];rw [kt];ring
    have hit:=sound hp pr below pay (routes[i]?.getD (.interval [] []))
      _ _ _ t (eq.le.trans room) ok
    dsimp only [value] at hit
    rw [show 3268+9216*j+9216*h*t=3268+9216*k by rw [kt];ring,
      show 29411+82944*j+82944*h*t=9*(3268+9216*k)-1 by
        rw [kt];simp only [Nat.mul_add,Nat.mul_assoc];omega] at hit
    exact hit
  · simp [test] at ok

/-- Both labels at an affine clock-seven site agree whenever the selected
physical fee fits the original parent's budget. -/
theorem comparison_at {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices rule V) {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    P (3268+9216*k)↔P (9*(3268+9216*k)-1) := by
  rcases attained caps (3268+9216*k,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    obtain ⟨j,h,t,w,eq,valid⟩ := TriplingDescentWords.covers_tree defaultBook _ _ k default_checked
    exact row hp pr below pay k t j h 4 (by simpa using eq) room w valid
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have ci:=coordinate _ k (numbers i) hit
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _
      (k/(caps.get i).stride) (checked i)
    exact row hp pr below pay k t j h _ (ci.trans eq) room w valid

#print axioms comparison_at
end CollatzConjecture.TriplingClockSevenSecondFourth
