import Collatz.Community.Ledger.TriplingDepthSevenPriceBank
import Collatz.Community.Ledger.TriplingClockNinePairReduction

namespace CollatzConjecture.TriplingDepthSevenCover
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute TriplingDepthSevenPriceBank
open TriplingClockEightThirdPriceBank (Cap)
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private contains from Collatz.Community.Ledger.TriplingClockNineZeroPriceBank
open private avoids from Collatz.Ledger.TriplingIntervalRoute
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000

private def fund (l r : String) : Route := .interval (decode l) (decode r)
private def join (l r : String) : Route := .join (decode l) (decode r)
private def routes : Array Route := #[
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHIIDDIIIDIIDGOHHHOOHHHHI"),
  (fund "HHHHHHH" "IDDDDIRHORH"),
  (join "DIDIIGHOH" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIIDDI"),
  (join "DIDIIGHO" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIIDDID"),
  (join "DIDIIG" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIIDDIDID"),
  (join "DIDIIGHOH" "IDGOHHOHOOHOHHORDDDIIIIIIDDI"),
  (fund "HHHHHHH" "IDDDDIRHOOHHHHH"),
  (join "DIDIDGOHO" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIDDDD"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIGHODDIIIDDDIDIRHOHOHHOR"),
  (join "DIDIDGOH" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIDDDDI"),
  (join "DIDIDGO" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHOOOHODDIIIIIDDDDID"),
  (fund "HHHHHHH" "IDGOHHOHOOHOHHORDDDIIIIIDDDDIDIRHOR"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIDIDDGOOHHHOOOOHODDIIIRHHHIIIDR"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIDDDIIDIRHI"),
  (fund "HHHHHHH" "IDGOHHOHOOHOHHORDIDIIIIIIDR"),
  (join "DDDIIIDG" "IDGOHHOHOOHOHHOHHIDIDDDIIDIIDIDDIIDIDROOHODDI"),
  (fund "HHHHHHH" "IDDIDIDDIIIDROOOHHOOOOHOHOHOHOHOOHHHHI"),
  (join "DDDIIID" "IDGOHHOHOOHOHHHHIDDDDIIDIIDIDDIIDIDROOHODDIR"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIGHOOHOOHOHGIDDIDIIDIDIDIIIRHHHOHOHHH"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIIIIDIDIIDDGOOHOHHOROOHODDIRHOOOOOOHHIDIIIIII"),
  (fund "HHHHHHH" "IDGOHHIDIIGHOHOOOOHODDIIIRHHHIII"),
  (fund "HHHHHHH" "OOOOOOOHHIDIIIIIII"),
  (fund "HHHHHHH" "OOOOOOOHHHOHHHH"),
  (fund "HHHHHHH" "II")
]
private def books : Array TriplingDescentWords.Tree := #[
  (.two (.two (.two (.three (.leaf [0]) (.leaf [1]) (.leaf [1])) (.three (.leaf [1]) (.leaf [0]) (.leaf [1]))) (.two (.three (.leaf [1]) (.leaf [1]) (.leaf [2])) (.three (.leaf [2]) (.leaf [1]) (.leaf [1])))) (.two (.two (.three (.leaf [1]) (.leaf [2]) (.leaf [1])) (.three (.leaf [1]) (.leaf [1]) (.leaf [3]))) (.two (.three (.leaf [4]) (.leaf [1]) (.leaf [1])) (.three (.leaf [1]) (.leaf [5]) (.leaf [1]))))),
  (.leaf [6]),
  (.leaf [6]),
  (.two (.two (.two (.three (.leaf [7]) (.leaf [8]) (.leaf [9])) (.three (.leaf [9]) (.leaf [9]) (.leaf [8]))) (.three (.leaf [8]) (.leaf [10]) (.leaf [10]))) (.two (.two (.three (.leaf [9]) (.leaf [9]) (.leaf [8])) (.three (.leaf [8]) (.leaf [11]) (.leaf [11]))) (.two (.three (.leaf [10]) (.leaf [8]) (.leaf [10])) (.three (.leaf [7]) (.leaf [7]) (.leaf [8]))))),
  (.two (.three (.leaf [12]) (.leaf [12]) (.three (.leaf [13]) (.leaf [12]) (.three (.leaf [12]) (.leaf [13]) (.leaf [13])))) (.three (.three (.leaf [12]) (.three (.leaf [13]) (.leaf [13]) (.leaf [12])) (.leaf [13])) (.leaf [12]) (.leaf [12]))),
  (.leaf [6]),
  (.two (.two (.two (.three (.leaf [13]) (.leaf [13]) (.leaf [14])) (.three (.leaf [12]) (.leaf [13]) (.leaf [13]))) (.two (.leaf [15]) (.three (.leaf [13]) (.leaf [13]) (.leaf [16])))) (.two (.leaf [17]) (.two (.leaf [18]) (.three (.leaf [12]) (.leaf [13]) (.leaf [13]))))),
  (.leaf [19]),
  (.leaf [20]),
  (.leaf [21]),
  (.leaf [21]),
  (.leaf [21]),
  (.leaf [22]),
  (.leaf [21]),
  (.leaf [21]),
  (.leaf [21]),
  (.leaf [21]),
  (.leaf [21])
]
private def defaultBook : TriplingDescentWords.Tree := (.leaf [23])
private def test (fee j h _ : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [i] => accepts rule (routes[i]?.getD (.interval [] []))
      (fee*(384+512*j),fee*512*h) (384+512*j,512*h) (3455+4608*j,4608*h)
  | _ => false
private def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
private theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (test (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true := by
  exact (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (test (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i
private theorem default_checked : TriplingDescentWords.accepts (test 152) 0 defaultBook 0 1=true := by decide +kernel

private def Numbers (c : Cap) : Prop :=
  0<c.gate.2 ∧ (384+512*c.seed)%c.gate.2=c.gate.1%c.gate.2 ∧
    c.gate.2 / Nat.gcd c.gate.2 512=c.stride ∧ c.seed<c.stride
private instance (c : Cap) : Decidable (Numbers c) := by unfold Numbers;infer_instance
private theorem numbers (i : Fin caps.length) : Numbers (caps.get i) :=
  (show ∀ j : Fin caps.length, Numbers (caps.get j) from by decide +kernel) i

private theorem coordinate (c : Cap) (k : ℕ) (nc : Numbers c)
    (hit : contains c.gate (384+512*k,0)=true) : k=c.seed+c.stride*(k/c.stride) := by
  have hm:=(of_decide_eq_true hit).1
  have same : 384+512*k ≡ 384+512*c.seed [MOD c.gate.2] := hm.trans nc.2.1.symm
  have short := (Nat.ModEq.add_left_cancel' 384 same).cancel_left_div_gcd nc.1
  rw [nc.2.2.1] at short
  change k%c.stride=c.seed%c.stride at short
  rw [Nat.mod_eq_of_lt nc.2.2.2] at short
  rw [←short,Nat.mod_add_div]


private theorem row {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {parent : ℕ}
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1))
    (k t j h f : ℕ) (kt : k=j+h*t) (room : f*(384+512*k)≤V parent)
    (w : List ℕ) (ok : test f j h 0 w=true) :
    P (384+512*k) ↔ P (9*(384+512*k)-1) := by
  rcases w with _|⟨i,_|⟨m,ms⟩⟩
  · simp [test] at ok
  · have eq : value (f*(384+512*j),f*512*h) t=f*(384+512*k) := by
      dsimp only [value];rw [kt];ring
    have hit:=sound hp pr below pay (routes[i]?.getD (.interval [] []))
      _ _ _ t (eq.le.trans room) ok
    dsimp only [value] at hit
    rw [show 384+512*j+512*h*t=384+512*k by rw [kt];ring,
      show 3455+4608*j+4608*h*t=9*(384+512*k)-1 by
        rw [kt];simp only [Nat.mul_add,Nat.mul_assoc];omega] at hit
    exact hit
  · simp [test] at ok

/-- Both labels at a depth-seven site agree whenever the selected
physical fee fits the original parent's budget. -/
theorem comparison_at {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices rule V) {parent : ℕ} (k : ℕ)
    (room : charge caps (384+512*k,0)*(384+512*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    P (384+512*k)↔P (9*(384+512*k)-1) := by
  rcases attained caps (384+512*k,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    obtain ⟨j,h,t,w,eq,valid⟩ := TriplingDescentWords.covers_tree defaultBook _ _ k default_checked
    exact row hp pr below pay k t j h 152 (by simpa using eq) room w valid
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have ci:=coordinate _ k (numbers i) hit
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _
      (k/(caps.get i).stride) (checked i)
    exact row hp pr below pay k t j h _ (ci.trans eq) room w valid

#print axioms comparison_at
end CollatzConjecture.TriplingDepthSevenCover
