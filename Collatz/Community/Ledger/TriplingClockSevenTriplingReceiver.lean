import Collatz.Community.Ledger.TriplingClockSevenSecondFourth
import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/-! Two consecutive tripling labels can be funded from the same parent on the
progression `17+48*k`. The capped wallet in the statement belongs to that parent. -/
namespace CollatzConjecture.TriplingClockSevenTriplingReceiver
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute TriplingClockSevenFourthPriceBank
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private coordinate numbers from Collatz.Community.Ledger.TriplingClockSevenSecondFourth
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000
private def paths : Array (Bool × List ℕ) := #[
  (true,decode "HHOHOHHHOOODDDDDDIIDIDIRHOROOOHHIDDDDDIDIRHOHOHH"),
  (false,decode "OOHHHHHHHOHODDIDDIDIDIIIDIIDIRHOHH"),
  (true,decode "HHOHOHHHOOHH"),
  (false,decode "OOHHHHHHHOOHOOOHHHODDIDDIDDDIIDDIIIIDROOOHODDIIRHHOHH"),
  (false,decode "OOHHHHHHHOOHOOOHODDIIDDDDIDIIRHHOOHOOHOHHOR"),
  (false,decode "OOHHHHHHHOOHOHHHODDIDDIIDIIDDGOOHOHHHHHOHHHHH"),
  (true,decode "HHOHOHHHOOODDDDDDIIDIDIRHOROODDDDIDIDROOHOHHORH"),
  (true,decode "HHOHOHHHOOHODDIIDGOHHIDIIDIDIRHOHOOOHOOHHI"),
  (true,decode "HHOHOHHHODDIIGHOHHHOHHI"),
  (false,decode "OOHHHHHHHOOHOOOHHHHI"),
  (true,decode "HHOHOHHHODDIIDIDIDDDDIDIDDIRHOOOOOHOOHOHHOHOHHHHII"),
  (false,decode "OOHHHHHHHOOHOHHHOH"),
  (true,decode "HHOHOHHHODDDDDDIDDDIIIRHHHIIDIII"),
  (false,decode "OOHHHHHHHOOHOHHHODDIDDIIDIIDDGOOHOHHHHHOHHHHI"),
  (false,decode "OOHHHHHHHOOHOHHOR"),
  (false,decode "OOHHHHHHHOOHOHHOOHHOHH"),
  (true,decode "HHOHOHHHODDIIDIDIR")
]
private def books : Array TriplingDescentWords.Tree := #[
  (.two (.leaf [0]) (.two (.leaf [1]) (.leaf [2]))),
  (.leaf [3]),
  (.leaf [4]),
  (.leaf [5]),
  (.two (.leaf [6]) (.two (.two (.leaf [7]) (.leaf [8])) (.leaf [2]))),
  (.leaf [9]),
  (.two (.leaf [10]) (.two (.two (.leaf [8]) (.leaf [7])) (.leaf [2]))),
  (.leaf [11]),
  (.leaf [12]),
  (.leaf [13]),
  (.leaf [14]),
  (.leaf [15]),
  (.leaf [14]),
  (.leaf [12]),
  (.leaf [12]),
  (.leaf [16]),
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf [],
  .leaf []
]
private def wallet (j h : ℕ) : Form := (3268+9216*j,9216*h)
private def upper (j h : ℕ) : Form := (29411+82944*j,82944*h)
private def check (fee j h _ : ℕ) : List ℕ → Bool
  | [i] => let v := paths[i]?.getD (true,[])
           accepts rule (.interval v.2 []) (wallet j h) (if v.1 then wallet j h else upper j h) (1,0)
  | _ => decide (2≤fee)
private def book (i : Fin caps.length) := books[i.val]?.getD (.leaf [])
private theorem checked (i : Fin caps.length) :
    TriplingDescentWords.accepts (check (caps.get i).fee) 0 (book i) (caps.get i).seed (caps.get i).stride=true :=
  (show ∀ j : Fin caps.length, TriplingDescentWords.accepts (check (caps.get j).fee) 0
    (book j) (caps.get j).seed (caps.get j).stride=true from by decide +kernel) i

private theorem low {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices rule V) {parent k j h t : ℕ} (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) (co : k=j+h*t)
    (cost : 3268+9216*k≤V parent) (comp : P (3268+9216*k) ↔ P (29411+82944*k))
    (w : List ℕ) (ok : check 1 j h 0 w=true) : P (3268+9216*k)↔P 1 := by
  rcases w with _|⟨i,_|⟨m,ms⟩⟩
  · simp [check] at ok
  · let v:=paths[i]?.getD (true,[])
    change accepts rule (.interval v.2 []) _ _ _ = true at ok
    have walletEq : value (wallet j h) t=3268+9216*k := by dsimp only [value,wallet];rw [co];ring
    have upperEq : value (upper j h) t=29411+82944*k := by dsimp only [value,upper];rw [co];ring
    have labels := sound hp pr below pay _ _ _ _ t (walletEq.le.trans cost) ok
    have one : value (1,0) t=1 := by simp [value]
    rw [one] at labels
    change (P (value (if v.1=true then wallet j h else upper j h) t) ↔ P 1) at labels
    by_cases left : v.1=true
    · simpa only [left,ite_true,walletEq] using labels
    · exact comp.trans (by simpa only [ite_eq_right left,upperEq] using labels)
  · simp [check] at ok

/-- Both native tripling labels are interval-funded at any original parent
whose price covers the selected cost of `192*(17+48*k)+4`. -/
theorem paid_at {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices rule V) {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    (P (9*(17+48*k))↔P 1) ∧ (P (27*(17+48*k))↔P 1) := by
  have cap := TriplingClockSevenSecondFourth.comparison_at hp pr k room below pay
  rw [show 9*(3268+9216*k)-1=29411+82944*k by omega] at cap
  have high (fee : ℕ) (two : 2≤fee) (bound : fee*(3268+9216*k)≤V parent) :
      P (3268+9216*k)↔P 1 := by
    have twice := (Nat.mul_le_mul_right (3268+9216*k) two).trans bound
    have h := link hp (3268,9216) (115,324) 8 0 (by decide) k
    apply h.trans
    exact pay _ (by dsimp [value];omega) (by dsimp [value];omega)
  have paid : P (3268+9216*k)↔P 1 := by
    rcases attained caps (3268+9216*k,0) with hd|⟨c,mem,hit,ef⟩
    · rw [hd] at room
      exact high _ (by decide) room
    · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
      subst c
      rw [ef] at room
      have positive := (show ∀ j : Fin caps.length, 0<(caps.get j).fee from by decide +kernel) i
      by_cases two : 2≤(caps.get i).fee
      · exact high _ two room
      · have first : (caps.get i).fee=1 := by omega
        rw [first,one_mul] at room
        have ci := coordinate _ k (numbers i) hit
        obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _
          (k/(caps.get i).stride) (checked i)
        rw [first] at valid
        exact low hp pr below pay (ci.trans eq) room cap w valid
  have left := link hp (3268,9216) (153,432) 7 1 (by decide) k
  have right := link hp (29411,82944) (459,1296) 8 2 (by decide) k
  dsimp only [value] at left right
  rw [show 9*(17+48*k)=153+432*k by ring,show 27*(17+48*k)=459+1296*k by ring]
  exact ⟨left.symm.trans paid,right.symm.trans (cap.symm.trans paid)⟩

#print axioms paid_at
end CollatzConjecture.TriplingClockSevenTriplingReceiver
