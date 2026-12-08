import Collatz.Community.Ledger.TriplingClockSevenFourthProfile
import Collatz.Community.Ledger.TriplingDepthSevenIntervalBank

/-! The two native tripling labels for the clock-seven profile `(2,4)`,
verified at the price rule covering all multiples of 128. -/
namespace CollatzConjecture.TriplingDepthSevenFourthProfile
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open TriplingClockSevenFourthPriceBank (caps charge attained)
open private coordinate numbers from Collatz.Community.Ledger.TriplingClockSevenSecondFourth
open private link from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000

namespace Paired
open private routes book defaultBook from Collatz.Community.Ledger.TriplingClockSevenSecondFourth
private def test (r : Rule) (fee j h _ : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [i] => accepts r (routes[i]?.getD (.interval [] []))
      (fee*(3268+9216*j),fee*9216*h) (3268+9216*j,9216*h) (29411+82944*j,82944*h)
  | _ => false

/-- Direct price checks for the two-arm routes, including the default cap. -/
def Checks (r : Rule) : Prop :=
  TriplingDescentWords.accepts (test r 4) 0 defaultBook 0 1=true ∧
  ∀ i : Fin caps.length, TriplingDescentWords.accepts (test r (caps.get i).fee) 0
      (book i) (caps.get i).seed (caps.get i).stride=true

private theorem row {r : Rule} {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices r V) {parent : ℕ}
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1))
    (k t j h f : ℕ) (kt : k=j+h*t) (room : f*(3268+9216*k)≤V parent)
    (w : List ℕ) (ok : test r f j h 0 w=true) :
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
theorem comparison_at {r : Rule} (checks : Checks r) {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices r V) {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    P (3268+9216*k)↔P (9*(3268+9216*k)-1) := by
  rcases attained caps (3268+9216*k,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    obtain ⟨j,h,t,w,eq,valid⟩ := TriplingDescentWords.covers_tree defaultBook _ _ k checks.1
    exact row hp pr below pay k t j h 4 (by simpa using eq) room w valid
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have ci:=coordinate _ k (numbers i) hit
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _
      (k/(caps.get i).stride) (checks.2 i)
    exact row hp pr below pay k t j h _ (ci.trans eq) room w valid

end Paired

namespace Funding
open private paths wallet upper book from Collatz.Community.Ledger.TriplingClockSevenTriplingReceiver
private def check (r : Rule) (fee j h _ : ℕ) : List ℕ → Bool
  | [i] => let v := paths[i]?.getD (true,[])
           accepts r (.interval v.2 []) (wallet j h) (if v.1 then wallet j h else upper j h) (1,0)
  | _ => decide (2≤fee)

/-- Direct price checks for the extra one-arm paths at caps of one. -/
def Checks (r : Rule) : Prop :=
  ∀ i : Fin caps.length, TriplingDescentWords.accepts (check r (caps.get i).fee) 0
      (book i) (caps.get i).seed (caps.get i).stride=true

private theorem low {r : Rule} {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices r V) {parent k j h t : ℕ} (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) (co : k=j+h*t)
    (cost : 3268+9216*k≤V parent) (comp : P (3268+9216*k) ↔ P (29411+82944*k))
    (w : List ℕ) (ok : check r 1 j h 0 w=true) : P (3268+9216*k)↔P 1 := by
  rcases w with _|⟨i,_|⟨m,ms⟩⟩
  · simp [check] at ok
  · let v:=paths[i]?.getD (true,[])
    change accepts r (.interval v.2 []) _ _ _ = true at ok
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
theorem paid_at {r : Rule} (paired : Paired.Checks r) (checks : Checks r) {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices r V) {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    (P (9*(17+48*k))↔P 1) ∧ (P (27*(17+48*k))↔P 1) := by
  have cap := Paired.comparison_at paired hp pr k room below pay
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
          (k/(caps.get i).stride) (checks i)
        rw [first] at valid
        exact low hp pr below pay (ci.trans eq) room cap w valid
  have left := link hp (3268,9216) (153,432) 7 1 (by decide) k
  have right := link hp (29411,82944) (459,1296) 8 2 (by decide) k
  dsimp only [value] at left right
  rw [show 9*(17+48*k)=153+432*k by ring,show 27*(17+48*k)=459+1296*k by ring]
  exact ⟨left.symm.trans paid,right.symm.trans (cap.symm.trans paid)⟩

end Funding

private theorem paired : Paired.Checks TriplingDepthSevenPriceBank.rule := by
  unfold Paired.Checks
  decide +kernel

private theorem funding : Funding.Checks TriplingDepthSevenPriceBank.rule := by
  unfold Funding.Checks
  decide +kernel

open private coordinates from Collatz.Community.Ledger.TriplingClockSevenFourthProfile
/-- The cofactor table and the interval theorem apply at the original parent
on the entire depth-two progression. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (4*u)%9=1) (shape : 81*u=1+128*v)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P (4*u)) :
    P (4*u)↔P (9*(4*u)-1) := by
  obtain ⟨k,bk⟩:=coordinates odd adm shape
  have room:=(TriplingClockSevenFourthPriceBank.budget base (n:=4*u) (by clear * -bk;omega)).trans
    (TriplingDepthSevenPriceBank.extends_rank base _)
  rw [bk] at room below ⊢
  exact Paired.comparison_at paired hp (TriplingDepthSevenPriceBank.prices hb) k room below
    (fun _ pos fee => TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below pos fee)

/-- An arbitrary parent can fund both native tripling labels using its own lower-rank hypothesis. -/
theorem receiver {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {parent : ℕ} (k : ℕ)
    (room : charge caps (3268+9216*k,0)*(3268+9216*k)≤TriplingDepthSevenPriceBank.rank base parent)
    (below : TriplingAgreementBelowWith (TriplingDepthSevenPriceBank.rank base) P parent) :
    (P (9*(17+48*k))↔P 1) ∧ (P (27*(17+48*k))↔P 1) :=
  Funding.paid_at paired funding hp (TriplingDepthSevenPriceBank.prices hb) k room below
    (fun _ pos fee => TriplingDepthSevenIntervalBank.initial_interval hp (TriplingDepthSevenPriceBank.prices hb) below pos fee)

#print axioms agreement
#print axioms receiver
end CollatzConjecture.TriplingDepthSevenFourthProfile
