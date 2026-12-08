import Collatz.Community.Ledger.TriplingClockSevenRetainedEightBooks
import Collatz.Community.Ledger.TriplingClockSevenFourthIntervalBank
namespace CollatzConjecture.TriplingClockSevenRetainedEightOne
open TriplingAffineRoute TriplingAffinePriceBank TriplingAffinePairRoute
open TriplingClockSevenFourthPriceBank (rank rule prices extends_rank)
open TriplingClockEightOnePriceBank (caps attained charge budget)
open private routes books defaultRoute numbers coordinate from Collatz.Community.Ledger.TriplingClockEightOneThirdCover
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem row {P : ℕ→Prop} {V : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (pr : Prices rule V) {parent : ℕ}
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1))
    (k t j h f : ℕ) (kt : k=j+h*t) (room : f*(550+9216*k)≤V parent)
    (w : List ℕ) (ok : test f j h 0 w=true) :
    P (550+9216*k) ↔ P (9*(550+9216*k)-1) := by
  rcases w with _|⟨i,_|⟨m,ms⟩⟩
  · simp [test] at ok
  · have eq : value (f*(550+9216*j),f*9216*h) t=f*(550+9216*k) := by
      dsimp only [value];rw [kt];ring
    have hit:=sound hp pr below pay (routes[i]?.getD (.interval [] []))
      _ _ _ t (eq.le.trans room) ok
    dsimp only [value] at hit
    rw [show 550+9216*j+9216*h*t=550+9216*k by rw [kt];ring,
      show 4949+82944*j+82944*h*t=9*(550+9216*k)-1 by
        rw [kt];simp only [Nat.mul_add,Nat.mul_assoc];omega] at hit
    exact hit
  · simp [test] at ok

/-- Both labels at an affine clock-eight site agree whenever the selected
physical fee fits the original parent's budget. -/
theorem comparison_at {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (pr : Prices rule V) {parent : ℕ} (k : ℕ)
    (room : charge caps (550+9216*k,0)*(550+9216*k)≤V parent)
    (below : TriplingAgreementBelowWith V P parent)
    (pay : ∀ n,0<n → 38*n<V parent → (P n↔P 1)) :
    P (550+9216*k)↔P (9*(550+9216*k)-1) := by
  rcases attained caps (550+9216*k,0) with hd|⟨c,mem,hit,ef⟩
  · rw [hd] at room
    have eq : value (2750,46080) k=5*(550+9216*k) := by dsimp only [value];ring
    have h:=sound hp pr below pay _ _ _ _ k (eq.le.trans room) default_checked
    dsimp only [value] at h
    rwa [show 4949+82944*k=9*(550+9216*k)-1 by omega] at h
  · obtain ⟨i,ieq⟩:=List.mem_iff_get.mp mem
    subst c
    rw [ef] at room
    have ci:=coordinate _ k (numbers i) hit
    obtain ⟨j,h,t,w,eq,valid⟩:=TriplingDescentWords.covers_tree (book i) _ _
      (k/(caps.get i).stride) (checked i)
    exact row hp pr below pay k t j h _ (ci.trans eq) room w valid




private theorem coordinates {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1)
    (shape : 27*u=1+256*v) : ∃ k, 2*u=550+9216*k := by
  obtain ⟨n,hn⟩:=odd
  have uk : u=275+4608*(u/4608) := by omega
  exact ⟨u/4608,by omega⟩

/-- The cofactor table and the interval theorem apply at the original parent
on the entire depth-one progression. -/
theorem agreement {P : ℕ→Prop} {base : ℕ→ℕ}
    (hp : ∀ n,P n↔P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (odd : Odd v) (adm : (2*u)%9=1) (shape : 27*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockSevenFourthPriceBank.rank base) P (2*u)) :
    P (2*u)↔P (9*(2*u)-1) := by
  obtain ⟨k,bk⟩:=coordinates odd adm shape
  have room:=(budget base (n:=2*u) (by clear * -bk;omega)).trans (extends_rank base _)
  rw [bk] at room below ⊢
  exact comparison_at hp (TriplingClockSevenFourthPriceBank.prices hb) k room below
    (fun _ pos fee => TriplingClockSevenFourthIntervalBank.initial_interval hp (TriplingClockSevenFourthPriceBank.prices hb) below pos fee)

#print axioms agreement
end CollatzConjecture.TriplingClockSevenRetainedEightOne
