import Collatz.Ledger.PowerPairedStripeInner
import Collatz.Ledger.PowerPairedStripeOuter

/-!
# Two further missing middles on the remaining second-exponent branch

The first one is strictly between w and 3w/2. The next is at least
3w/2 but strictly below 3w. In particular no two of these three
indices differ by a factor 3^k. This eliminates the whole branch
at the indicated off-ray price in PowerPairedLists.joint_iff.
-/
namespace CollatzConjecture.PowerPairedStripe
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedHeight (Early)
open PowerPairedThird (Small Tree)
open PowerPairedLists (Cross Prices Off)
open PowerPairedTariff (Context)
open PowerAdjacentRules (Slot)
set_option maxHeartbeats 6400000
set_option maxRecDepth 72000

variable {P : ℕ → Prop} {m w n s k H D d b a y x z u c e f r j : ℕ}
  {t : Slot → ℕ}

theorem further {lo hi : ℕ} (proof : Solves lo hi 48 15 486 155)
    (g : Context P m n w) (rw₀ : w=486*j+155) (rn : n=48*j+15) (bad : ¬P n) :
    ∃ r, Within lo hi w r ∧ Missing P r := by
  subst n w
  by_contra no
  apply bad
  apply proof j P m g
  exact fun r pos h => no ⟨r,pos,h⟩

theorem separate (a : w<r) (b : r<3*w) : Off w r := by
  intro k e
  cases k with
  | zero => simp at e;omega
  | succ k =>
    have c := Nat.le_mul_of_pos_left (3*w) (show 0<(3:ℕ)^k by positivity)
    rw [pow_succ,Nat.mul_assoc] at e
    omega

theorem companions (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (q : (w+7)%243=162) : m<w ∧
    ∃ r s, Missing P r ∧ Missing P s ∧ w<r ∧ 2*r<3*w ∧ 3*w≤2*s ∧ s<3*w ∧
      Off w r ∧ Off w s ∧ Off r s := by
  have o:=g.odd
  let j:=(w+7)/486
  have a : w=486*j+155 := by unfold j; omega
  have b : w+1=3*(162*j+52) := by omega
  obtain ⟨_,_,v,c,t,_⟩:=PowerPairedTariff.remain i h l g b (k:=2) (D:=72*j+23)
    (by decide) (by norm_num;omega) (by norm_num;omega)
  have p:=t.bits
  have e : 3*v=48*j+15 := by omega
  have y : Small m w v := ⟨by omega,t.small,by omega⟩
  have z : Context P m (3*v) w := ⟨i,h,l,g,v,rfl,y⟩
  have u : m≤3*v := le_of_not_gt fun s => t.gap (h.earlier _ (by omega) s)
  obtain ⟨r,A,R⟩:=further inner z a e t.gap
  obtain ⟨s,B,S⟩:=further outer z a e t.gap
  unfold Within at A B
  exact ⟨by omega,r,s,R,S,by omega,by omega,by omega,by omega,
    separate (by omega) (by omega),separate (by omega) (by omega),separate (by omega) (by omega)⟩

theorem narrow (hi : 1 < m) (o : w%2=1) (q : (w+7)%81=0)
    (p : w < m ∨ w=u) (no : ¬Cross d b a y x z m t w u c e f) :
    w=u ∧ 2*c<3*w ∧ ∃ s, 3*w≤2*s ∧ s<3*w ∧ Off w s ∧
      Missing (Tree d b a x z m t w u c e f) s := by
  have eq : (w+7)%243=162 := by
    by_contra ne
    exact no (PowerPairedTariff.nine hi o q ne)
  have h:=PowerPairedThird.minfail hi no
  have g : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  obtain ⟨l,r,s,R,S,z₀,hr,hs,hs₁,G,K,_⟩:=
    companions PowerPairedThird.inv h PowerPairedThird.early g eq
  have eq₁ : w=u := by omega
  refine ⟨eq₁,?_,s,hs,hs₁,K,S⟩
  by_contra! big
  have gu : Off u r := eq₁ ▸ G
  exact R.middle (.join R.odd (.inr ⟨by omega,.inr ⟨gu,by omega⟩⟩) R.start R.last)

theorem cross (hi : 1 < m) (p : Prices m x t w u c e f)
    (q : (w+7)%81=0) (room : 3*w≤2*c) : Cross d b a y x z m t w u c e f := by
  by_contra no
  exact room.not_gt (narrow hi p.odd q p.order no).2.1

#print axioms companions
#print axioms narrow
#print axioms cross
end CollatzConjecture.PowerPairedStripe
