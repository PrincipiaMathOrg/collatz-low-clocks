import Collatz.Ledger.PowerPairedTariff1
import Collatz.Ledger.PowerPairedTariff3
import Collatz.Ledger.PowerPairedTariff9
import Collatz.Ledger.PowerPairedTariff8
import Collatz.Ledger.PowerPairedTariff32
import Collatz.Ledger.PowerPairedTariff64

/-!
# Only the coefficient 8 in the second extraction remains

The affine certificates consume all of k=1 and three of the four
exponent-two rates. These deductions take place at the literal prices
of the same predicate, with no arithmetic mask as a hypothesis.
-/
namespace CollatzConjecture.PowerPairedTariff
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedHeight (Early)
open PowerPairedThird (Small Leftover Phases Rate Tree Contract)
open PowerPairedLists (Cross)
open PowerAdjacentRules (Slot)
set_option maxHeartbeats 6500000
set_option maxRecDepth 72000

variable {P : ℕ → Prop} {m w n s k H D d b a y x z u c e f : ℕ}
  {t : Slot → ℕ}

theorem use_row {A B C F : ℕ} (h : Solves A B C F) (j : ℕ)
    (q : n=A*j+B) (p : w=C*j+F) (g : Context P m n w) : P n := by
  subst n w
  exact h j P m g

theorem base (g : Context P m n w) (q : w=9*n+2) (p : n%8≠5) : P n := by
  obtain ⟨s,r,h⟩:=g.small
  have o:=h.odd
  rcases (show n%24=3 ∨ n%24=9 ∨ n%24=15 by omega) with a|a|a
  · exact use_row row3 (n/24) (by omega) (by omega) g
  · exact use_row row9 (n/24) (by omega) (by omega) g
  exact use_row row1 (n/24) (by omega) (by omega) g

theorem second (g : Context P m n w)
    (q : 4*(w+7)=81*(n+1) ∨ 16*(w+7)=243*(n+1) ∨ 32*(w+7)=729*(n+1)) : P n := by
  obtain ⟨s,r,h⟩:=g.small
  have o:=h.odd
  have j:=g.gap.odd
  rcases q with q|q|q
  · exact use_row row8 (n/24) (by omega) (by omega) g
  · exact use_row row32 (n/96) (by omega) (by omega) g
  exact use_row row64 (n/192) (by omega) (by omega) g

theorem reduce (g : Context P m (3*s) w) (q : w+1=3*H) (p : Leftover k H m w s)
    (no : ¬P (3*s)) : k=2 ∧ Phases H ∧ 8*(w+7)=81*(3*s+1) ∧ s%8=5 := by
  obtain ⟨h,_,⟨c,r,i⟩|⟨c,r,i,o⟩⟩:=p
  · exact (no (base g (by omega) (by omega))).elim
  refine ⟨c,r,?_,o⟩
  by_contra ne
  apply no
  apply second g
  unfold Rate at i
  omega

theorem remain (i : Inv P) (h : First P m) (l : Early P w) (g : Missing P w)
    (q : w+1=3*H) (p : 0<k) (b : 4*H=3^k*D+1) (j : (2^k*D)%3=2) :
    k=2 ∧ Phases H ∧ ∃ s, 8*(w+7)=81*(3*s+1) ∧ PowerPairedThird.Debtor P m s ∧
      ¬PowerPairedThird.Call (fun r => r<w) s := by
  obtain ⟨s,r,z,v⟩:=PowerPairedThird.smaller i h l g q p b j
  obtain ⟨a,t,c,o⟩:=reduce ⟨i,h,l,g,s,rfl,r.1⟩ q r z
  exact ⟨a,t,s,c,PowerPairedThird.debtor i h l r.1.small (by omega) o z,v⟩

theorem tree (hi : 1 < m) (o : w%2=1) (q : w+1=3*H) (p : 0<k)
    (b₀ : 4*H=3^k*D+1) (j : (2^k*D)%3=2)
    (buy : k=2 → Phases H → ∀ s, 8*(w+7)=81*(3*s+1) → s%8=5 → Small m w s → m ≤ 3*s →
      Contract m w u c x z t s ∨ Tree d b a x z m t w u c e f (3*s)) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have h:=PowerPairedThird.minfail hi no
  have l : Early (Tree d b a x z m t w u c e f) w := PowerPairedThird.early
  have g : Missing (Tree d b a x z m t w u c e f) w :=
    ⟨o,.start (.inl rfl),fun n => no ⟨_,.inr (.inr ⟨w,.inl rfl,rfl⟩),n⟩,.last (.inl rfl)⟩
  have i:=PowerPairedThird.inv (d:=d) (b:=b) (a:=a) (x:=x) (z:=z)
    (m:=m) (t:=t) (w:=w) (u:=u) (c:=c) (e:=e) (f:=f)
  obtain ⟨a₀,t₀,s,r,d₀,_⟩:=remain i h l g q p b₀ j
  have o₀:=d₀.bits
  have l₀ : Small m w s := ⟨by omega,d₀.small,by omega⟩
  have y₀ : m ≤ 3*s := le_of_not_gt fun p => d₀.gap (h.earlier _ (by omega) p)
  exact d₀.gap ((buy a₀ t₀ s r o₀ l₀ y₀).elim (PowerPairedThird.purchase h l₀) id)

theorem exponent_one (hi : 1 < m) (o : w%2=1) (q : w%27=2) :
    Cross d b a y x z m t w u c e f := by
  apply tree hi o (H:=(w+1)/3) (by omega) (k:=1) (by decide) (D:=(4*((w+1)/3)-1)/3)
    (by norm_num;omega) (by norm_num;omega)
  intro bad
  omega

theorem nine (hi : 1 < m) (o : w%2=1) (q : (w+7)%81=0)
    (r : (w+7)%243≠162) : Cross d b a y x z m t w u c e f := by
  apply tree hi o (H:=(w+1)/3) (by omega) (k:=2) (by decide) (D:=(4*((w+1)/3)-1)/9)
    (by norm_num;omega) (by norm_num;omega)
  intro _ _ s c
  omega

#print axioms use_row
#print axioms base
#print axioms second
#print axioms reduce
#print axioms remain
#print axioms tree
#print axioms exponent_one
#print axioms nine
end CollatzConjecture.PowerPairedTariff
