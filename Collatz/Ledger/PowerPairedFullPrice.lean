import Collatz.Ledger.PowerPairedLeastPrice

/-!
# A restriction on the least missing price with no upper bound on w

The half-input of the target is 3w. The odd run of 3w decides a
free comparison at any depth. The remaining short case uses the
unit interval and the m class at large prices.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse)
open PowerPairedHeight (Early Win Derive)
open PowerPairedUnit (edge one_mod)
open PowerAdjacentRules (Slot)
open PowerSixBand (First)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early)
open PowerBoundaryQuartet (halves)
open PowerSixShort (turn)
open PowerPairedSlide (half)
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {d b x z m w a h y u v n l r k : ℕ} {t : Slot → ℕ}

open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerPairedLists (Chosen)

theorem paid_three_exit (i : Inv P) (g : P (3*r)) (p : ¬P (6*r+1)) :
    ¬Exit (3*r+1) := by
  intro c
  have q:=c.free i
  rw [show 2*(3*r+1)-1=6*r+1 by omega,Nat.add_sub_cancel] at q
  exact p (q.mpr g)

theorem exit_prices (e : ¬Exit (3*r+1)) :
    r%8≠3 ∧ r%16≠9 ∧ r%32≠13 := by
  refine ⟨fun a => e ?_,fun a => e ?_,fun a => e ?_⟩
  · exact ⟨1,(3*r+1)/2,by norm_num;omega,by norm_num;omega⟩
  · exact ⟨2,(3*r+1)/4,by norm_num;omega,by norm_num;omega⟩
  exact ⟨3,(3*r+1)/8,by norm_num;omega,by norm_num;omega⟩

theorem chosen_exit (p : U s) (q : Chosen s.w s.u s.c s.e s.f r) :
    ¬Exit (3*r+1) ∧ r%8≠3 ∧ r%16≠9 ∧ r%32≠13 := by
  have q₀:=paid_three_exit (P:=s.P) inv (r:=r) (.last q)
    (p.bad (.inr (.inr ⟨r,q,rfl⟩)))
  exact ⟨q₀,exit_prices q₀⟩

theorem seven_price (i : Inv P) (f : First P m) (e : Early P w)
    (g : Missing P w) (a : w%16=7) :
    m%48=15 ∧ 32*m≤81*w+9 := by
  have h:=at_eleven i f e g.middle (by omega)
  unfold edge at h
  exact ⟨PowerPairedUnit.large_seed i f e g (by omega),by omega⟩

theorem translated_price (i : Inv P) (f : First P m) (e : Early P w)
    (g : Missing P w) (a : m%24=15) :
    w%16≠(m+3)/6%16 ∧ (m%96=39 → w%16≠((m+3)/6+2)%16) := by
  obtain ⟨b,c,_⟩:=exit_prices (paid_three_exit i g.last g.middle)
  have d:=unit_exclude i f
  constructor
  · intro q
    have :=(seven_price i f e g (by omega)).1
    omega
  omega

theorem translated_win (a : m%24=15)
    (c : w%16=(m+3)/6%16 ∨ (m%96=39 ∧ w%16=((m+3)/6+2)%16)) :
    Win d b x z m t w := by
  by_contra p
  have f:=PowerPairedStrict.room (by omega) p
  have g : Missing (Derive d b x z m t w) w :=
    ⟨by omega,.single,fun h => p ⟨_,.inr rfl,h⟩,.triple⟩
  have h:=translated_price f.inv f.first f.early g a
  rcases c with l|⟨l,r⟩
  · exact h.1 l
  exact h.2 l r

theorem actual_unlimited (p : U s) (a : s.m%24=15) :
    s.w%16≠(s.m+3)/6%16 ∧ (s.m%96=39 → s.w%16≠((s.m+3)/6+2)%16) :=
  translated_price inv p.frame.first early
    ⟨p.prices.odd,.start (.inl rfl),actual_unit p,.last (.inl rfl)⟩ a

theorem actual_floor (p : U s) (a : s.m%24=15) :
    (s.m+3)/6+2≤ s.w ∧ (s.m%96=39 → (s.m+3)/6+4≤ s.w) := by
  have o:=p.prices.odd
  have l:=actual_least p a
  have v:=actual_unlimited p a
  constructor
  · omega
  intro e
  have :=v.2 e
  omega

#print axioms paid_three_exit
#print axioms exit_prices
#print axioms chosen_exit
#print axioms seven_price
#print axioms translated_price
#print axioms translated_win
#print axioms actual_unlimited
#print axioms actual_floor
end CollatzConjecture.PowerPairedPropagation
