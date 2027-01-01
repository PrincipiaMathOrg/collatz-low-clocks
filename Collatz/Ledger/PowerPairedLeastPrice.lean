import Collatz.Ledger.PowerPairedUnitPrices

/-!
# Excluding the least price at m = 15 mod 24

No Buy or join is used at the least price. For the translated
classes the only addition is the earlier interval of unit inputs.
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


theorem first_plus_four (i : Inv P) (f : First P m) (a : m%8=7)
    (g : 7< m) : P (m+4) := by
  have l:=unit_exclude i f
  rcases (show (m+4)%16=3 ∨ (m+4)%32=11 by omega) with b|b
  · exact (unit_three i b).mpr (f.earlier _ (by omega) (by omega))
  exact (unit_eleven i b).mpr (f.earlier _ (by omega) (by omega))

theorem first_plus_sixteen (i : Inv P) (f : First P m) (a : m%32=7)
    (g : 7< m) : P (m+16) := by
  exact (unit_twentyThree i (by omega)).mpr (f.earlier _ (by omega) (by omega))

theorem least_price_win (a : m%24=15) :
    Win d b x z m t ((m+3)/6) := by
  by_contra p
  have f:=PowerPairedStrict.room (by omega) p
  exact p ⟨m+4,.inr (by omega),first_plus_four f.inv f.first (by omega) (by omega)⟩

theorem next_price_win (a : m%96=39) :
    Win d b x z m t ((m+3)/6+2) := by
  by_contra p
  have f:=PowerPairedStrict.room (by omega) p
  exact p ⟨m+16,.inr (by omega),first_plus_sixteen f.inv f.first (by omega) (by omega)⟩

theorem prices_four (i : Inv P) (f : First P m) (e : Early P w)
    (a : m%8=7) (l : y≤edge m w) (v : y%32=(m+4)%32) : P y := by
  have h:=unit_exclude i f
  by_cases small : y< m
  · exact f.earlier _ (by omega) small
  by_contra p
  have c:=unit_prices i f e p (by omega) (by omega) l
  omega

theorem prices_sixteen (i : Inv P) (f : First P m) (e : Early P w)
    (a : m%32=7) (l : y≤edge m w) (v : y%32=(m+16)%32) : P y := by
  by_contra p
  have c:=unit_prices i f e p (by omega) (by omega) l
  omega

theorem prices_win (l : 3*w≤ m) (a : m%24=15)
    (c : w%16=(m+3)/6%16 ∨ (m%96=39 ∧ w%16=((m+3)/6+2)%16)) :
    Win d b x z m t w := by
  by_contra p
  have f:=PowerPairedStrict.room (by omega) p
  apply p
  refine ⟨6*w+1,.inr rfl,?_⟩
  have b : 6*w+1≤edge m w := by unfold edge;omega
  rcases c with v|⟨q,v⟩
  · exact prices_four f.inv f.first f.early (by omega) b (by omega)
  exact prices_sixteen f.inv f.first f.early (by omega) b (by omega)

theorem actual_unit (p : U s) : ¬s.P (6*s.w+1) :=
  p.bad (.inr (.inr ⟨s.w,.inl rfl,rfl⟩))

theorem actual_prices (p : U s) (a : s.m%24=15) (l : 3*s.w≤ s.m) :
    s.w%16≠(s.m+3)/6%16 ∧ (s.m%96=39 → s.w%16≠((s.m+3)/6+2)%16) := by
  have b : 6*s.w+1≤edge s.m s.w := by unfold edge;omega
  constructor
  · intro v
    exact actual_unit p (prices_four inv p.frame.first early (by omega) b (by omega))
  intro q v
  exact actual_unit p (prices_sixteen inv p.frame.first early (by omega) b (by omega))

theorem actual_least (p : U s) (a : s.m%24=15) :
    (s.m+3)/6 < s.w := by
  by_contra! c
  have h:=p.frame.first
  by_cases v : 6*s.w+1<s.m
  · exact actual_unit p (h.earlier _ (by omega) v)
  exact (actual_prices p a (by omega)).1 (by omega)

#print axioms first_plus_four
#print axioms first_plus_sixteen
#print axioms least_price_win
#print axioms next_price_win
#print axioms prices_four
#print axioms prices_sixteen
#print axioms prices_win
#print axioms actual_unit
#print axioms actual_prices
#print axioms actual_least
end CollatzConjecture.PowerPairedPropagation
