import Collatz.Community.Ledger.WeightedCentreTerminalMenuNow

namespace CollatzConjecture.WeightedCentreRawCashCompilerNow
open Function
open OriginalDirectSixRowsNow (C X row)
open UniversalIntegerRelay (W)
open WeightedCentreNegativeTerminalNow (Eupper contact_cash upper_cash price_order)
set_option maxHeartbeats 6000000

/-- Contract for an arbitrary adaptive terminal routine. The two parameters
are separate: the exponent charged to the intermediate root and the
extra donor clock. This is also satisfied by the checked one-odd menu. -/
def Terminal (r : Bool) (L H : ℕ) : Prop :=
  ∀ x J b : ℕ, 1<x → x%2=1 → 0<J → shortcutStep^[J] x=b →
    ∃ z k : ℕ, k≤J+H ∧ 0<C r z ∧ C r z%576=row r ∧
      C r z%9=1 ∧ W (C r z)=81000*C r z ∧
      shortcutStep^[k] (C r z)=b ∧ x≤X r z ∧ X r z<2^L*x ∧
      x≤2*C r z ∧ C r z<2^(Eupper r+L)*x

theorem one_odd_terminal (r : Bool) :
    Terminal r (WeightedCentreTerminalMenuNow.cap r)
      (5+WeightedCentreTerminalMenuNow.cap r) := by
  intro x J b hx ho hj hit
  obtain ⟨z,k,hk,hp,hr,hu,hw,ht,hlo,hhi,hcl,hcu⟩ :=
    WeightedCentreTerminalMenuNow.attach r x J b hx ho hj hit
  exact ⟨z,k,by omega,hp,hr,hu,hw,ht,hlo,hhi,hcl,hcu⟩

/-- The common raw quotient cancels from the nesting inequality.
No lower bound on its valuation beyond the two exact balances is used. -/
theorem centred_order (L x y b c NL NU DL DU Z : ℕ)
    (hnl : 0<NL) (hnu : 0<NU) (hb : b<x)
    (hl : NL*(x+b)=DL*Z) (hu : NU*(y+c)=DU*Z)
    (ratio : 2^(L+1)*DU*NL≤DL*NU) :
    2^L*y<x := by
  have hmul : (NL*NU)*(2^(L+1)*(y+c))≤(NL*NU)*(x+b) := calc
    _ = (2^(L+1)*(NU*(y+c)))*NL := by ring
    _ = (2^(L+1)*DU*NL)*Z := by rw [hu];ring
    _ ≤ (DL*NU)*Z := Nat.mul_le_mul_right Z ratio
    _ = NU*(DL*Z) := by ring
    _ = _ := by rw [←hl];ring
  have hh : 2^(L+1)*(y+c)≤x+b := by
    by_contra! bad
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left bad (Nat.mul_pos hnl hnu))) hmul
  rw [pow_succ,show (2:ℕ)^L*2*(y+c)=2*(2^L*y)+2*(2^L*c) by ring] at hh
  omega

/-- Two actual independent counted contacts, a terminal budget, and a
single strict raw-order inequality suffice for exact same-row nested
donors. The counts are credited in full, without a finite-size error. -/
theorem compile_pair (r : Bool) (L H B x y JL JU pL pU dL dU : ℕ)
    (menu : Terminal r L H) (hb : 0<B)
    (hx : 1<x) (hy : 1<y) (hox : x%2=1) (hoy : y%2=1)
    (hjL : 0<JL) (hjU : 0<JU)
    (hlt : shortcutStep^[JL] x=B) (hut : shortcutStep^[JU] y=9*B-1)
    (hlc : shortcutOddCount JL x=pL) (huc : shortcutOddCount JU y=pU+2)
    (cashL : 2^(dL+(Eupper r+L)+JL)<3^pL)
    (cashU : 2^(dU+(Eupper r+L)+JU)<3^pU)
    (ord : 2^L*y≤x) :
    ∃ zL zU kL kU : ℕ, kL≤JL+H ∧ kU≤JU+H ∧
      (0<C r zL ∧ C r zL%576=row r ∧ C r zL%9=1 ∧ W (C r zL)=81000*C r zL) ∧
      (0<C r zU ∧ C r zU%576=row r ∧ C r zU%9=1 ∧ W (C r zU)=81000*C r zU) ∧
      C r zU<C r zL ∧ 2^dL*C r zL<B ∧ 2^dU*C r zU<B ∧
      shortcutStep^[kL] (C r zL)=B ∧ shortcutStep^[kU] (C r zU)=9*B-1 := by
  obtain ⟨zL,kL,kLb,lp,lr,lu,lw,lh,ll,lu',cl,csL⟩ := menu x JL B hx hox hjL hlt
  obtain ⟨zU,kU,kUb,up,ur,uu,uw,uh,ul,uu',cu,csU⟩ := menu y JU (9*B-1) hy hoy hjU hut
  have horder : C r zU<C r zL := price_order r _ _ (uu'.trans_le (ord.trans ll))
  have lpaid := contact_cash pL JL dL (Eupper r+L) x B (C r zL) hlc hlt csL.le cashL hb
  have upaid := upper_cash pU JU dU (Eupper r+L) y B (C r zU) huc hut csU.le cashU hb
  exact ⟨zL,zU,kL,kU,kLb,kUb,⟨lp,lr,lu,lw⟩,⟨up,ur,uu,uw⟩,horder,lpaid,upaid,lh,uh⟩

#print axioms one_odd_terminal
#print axioms centred_order
#print axioms compile_pair
end CollatzConjecture.WeightedCentreRawCashCompilerNow
