import Collatz.Community.Ledger.WalletRayFortyZero
import Collatz.Community.Ledger.WalletClassCharacterization
namespace CollatzConjecture.WalletRayFortyThreshold
open WalletRayFortyTwoForms (q B)
open WalletCashSlope (Pass tube)
open WalletWholePairDepth (Both)
open WalletWholeH1 (low high)
open WalletWholePairBook (start coeff)
open WalletSuffixKernel (M)
open WalletSixArmThreshold (last price_upper)
open OriginalEvenIntervalPrice (actualRate)
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option exponentiation.threshold 8000
private theorem bound {j d S A R : ℕ} (jd : j≤d) (min : S≤A) (barrier : 576*2^d≤M*(S*R))
    (pass : M*(A*R)<576*2^j) : False :=by
  have smaller : 576*2^j≤576*2^d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) jd)
  exact (not_lt_of_ge (smaller.trans (barrier.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ min))))) pass
private theorem late {a q j} (pay : Pass a q j) : 28≤j:=by
  by_contra! no
  have pos : 1 ≤ shortcutSlope j (start a q):=by have c:=WalletProfileSlopes.one_or_three j (start a q);omega
  exact bound (d:=28) (by omega) pos (by cases a <;> decide +kernel : 576*2^28≤M*(1*coeff a)) pay
theorem impossible {d : ℕ} (tooEarly : d≤2124) (seed m : ℕ) (odd : Odd m) :
    ¬∃ K H,∀ x,K≤x → Both (q (seed+2^d*m*x)) H :=by
  rintro ⟨K,H,paid⟩
  have shape (x : ℕ) : q (seed+2^d*m*x)=tube (q seed) (24+d) (2187*m) x:=by dsimp only [q,tube];rw [pow_add];ring
  have run : ∃ K H,∀ n,K≤n → Both (tube (q seed) (24+d) (2187*m) n) H :=⟨K,H,fun n h=>shape n ▸ paid n h⟩
  obtain ⟨⟨i,li,l⟩,⟨j,uj,u⟩⟩:=(WalletClassCharacterization.pair_iff (q seed) (24+d) (2187*m) ((by decide : Odd (2187:ℕ)).mul odd)).mp run
  rcases WalletRayFortyTwoForms.blocked seed with lo|hi
  · exact bound (d:=2148) (by omega) (lo.trans (WalletProfileSlopes.mono (late l) _))
      (by decide +kernel : 576*2^2148≤M*(3^11*729)) l
  · exact bound (d:=2148) (by omega) (hi.trans (WalletProfileSlopes.mono (late u) _))
      (by decide +kernel : 576*2^2148≤M*(3^9*6561)) u
def Guaranteed (d seed m : ℕ) :=∃ r<2^d,∃ K H,∀ n,K≤n → Both (q (seed+m*(r+2^d*n))) H
theorem exact (d seed m : ℕ) (odd : Odd m) : Guaranteed d seed m ↔ 2125≤d :=by
  constructor
  · rintro ⟨r,_,K,H,run⟩
    by_contra! early
    apply impossible (d:=d) (by omega) (seed+m*r) m odd
    refine ⟨K,H,?_⟩
    intro n hi
    rw [show seed+m*r+2^d*m*n=seed+m*(r+2^d*n) by ring];exact run n hi
  intro big
  obtain ⟨r,hr,hit⟩:=WalletRayFortyZero.cell seed m odd
  refine ⟨r,hr.trans_le (Nat.pow_le_pow_right (by decide) big),0,2155,?_⟩
  intro n _ a
  have p:=hit (2^(d-2125)*n)
  have rest : (2:ℕ)^2125*(2^(d-2125)*n)=2^d*n:=by rw [←Nat.mul_assoc,←pow_add,show 2125+(d-2125)=d by omega]
  rw [rest] at p
  obtain ⟨u,up,fee,l,h⟩:=WalletRayFortyZero.values p
  let R:=seed+m*(r+2^d*n)
  have pay:=(price_upper up).trans_lt fee
  refine ⟨2155,le_rfl,?_⟩
  cases a
  · change actualRate*last (shortcutStep^[2155] (WalletWholeH1.b (q R)))<WalletWholeH1.b (q R)
    rw [WalletRayFortyTwoForms.original];exact (congrArg (fun z=>actualRate*last z<B R) l).mpr pay
  · change actualRate*last (shortcutStep^[2155] (9*WalletWholeH1.b (q R)-1))<WalletWholeH1.b (q R)
    rw [WalletRayFortyTwoForms.original];exact (congrArg (fun z=>actualRate*last z<B R) h).mpr pay
#print axioms exact
end CollatzConjecture.WalletRayFortyThreshold
