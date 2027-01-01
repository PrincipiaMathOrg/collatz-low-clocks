import Collatz.Community.Ledger.WalletWholePairBook
import Collatz.Community.Ledger.WalletSixArmMiddle
namespace CollatzConjecture.WalletCashSlope
open WalletWholeH1 (b low high)
open WalletWholePairBook (arm start coeff)
open WalletSuffixKernel (M)
open WalletSixArmThreshold (last price_upper)
open OriginalEvenIntervalPrice (actualRate)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
def tube (seed d m n : ℕ):=seed+2^d*m*n
def speed (a : Bool) (seed d j : ℕ) :=shortcutSlope j (start a seed)*coeff a*2^(d-j)
def rate (d : ℕ):=576*2^d
def Pass (a : Bool) (seed j : ℕ) :=M*(shortcutSlope j (start a seed)*coeff a)<576*2^j
theorem compare (a : Bool) (seed d j : ℕ) (lim : j≤d) :
    Pass a seed j ↔ M*speed a seed d j<rate d :=by
  have factor : 2^d=2^j*2^(d-j):=by rw [←pow_add,show j+(d-j)=d by omega]
  unfold Pass speed rate
  rw [factor,←Nat.mul_assoc M (shortcutSlope j (start a seed)*coeff a) (2^(d-j)),←Nat.mul_assoc 576 (2^j) (2^(d-j))]
  exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).symm
theorem affine (a : Bool) (seed d m n j : ℕ) (lim : j≤d) :
    shortcutStep^[j] (start a (tube seed d m n))=shortcutStep^[j] (start a seed)+speed a seed d j*(m*n) :=by
  have line : start a (tube seed d m n)=start a seed+2^j*(coeff a*2^(d-j)*(m*n)):=by
    have f : 2^d=2^j*2^(d-j):=by rw [←pow_add,show j+(d-j)=d by omega]
    cases a <;> dsimp [tube,start,low,high,coeff] <;> rw [f] <;> ring
  rw [line,shortcutIterate_add_pow];unfold speed;ring
theorem physical (seed d m n : ℕ) : b (tube seed d m n)=b seed+rate d*(m*n):=by dsimp [b,tube,rate];ring
theorem gap {v d : ℕ} : M*v≠rate d :=by
  intro eq
  have divides : 196609∣576*2^d :=⟨actualRate*v,by rw [←show M*v=576*2^d from eq];change (actualRate*196609)*v=196609*(actualRate*v);ring⟩
  have cop : Nat.Coprime 196609 (2^d):=(show Nat.Coprime 196609 2 by decide +kernel).pow_right d
  exact (by decide +kernel : ¬196609∣576) (cop.dvd_of_dvd_mul_right divides)
theorem rounded (x : ℕ) : M*x≤actualRate*last x+actualRate*288 :=by
  change (actualRate*196609)*x≤_
  rw [Nat.mul_assoc,←Nat.mul_add]
  apply Nat.mul_le_mul_left;unfold last;omega
theorem last_mono {u v : ℕ} (le : u≤v) : last u≤last v:=by unfold last;omega
private theorem buy_bound {R C D x B z : ℕ} (pass : R*C<D) (large : R*x<z) :
    R*(x+C*z)<B+D*z:=by
  have p :=Nat.mul_le_mul_right z (show R*C+1≤D by omega)
  rw [Nat.add_mul,Nat.one_mul] at p
  rw [Nat.mul_add,←Nat.mul_assoc];omega
private theorem miss_bound {R C D x B z p s : ℕ} (step : D<R*C) (large : B+s≤z)
     (floor : R*(x+C*z)≤p+s) : B+D*z≤p:=by
  have c:=Nat.mul_le_mul_right z (show D+1≤R*C by omega)
  rw [Nat.add_mul,Nat.one_mul] at c
  have dyn : (R*C)*z≤R*(x+C*z):=by rw [Nat.mul_add,←Nat.mul_assoc];omega
  omega
theorem good {a : Bool} {seed d m n j : ℕ} (lim : j≤d) (pass : Pass a seed j)
    (large : M*shortcutStep^[j] (start a seed) < m*n) :
    M*shortcutStep^[j] (start a (tube seed d m n))<b (tube seed d m n) :=by
  rw [affine _ _ _ _ _ _ lim,physical]
  exact buy_bound ((compare _ _ _ _ lim).mp pass) large
theorem bad {a : Bool} {seed d m n j : ℕ} (lim : j≤d) (fail : ¬Pass a seed j)
    (large : b seed+actualRate*288 ≤ m*n) :
    b (tube seed d m n)≤actualRate*last (shortcutStep^[j] (start a (tube seed d m n))) :=by
  have miss : rate d<M*speed a seed d j:=lt_of_le_of_ne (Nat.le_of_not_gt (fun p=>fail ((compare _ _ _ _ lim).mpr p))) gap.symm
  have fix:=rounded (shortcutStep^[j] (start a (tube seed d m n)))
  rw [affine _ _ _ _ _ _ lim] at fix ⊢
  rw [physical]
  exact miss_bound miss large fix
#print axioms bad
#print axioms good
end CollatzConjecture.WalletCashSlope
