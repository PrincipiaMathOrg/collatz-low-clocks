import Collatz.Community.Ledger.WalletSoleIndependentWall
namespace CollatzConjecture.WalletSoleStrictSubray
open WalletSoleSignedFloor (Y c m)
open WalletSoleLockPurchases (O)
open WalletSoleFixedPorts (All)
local notation "T" =>shortcutStep

def Hard (u H : ℕ) :=
  (∀ i≤H,c u<T^[i] (3*m u) ∧ c u<T^[i] (9*m u)) ∧
  ∀ i≤H,∀ j≤H,T^[i] (O u)≠T^[j] (9*O u-1) ∧
    T^[i] (m u)≠T^[j] (3*m u) ∧ T^[i] (m u)≠T^[j] (9*m u) ∧ T^[i] (3*m u)≠T^[j] (9*m u)

private theorem deep (H Z : ℕ) : ∃ R≥Z,∃ d,∀ t,Hard (R+2^d*t) H :=by
  let N:=H+4
  let d:=4+11*N
  have form : 2^d=16*2048^N :=by dsimp [d];rw [pow_add,pow_mul];rfl
  obtain ⟨R,rz,w,eq⟩:=WalletSoleSignedFloor.locked N Z
  refine ⟨R,rz,d,?_⟩
  intro t
  let u:=R+2^d*t
  have lift : Y u+17=16*2048^N*(w+68630377364883*t) :=by
    calc
      _=(Y R+17)+2^d*(68630377364883*t) :=by dsimp [u,Y];ring
      _=_ :=by rw [eq,form];ring
  have modY : 2^(7+H)∣Y u+17 :=
    (pow_dvd_pow 2 (show 7+H≤d by dsimp [d,N];omega)).trans ⟨w+68630377364883*t,by rwa [form]⟩
  refine ⟨fun i hi=>WalletSoleSignedFloor.wall u N _ lift i (by dsimp [N];omega),?_⟩
  exact fun i hi j hj=>⟨WalletSoleIndependentWall.independent u H modY i j hi hj,
    (WalletSoleIndependentWall.tripling u H modY i j hi hj).1,
    (WalletSoleIndependentWall.tripling u H modY i j hi hj).2,WalletSoleIndependentWall.remaining u H modY i j hi hj⟩

/-- One full progression simultaneously avoids every old finite comparison,
yet all six physical arms meet on it with the two fixed, uniformly priced donors. -/
theorem every (H Z : ℕ) : ∃ a≥Z,∃ k j,∀ t,Hard (a+2^k*t) H ∧ All (a+2^k*t) j :=by
  obtain ⟨R,rz,d,hard⟩:=deep H Z
  obtain ⟨K,B,J,_,buy⟩:=WalletSoleFixedPorts.every d R
  refine ⟨R+2^d*B,by omega,d+K,J,?_⟩
  intro t
  have e : R+2^d*B+2^(d+K)*t=R+2^d*(B+2^K*t) :=by rw [pow_add];ring
  rw [e];exact ⟨hard _,buy t⟩

theorem terminated (H Z : ℕ) : ∃u≥Z,∃j,Hard u H ∧ All u j ∧ T^[j+30] (O u)=1 :=by
  obtain ⟨R,rz,d,hard⟩:=deep H Z
  obtain ⟨t,_,j,all,x⟩:=WalletSoleFixedPorts.terminated d R 0
  exact ⟨R+2^d*t,by omega,j,hard t,all,x⟩
#print axioms every
#print axioms terminated
end CollatzConjecture.WalletSoleStrictSubray
