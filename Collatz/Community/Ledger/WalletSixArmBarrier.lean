import Collatz.Community.Ledger.WalletReflectedParity
import Collatz.Community.Ledger.WalletHardSixForms
namespace CollatzConjecture.WalletSixArmBarrier
open Lower16DutyEndpoints (X b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSixForms (middle)
open OriginalEvenIntervalPrice (actualRate)
abbrev floorRate:=actualRate*196321
open private floor_power from Collatz.Community.Ledger.WalletSuffixLower
set_option maxHeartbeats 500000
set_option exponentiation.threshold 14000
def Miss (B x H : ℕ):=∀ j≤H,B≤floorRate*shortcutStep^[j] x
private theorem ratio {H x v B k A : ℕ} (pos : 0<v) (kp : 0<k) (lock : 2^H∣x+v)
    (base : k*B≤A*x) (fare : A*v≤k*floorRate) : Miss B x H :=by
  intro j lim
  have dyn:=WalletReflectedParity.lower j x v pos ((pow_dvd_pow 2 lim).trans lock)
  apply Nat.le_of_mul_le_mul_left _ kp
  calc
    _ ≤ A*x :=base
    _ ≤ A*(v*shortcutStep^[j] x) :=Nat.mul_le_mul_left _ dyn
    _ = (A*v)*shortcutStep^[j] x :=by ring
    _ ≤ (k*floorRate)*shortcutStep^[j] x :=Nat.mul_le_mul_right _ fare
    _ = _ :=by ring
theorem arms {t s H : ℕ} (sp : 0<s) (head : 2^H ∣ X t+(280+81*s)) (budget : 1536*(280+81*s)≤floorRate) :
    Miss (b t) (9*X t-7) H ∧ Miss (b t) (2187*X t-1777) H ∧
    Miss (b t) (middle t) H ∧ Miss (b t) (X t) H :=by
  let v:=280+81*s
  change 2^H∣X t+v at head
  change 1536*v≤floorRate at budget
  have pos : 361≤v:=by dsimp [v];omega
  obtain ⟨xp,bst⟩:=WalletHardSixForms.positive t
  have mid:=WalletHardSixForms.mid t
  have lo : (9*X t-7)+(9*v+7)=9*(X t+v):=by omega
  have hi : (2187*X t-1777)+(2187*v+1777)=2187*(X t+v):=by omega
  have md : 81*(middle t+s)=X t+v:=by dsimp [v];omega
  have cop : (2^H).Coprime 81:=(show Nat.Coprime 2 81 by decide).pow_left _
  refine ⟨ratio (k:=1) (A:=167) (v:=9*v+7) (by omega) (by decide) (lo ▸ (dvd_mul_of_dvd_right head 9)) (by omega) (by omega),?_,?_,?_⟩
  · apply ratio (k:=3) (A:=2) (v:=2187*v+1777) (by omega) (by decide)
    · rw [hi];exact dvd_mul_of_dvd_right head 2187
    · omega
    · omega
  · apply ratio (k:=1) (A:=107649) (v:=s) sp (by decide)
    · apply cop.dvd_of_dvd_mul_left;rw [md];exact head
    · omega
    · dsimp [v] at budget;omega
  · exact ratio (k:=1) (A:=1329) (by omega : 0<v) (by decide) head (by omega) (by omega)
private theorem lift {B x y l H : ℕ} (val : shortcutStep^[l] x=y) (before : B≤16*x) (short : l≤69)
    (avoids : Miss B y H) : Miss B x H :=by
  intro j lim
  by_cases pre : j≤l
  · have small : 16*2^j≤floorRate :=(Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (pre.trans short))).trans (by decide +kernel : 16*2^69≤floorRate)
    exact before.trans ((Nat.mul_le_mul_left 16 (floor_power j x)).trans (by
      rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ small))
  obtain ⟨i,eq⟩:=Nat.exists_eq_add_of_le (show l≤j by omega)
  rw [show j=i+l by omega,Function.iterate_add_apply,val];exact avoids i (by omega)
theorem raw {t s H : ℕ} (sp : 0<s) (head : 2^H∣X t+(280+81*s)) (budget : 1536*(280+81*s)≤floorRate) :
    ∀ c∈[b t,donor t,other t],Miss (b t) c H ∧ Miss (b t) (9*c-1) H :=by
  obtain ⟨l,u,m,x⟩:=arms sp head budget
  obtain ⟨bd,bf,dp,fp,bp⟩:=WalletHardSixForms.raw t
  intro c mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨lift (Lower16DutyEndpoints.lower t) (by omega) (by decide) l,lift (Lower16DutyEndpoints.upper t) (by omega) (by decide) u⟩
  · exact ⟨lift (WalletHardSixForms.dl t) bd (by decide) u,lift (WalletHardSixForms.du t) (by omega) (by decide) m⟩
  · exact ⟨lift (WalletHardSixForms.fl t) bf (by decide) m,lift (WalletHardSixForms.fu t) (by omega) (by decide) x⟩
#print axioms arms
#print axioms raw
end CollatzConjecture.WalletSixArmBarrier
