import Collatz.Community.Ledger.WalletCriticalSampleRows
import Collatz.Community.Ledger.WalletCurrentGateBlocks
namespace CollatzConjecture.WalletCriticalBookPrices
open WalletCriticalSampleCheck
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent Paid)
open Row314CostedPointed (K)
open WalletCappedBlocks (Ticket)
def book : Row → List Sheet
  | .r29 => WalletCriticalSampleRows.r29
  | .r40 => WalletCriticalSampleRows.r40
  | .k24 => WalletCriticalSampleRows.k24
def idx (z:Row) (v:ℕ):ℕ:=(A z-82)/288+S z/288*v
theorem index_eq (z:Row) (v:ℕ):axis z v=parent (idx z v):=by
  have aa:A z=82+288*((A z-82)/288):=by cases z <;> decide
  have ss:S z=288*(S z/288):=by cases z <;> decide
  unfold axis idx parent
  calc
    _=(82+288*((A z-82)/288))+(288*(S z/288))*v:=by nth_rw 1 [aa];nth_rw 1 [ss]
    _=_:=by ring
theorem valid {z e} (mem:e∈book z):certified z e=true:=by
  have all:(book z).all (certified z)=true:=by
    cases z with
    | r29=>exact WalletCriticalSampleRows.r29_ok
    | r40=>exact WalletCriticalSampleRows.r40_ok
    | k24=>exact WalletCriticalSampleRows.k24_ok
  exact List.all_eq_true.mp all e mem
theorem ticket {z e} (mem:e∈book z) (u:ℕ)
    (price:K*(2^30*axis z (e.r+2^e.d*u))≤old (axis z (e.r+2^e.d*u))) :
    Ticket old 0 (idx z (e.r+2^e.d*u)) (e.n+ds e*u) e.k e.j:=by
  obtain ⟨lt,lo,hi⟩:=accepted (valid mem) u
  unfold Ticket
  rw [←index_eq]
  refine ⟨?_,lo,hi⟩
  simp only [pow_zero,one_mul]
  exact (WalletCurrentGateBlocks.ceiling _).trans_lt ((Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)).trans_le price)
theorem permanent {z e} (mem:e∈book z) (j:ℕ):
    shortcutStep^[j] (axis z e.r)≠shortcutStep^[j] (9*axis z e.r-1):=
  WalletCriticalSampleCheck.permanent (valid mem) j
#print axioms ticket
#print axioms permanent
end CollatzConjecture.WalletCriticalBookPrices
