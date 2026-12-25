import Collatz.Community.Ledger.WalletCriticalSampleRows
import Collatz.Community.Ledger.WalletRay29NewResidue
namespace CollatzConjecture.WalletCriticalBookDisjoint
open WalletCriticalSampleCheck
open Ray29SecondPaths (refs points covered)
open WalletCriticalSampleRows (r29)
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
def clear (e:Sheet):Bool:=decide (58≤e.d ∧ e.r<65536 ∧ e.r≠13 ∧ e.r%512≠21 ∧ e.r%2048≠1529 ∧ e.r%2048≠373)
theorem checks : r29.all clear=true:=by decide +kernel
def missing (r:ℕ):Bool:=!(refs.any (fun z=>decide (points z=r)))
theorem absent : r29.all (fun e=>missing e.r)=true:=by decide +kernel
private theorem avoid (l:List ℕ) (r:ℕ) (v:l.any (fun z=>decide (points z=r))=false) : r∉(l.map points).toFinset:=by
  intro h
  obtain ⟨z,hz,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  have on:l.any (fun z=>decide (points z=r))=true:=List.any_eq_true.mpr ⟨z,hz,by simp [eq]⟩
  rw [v] at on;contradiction
theorem old_base {e} (mem:e∈r29):e.r∉covered:=by
  have ok:=List.all_eq_true.mp absent e mem
  unfold missing at ok
  unfold covered
  exact avoid refs e.r (by simpa using ok)
theorem residue (r d u n:ℕ) (nd:n≤d):(r+2^d*u)%2^n=r%2^n:=by
  have dv:2^n∣2^d*u:=dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 nd) u
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
theorem separate {e} (mem:e∈r29) (u:ℕ):
    let t:=e.r+2^e.d*u
    ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t:=by
  have h:=List.all_eq_true.mp checks e mem
  obtain ⟨width,small,thirteen,a,b,c⟩:=of_decide_eq_true h
  let t:=e.r+2^e.d*u
  have rs (n:ℕ) (hn:n≤58):t%2^n=e.r%2^n:=residue _ _ _ _ (by omega)
  have eq9:=rs 9 (by decide)
  have eq11:=rs 11 (by decide)
  have eq16:=rs 16 (by decide)
  have eq22:=rs 22 (by decide)
  have eq24:=rs 24 (by decide)
  have eq28:=rs 28 (by decide)
  have eq58:=rs 58 (by decide)
  norm_num at eq9 eq11 eq16 eq22 eq24 eq28 eq58
  change ¬Row314Ray29Starts.Covered t ∧ ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬WalletRay29NewResidue.Fresh t
  refine ⟨?_,?_,?_,?_⟩
  · unfold Row314Ray29Starts.Covered;omega
  · unfold Row314Ray29Pivots.Covered;omega
  · rintro (base|short|deep)
    · rw [eq16,Nat.mod_eq_of_lt small] at base;exact old_base mem base
    · omega
    · unfold Ray29Deep.Hit at deep;norm_num at deep;omega
  · intro fresh;have eq:=WalletRay29NewResidue.smaller fresh (n:=16) (by decide) (by decide)
    norm_num at eq;omega
#print axioms separate
end CollatzConjecture.WalletCriticalBookDisjoint
