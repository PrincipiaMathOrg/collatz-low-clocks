import Collatz.Community.Ledger.WalletCommonHalving
namespace CollatzConjecture.WalletShiftedBlocks
open WalletPairedWords (Arm val)
open WalletPairedAll (Compatible)
def shifted (z : ℕ) : Arm:=⟨z+1,1,by decide⟩
theorem positive {x : ℕ} (start : 0<x) (h : ℕ) : 0<shortcutStep^[h] x:=by
  induction h generalizing x with
  | zero=>exact start
  | succ h ih=>
    rw [Function.iterate_succ_apply];apply ih;rw [shortcutStep]
    split_ifs with even
    · obtain ⟨w,eq⟩:=even;omega
    · omega
theorem consecutive (L C start step : ℕ) (welcome : 0<step) :
    ∃ d r clock : ℕ,r<2^d ∧ ∀ n,let x:=start+step*(r+2^d*n)
      ∃ u,0<u ∧ C*u<x+1 ∧ ∀ i,i ≤ L → shortcutStep^[clock] (x+i+1)=u :=by
  obtain ⟨h,m,mo,eq⟩:=Nat.exists_eq_two_pow_mul_odd welcome.ne'
  let list:=(List.range (L+1)).map shifted
  have co : ∀ q∈list,Compatible (shifted 0) q:=by
    intro q inL;obtain ⟨i,_,rfl⟩:=List.mem_map.mp inL;exact ⟨0,0,rfl⟩
  obtain ⟨k,r,rb,win⟩:=WalletCommonHalving.finite (shifted 0) list co h start m 1 1 C mo (by decide) (by decide)
  refine ⟨k,r,k+h,rb,?_⟩;intro n
  let x:=start+step*(r+2^k*n)
  have words:=win n;dsimp only at words
  rw [←eq] at words;obtain ⟨u,fee,front,run⟩:=words
  have base : val (shifted 0) x=1+x:=by dsimp [val,shifted];omega
  have fu : shortcutStep^[k+h] (1+x)=u:=(congrArg (shortcutStep^[k+h]) base.symm).trans front
  refine ⟨u,fu ▸ positive (by omega : 0<1+x) _,?_,?_⟩
  · simpa [x,add_comm] using fee
  intro i room
  have ok : shifted i∈list:=List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
  have st : val (shifted i) x=x+i+1:=by dsimp [val,shifted];omega
  exact (congrArg (shortcutStep^[k+h]) st.symm).trans (run _ ok)
#print axioms consecutive
end CollatzConjecture.WalletShiftedBlocks
