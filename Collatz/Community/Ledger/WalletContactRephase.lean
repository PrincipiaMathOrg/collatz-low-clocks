import Collatz.Community.Ledger.WalletContactCRT
namespace CollatzConjecture.WalletContactRephase
open WalletContactTail (oddSteps)
local notation "T" => shortcutStep

theorem transfer {i j D y s c t v n E Z : ℕ}
    (ci : i≤D) (cj : j≤D) (hit : T^[i] (y+s*v)=T^[j] n) (cap : n≤c+t*v)
    (ceiling : v≤n ∨ j=0) (room : (y+s+1)*(c+1)*4^D<v)
    (trits : 81*((y+s+1)*2^D)≤3^E) (available : E≤Z)
    (centre bound h : ℕ) (phase : v ≡ centre [MOD 3^E]) :
    ∃ v' n', bound≤v' ∧ v' ≡ v [MOD 2^h] ∧ v' ≡ centre [MOD 3^Z] ∧
      n' ≡ n [MOD 5184] ∧ n≤n' ∧ n'≤c+t*v' ∧ (n<c+t*v → n'<c+t*v') ∧
      T^[i] (y+s*v')=T^[j] n' :=by
  let a:=oddSteps i (y+s*v)
  let b:=oddSteps j n
  let g:=b-a
  have top : 3^g≤(y+s+1)*2^D:=(WalletReducedLift.lift ci cj hit cap ceiling room 0).1
  have enough : g+4≤E:=by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    calc
      3^(g+4)=81*3^g:=by rw [pow_add];ring
      _ ≤ _ :=(Nat.mul_le_mul_left 81 top).trans trits
  obtain ⟨l,size,old⟩:=WalletContactCRT.cofinal (i+h+6) (g+4) Z v centre bound
    (enough.trans available) (phase.of_dvd (Nat.pow_dvd_pow 3 enough))
  let k:=2^(h+6)*3^4*l
  let v':=v+2^i*3^g*k
  let n':=n+2^j*3^(a-b)*s*k
  have vform : v'=v+(2^(i+h+6)*3^(g+4))*l:=by dsimp only [v',k];rw [pow_add,pow_add,pow_add,pow_add];ring
  have nmore : n≤n':=Nat.le_add_right _ _
  have same2 : v ≡ v' [MOD 2^h]:=by
    apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right _ _)).mpr
    refine ⟨2^i*3^g*2^6*3^4*l,?_⟩
    dsimp only [v',k];rw [pow_add];ring
  have sameRow : n ≡ n' [MOD 5184]:=by
    apply (Nat.modEq_iff_exists_eq_add nmore).mpr
    refine ⟨2^j*3^(a-b)*s*2^h*l,?_⟩
    dsimp only [n',k];rw [pow_add];ring
  obtain ⟨_,hi,lo,st⟩:=WalletReducedLift.lift ci cj hit cap ceiling room k
  exact ⟨v',n',vform ▸ size,same2.symm,vform ▸ old,sameRow.symm,nmore,lo,st,hi⟩

#print axioms transfer
end CollatzConjecture.WalletContactRephase
