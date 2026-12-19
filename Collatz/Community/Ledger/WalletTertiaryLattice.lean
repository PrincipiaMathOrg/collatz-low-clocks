import Collatz.Community.Ledger.WalletTertiaryReverse

namespace CollatzConjecture.WalletTertiaryLattice

theorem power (k : ℕ) : ∃ w : ℕ, 2^(2*3^k)=1+3^(k+1)*w :=by
  induction k with
  | zero => exact ⟨1,by decide⟩
  | succ k ih =>
    obtain ⟨w,h⟩:=ih
    refine ⟨w+3^(k+1)*w^2+3^(2*k+1)*w^3,?_⟩
    rw [show 2*3^(k+1)=(2*3^k)*3 by rw [pow_succ];ring,pow_mul,h]
    rw [show 2*k+1=k+k+1 by omega,pow_add 3 (k+k) 1,pow_add 3 k k,pow_succ,pow_succ,pow_succ]
    ring

theorem multiples {a d : ℕ} (initial : ∃ w, a=1+d*w) (h : ℕ) :
    ∃ w, a^h=1+d*w :=by
  obtain ⟨x,xh⟩:=initial
  induction h with
  | zero =>exact ⟨0,by simp⟩
  | succ h ih =>
    obtain ⟨y,yh⟩:=ih
    exact ⟨x+y+d*x*y,by rw [pow_succ,yh,xh];ring⟩

theorem phase (k j : ℕ) : 3^(k+1) ∣ 2^(2*3^k*j)-1 :=by
  obtain ⟨x,h⟩:=multiples (power k) j
  rw [pow_mul,h]
  exact ⟨x,by omega⟩

#print axioms phase
end CollatzConjecture.WalletTertiaryLattice
