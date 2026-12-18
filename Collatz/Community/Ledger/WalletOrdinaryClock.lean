import Collatz.Community.Ledger.WalletThickOrbitBasins
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.WalletOrdinaryClock
open WalletWholeWindow (T)
open WalletThickOrbitBasins (FirstAt)
def First (n b j : ℕ) := collatzStep^[j] n=b ∧ ∀ i<j,b<collatzStep^[i] n

private theorem prepend {n b d : ℕ} (large : b<n) (tail : First (collatzStep n) b d) :
    First n b (d+1) :=by
  refine ⟨?_,?_⟩
  · rw [Function.iterate_succ_apply];exact tail.1
  intro i hi
  cases i with
  | zero => exact large
  | succ i => rw [Function.iterate_succ_apply];exact tail.2 _ (by omega)

theorem translate {n b d : ℕ} (src : FirstAt n b d) : First n b (d+shortcutOddCount d n) :=by
  induction d generalizing n with
  | zero => simpa [First,FirstAt,shortcutOddCount,T] using src
  | succ d ih =>
    have big : b<n :=src.2 0 (by omega)
    have rest : FirstAt (T n) b d :=by
      refine ⟨?_,?_⟩
      · simpa [Function.iterate_succ_apply] using src.1
      intro i hi
      simpa [Function.iterate_succ_apply] using src.2 (i+1) (by omega)
    have fin:=ih rest
    by_cases h : Even n
    · have eq : collatzStep n=T n :=by simp [T,shortcutStep,collatzStep,h]
      have path:=prepend big (eq ▸ fin)
      rw [eq] at path
      simpa [shortcutOddCount,h,T,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path
    · have addr : collatzStep n=3*n+1 :=by simp [collatzStep,h]
      have hn : n%2=1 :=by rw [Nat.even_iff] at h;omega
      have ev : Even (3*n+1) :=by rw [Nat.even_iff];omega
      have eq : collatzStep (collatzStep n)=T n :=by simp [addr,T,shortcutStep,collatzStep,h,ev]
      have mid : b<collatzStep n :=by rw [addr];omega
      have path:=prepend big (prepend mid (eq ▸ fin))
      rw [eq] at path
      simpa [shortcutOddCount,h,T,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path

theorem counts {x y d : ℕ}
    (same : T^[d] x=T^[d] y)
    (next : T^[d] (x+2^d)=T^[d] (y+2^d)) :
    shortcutOddCount d x=shortcutOddCount d y :=by
  have a:=shortcutIterate_add_pow d x 1
  have b:=shortcutIterate_add_pow d y 1
  simp only [Nat.mul_one,shortcutSlope_eq_three_pow] at a b
  have eq : 3^(shortcutOddCount d x)=3^(shortcutOddCount d y) :=by
    change shortcutStep^[d] x=shortcutStep^[d] y at same
    change shortcutStep^[d] (x+2^d)=shortcutStep^[d] (y+2^d) at next
    omega
  exact Nat.pow_right_injective (by decide : 1<3) eq

theorem chart_counts {L d r : ℕ} (join : WalletWholeWindow.Joined L d r)
    (i u : ℕ) (il : i≤L) :
    shortcutOddCount d (r+2^d*u+i)=shortcutOddCount d (r+2^d*u) :=by
  apply counts (join i il u)
  have a : r+2^d*u+i+2^d=r+2^d*(u+1)+i :=by ring
  have b : r+2^d*u+2^d=r+2^d*(u+1) :=by ring
  rw [a,b];exact join i il (u+1)
#print axioms translate
#print axioms counts
#print axioms chart_counts
end CollatzConjecture.WalletOrdinaryClock
