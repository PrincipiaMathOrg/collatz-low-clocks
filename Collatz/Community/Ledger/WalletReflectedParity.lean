import Collatz.Community.Ledger.WalletSuffixKernel
namespace CollatzConjecture.WalletReflectedParity
def neg (v : ℕ) := if Even v then v/2 else (3*v-1)/2
private theorem hop {n x v : ℕ} (pos : 0<v) (lock : 2^(n+1) ∣ x+v) :
    0<neg v ∧ 2^n ∣ shortcutStep x+neg v ∧ x*neg v≤v*shortcutStep x :=by
  obtain ⟨u,du⟩:=lock
  have eq : x+v=2*(2^n*u) :=by rw [du,pow_succ];ring
  by_cases even : Even v
  · obtain ⟨a,ea⟩:=even
    have ex : x=2*(x/2):=by omega
    have ex' : Even x:=⟨x/2,by omega⟩
    rw [neg,ite_eq_left (show Even v from ⟨a,ea⟩),shortcutStep,ite_eq_left ex']
    refine ⟨by omega,⟨u,by omega⟩,?_⟩
    rw [ea];have av : (a+a)/2=a:=by omega
    rw [av];nth_rw 1 [ex];ring_nf;exact le_rfl
  · have ev : v=2*(v/2)+1:=by by_contra! no;exact even ⟨v/2,by omega⟩
    have ex : x=2*(x/2)+1:=by omega
    have nx : ¬Even x:=by rintro ⟨a,ea⟩;omega
    rw [neg,ite_eq_right even,shortcutStep,ite_eq_right nx]
    have y : (3*x+1)/2=3*(x/2)+2:=by omega
    have w : (3*v-1)/2=3*(v/2)+1:=by omega
    rw [y,w]
    refine ⟨by omega,⟨3*u,?_⟩,?_⟩
    · rw [show 2^n*(3*u)=3*(2^n*u) by ring];omega
    · calc
        x*(3*(v/2)+1) = (2*(x/2)+1)*(3*(v/2)+1) :=congrArg (fun z=>z*(3*(v/2)+1)) ex
        _ ≤ (2*(v/2)+1)*(3*(x/2)+2) :=by nlinarith
        _ = v*(3*(x/2)+2) :=congrArg (fun z=>z*(3*(x/2)+2)) ev.symm
theorem lower (n x v : ℕ) (pos : 0<v) (lock : 2^n∣x+v) : x≤v*shortcutStep^[n] x :=by
  induction n generalizing x v with
  | zero=>exact Nat.le_mul_of_pos_left x pos
  | succ n ih=>
    obtain ⟨wp,dv,frac⟩:=hop pos lock
    have dyn:=ih (shortcutStep x) (neg v) wp dv
    rw [Function.iterate_succ_apply]
    apply Nat.le_of_mul_le_mul_left _ wp
    calc
      neg v*x = x*neg v :=Nat.mul_comm _ _
      _ ≤ v*shortcutStep x :=frac
      _ ≤ v*(neg v*shortcutStep^[n] (shortcutStep x)) :=Nat.mul_le_mul_left _ dyn
      _ = neg v*(v*shortcutStep^[n] (shortcutStep x)) :=by ring
#print axioms lower
end CollatzConjecture.WalletReflectedParity
