import Collatz.Community.Ledger.RayFortyBinaryMeet
namespace CollatzConjecture.RayFortyClockRigidity
open RayFortyBinaryMeet (Pair advance val)
open private move from Collatz.Community.Ledger.RayFortyBinaryMeet

def follow : ℕ → Pair → ℕ → Pair
  | 0,f,r => (val f r,f.2)
  | n+1,f,r => follow n (advance f (r%2)) (r/2)

private theorem parity (f : Pair) (d : ℕ) (h : f.2%2=1) : (advance f d).2%2=1 := by
  by_cases hval : val f d%2=0
  · simpa [advance,hval] using h
  · simp only [advance,hval,ite_false];omega

theorem odd_slope (j : ℕ) (f : Pair) (r : ℕ) (h : f.2%2=1) : (follow j f r).2%2=1 := by
  induction j generalizing f r with
  | zero => exact h
  | succ n ih => exact ih _ _ (parity _ _ h)

theorem affine (j : ℕ) (f : Pair) (r u : ℕ) :
    shortcutStep^[j] (val f (r+2^j*u))=val (follow j f r) u := by
  induction j generalizing f r u with
  | zero =>
    simp only [pow_zero,one_mul,Function.iterate_zero_apply,follow,val,Nat.mul_add]
    omega
  | succ n ih =>
    have eq : r+2^(n+1)*u=r%2+2*(r/2+2^n*u) := by
      have x := Nat.mod_add_div r 2
      rw [Nat.mul_add,pow_succ,Nat.mul_right_comm (2^n) 2 u,Nat.mul_comm (2^n*u) 2];omega
    rw [eq,Function.iterate_succ_apply,move,ih]
    rfl

private theorem exp_unique (m n : ℕ) (hm : m%2=1) (hn : n%2=1) :
    ∀ i j : ℕ, 2^i*m=2^j*n → i=j := by
  intro i
  induction i with
  | zero =>
    intro j eq
    cases j with
    | zero => rfl
    | succ j =>
      rw [pow_zero,one_mul,pow_succ,Nat.mul_right_comm (2^j) 2 n] at eq
      omega
  | succ i ih =>
    intro j eq
    cases j with
    | zero =>
      rw [pow_zero,one_mul,pow_succ,Nat.mul_right_comm (2^i) 2 m] at eq
      omega
    | succ j =>
      rw [pow_succ,pow_succ,Nat.mul_right_comm (2^i) 2 m,Nat.mul_right_comm (2^j) 2 n] at eq
      exact congrArg Nat.succ (ih j (by omega))

private theorem translate {j H : ℕ} (hj : j≤H) (f : Pair) (r u : ℕ) :
    shortcutStep^[j] (val f (r+2^H*u)) = (follow j f r).1 + 2^(H-j)*(follow j f r).2*u := by
  have pow : 2^H=2^j*2^(H-j) := by rw [←pow_add,show j+(H-j)=H by omega]
  rw [pow,Nat.mul_assoc,affine]
  unfold val
  ring

/-- Equality on just two consecutive parameters of one sufficiently fine cylinder
forces the ordinary endpoint clocks to agree whenever both normalized slopes are odd. -/
theorem rigidity (f g : Pair) (of' : f.2%2=1) (og : g.2%2=1)
    (r j k H : ℕ) (hj : j≤H) (hk : k≤H)
    (first : shortcutStep^[j] (val f r)=shortcutStep^[k] (val g r))
    (second : shortcutStep^[j] (val f (r+2^H))=shortcutStep^[k] (val g (r+2^H))) : j=k := by
  have z := translate hj f r 0
  have w := translate hk g r 0
  have a := translate hj f r 1
  have b := translate hk g r 1
  simp only [Nat.mul_zero,Nat.add_zero] at z w
  simp only [Nat.mul_one] at a b
  have same : 2^(H-j)*(follow j f r).2=2^(H-k)*(follow k g r).2 := by omega
  have h := exp_unique _ _ (odd_slope _ _ _ of') (odd_slope _ _ _ og) _ _ same
  omega

#print axioms rigidity
end CollatzConjecture.RayFortyClockRigidity
