import Collatz.Community.Ledger.Row314DenseUpperTransfer
import Collatz.Community.Ledger.Row314FloorTowerTransfer

namespace CollatzConjecture.Row314FloorTowerDenseShells

open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)

def u (k u0 w0 q : ℕ) := u0 + 2^(k-4)*(w0+1024*q)
def height (k u0 w0 q : ℕ) := 2^k*u k u0 w0 q-1

/-- Every dyadic prefix of every constructed shell has a whole two-arm
subprogression with the original Floor Ball 1 receiver and a fixed upper clock. -/
theorem shell_upper (k : ℕ) (hk : 43 ≤ k) :
    ∃ u0 < 2^(k-4), ∃ w0 < 1024, ∀ a p : ℕ, ∃ r e j : ℕ, ∀ v : ℕ,
      let q := a+2^p*(r+2^e*v)
      let h := height k u0 w0 q
      let B := parent h
      let c := shortcutStep^[2*k+1] B
      0 < c ∧ 2*c<B ∧ c%9=1 ∧ c%2304=2098 ∧ c%1024=818 ∧
      (∃ s : ℕ, c=82+288*(127+288*s) ∧ s%3^11=95159) ∧ Live c ∧
      shortcutStep^[2*k+1+j] (9*B-1) = shortcutStep^[j] (9*c-1) ∧
      ∀ W : ℕ → ℕ, W c < W B → Paid W h := by
  obtain ⟨u0,hu,w0,hw,geo,_⟩ := Row314FloorTowerTransfer.uniform_floor_lower_helper k hk
  refine ⟨u0,hu,w0,hw,?_⟩
  intro a p
  let q0 := a+2^p
  let D := k+(k-4)+10+p
  let b := parent (height k u0 w0 q0)
  have up : 0 < u k u0 w0 q0 := by dsimp [u,q0]; positivity
  have prod : 0 < 2^k*u k u0 w0 q0 := Nat.mul_pos (Nat.two_pow_pos _) up
  have affine (z : ℕ) : parent (height k u0 w0 (q0+2^p*z)) = b+2^(5+D)*9*z := by
    have scale : 2^k*u k u0 w0 (q0+2^p*z) = 2^k*u k u0 w0 q0 + 2^D*z := by
      dsimp [u,D]; simp only [pow_add]; ring
    have h : height k u0 w0 (q0+2^p*z) = height k u0 w0 q0+2^D*z := by
      unfold height; rw [scale]; omega
    rw [h]; dsimp [b,parent]; rw [pow_add]; ring
  have bu : ¬3 ∣ b := by dsimp [b,parent]; omega
  obtain ⟨e,r,j,hit⟩ := Row314DenseUpperTransfer.dense_upper (2*k+1) (5+D) 9 b (by decide) bu
  refine ⟨1+r,e,j,fun v => ?_⟩
  let z := r+2^e*v
  let q := q0+2^p*z
  have eq : a+2^p*(1+r+2^e*v) = q := by dsimp [q,q0,z]; ring
  dsimp only
  rw [eq]
  obtain ⟨cp,lt,res,comp,bin,ball,live⟩ := geo q
  have hi : shortcutStep^[2*k+1+j] (9*parent (height k u0 w0 q)-1) =
      shortcutStep^[j] (9*shortcutStep^[2*k+1] (parent (height k u0 w0 q))-1) := by
    rw [show parent (height k u0 w0 q) = b+2^(5+D)*9*z from affine z]
    exact hit v
  refine ⟨cp,lt,res,comp,bin,ball,live,hi,?_⟩
  intro W order
  exact Or.inr (Or.inr (Or.inl ⟨_,cp,res,order,⟨2*k+1,0,rfl⟩,⟨2*k+1+j,j,hi⟩⟩))

#print axioms shell_upper
end CollatzConjecture.Row314FloorTowerDenseShells
