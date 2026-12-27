import Collatz.Community.Ledger.HeightThreeDyadicCover
import Collatz.Ledger.SignedShortcutClock
namespace CollatzConjecture.HeightThreeNamedClass
open HeightThreeDyadicCover Function

private theorem cycle (u : ℕ) : shortcutOddCount (2*u) 1=u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show 2*(u+1)=2+2*u by omega,shortcutOddCount_add,
      show shortcutOddCount 2 1=1 by decide,show shortcutStep^[2] 1=1 by decide,ih];omega

private theorem tail_bound (k : ℕ) : 2*shortcutOddCount k 1≤k+1 := by
  have e : k=2*(k/2)+k%2 := by omega
  conv_lhs => arg 2; rw [show k=k%2+2*(k/2) by omega]
  by_cases h : k%2=0
  · rw [h,zero_add,cycle];omega
  · rw [show k%2=1 by omega,add_comm 1,shortcutOddCount_add,cycle]
    have b:=shortcutOddCount_le 1 (shortcutStep^[2*(k/2)] 1);omega

private theorem seeded (n a d t : ℕ) (large : 256≤n) (clock : t≤83)
    (arrive : shortcutStep^[t] a=1) :
    shortcutOddCount (100*n) (a+d*2^(100*n-1))≤60*n := by
  let h:=100*n-1
  have len : 100*n=h+1 := by dsimp [h];omega
  have after : t≤h := by dsimp [h];omega
  have p:=shortcutOddCount_add h 1 (a+d*2^h)
  have s:=shortcutOddCount_le 1 (shortcutStep^[h] (a+d*2^h))
  rw [Nat.mul_comm d,shortcutOddCount_add_pow] at p
  have c:=shortcutOddCount_add t (h-t) a
  rw [Nat.add_sub_of_le after,arrive] at c
  have z:=tail_bound (h-t)
  have q:=shortcutOddCount_le t a
  change shortcutOddCount (100*n) (a+d*2^h)≤60*n
  rw [len]
  rw [Nat.mul_comm (2^h) d] at p
  omega

/-- The single residue j=2^(100n-1) works for every higher cofactor. -/
theorem named (n q : ℕ) (large : 256≤n) :
    accepts n (2^(100*n-1)+2^(100*n)*q) := by
  apply (periodic ..).2
  unfold accepts
  have small : (2:ℕ)^(100*n-1)<2^(100*n) := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [Nat.mod_eq_of_lt small]
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    seeded n 35 81 10 large (by decide) (by decide),
    seeded n 2780 6561 83 large (by decide) (by decide +kernel)⟩

#print axioms named
end CollatzConjecture.HeightThreeNamedClass
