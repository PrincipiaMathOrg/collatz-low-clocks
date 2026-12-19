import Collatz.Community.Ledger.Lower16PhysicalAdjacent
namespace CollatzConjecture.DyadicTernaryGap
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192
def Gap (a b : ℕ) :=32768*a<32767*b ∨ 32768*b<32767*a
def steps : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => true
  | n+1,x,y => decide (32768*y<32767*x ∧ 32768*x<32767*(3*y)) &&
       steps n (2*x) (if 3*y<2*x then 3*y else y)
private theorem ok : steps 3903 2 1=true :=by decide +kernel
private theorem row {x e : ℕ}
    (left : 32768*3^e<32767*x) (right : 32768*x<32767*(3*3^e)) (j : ℕ) :
    Gap x (3^j) :=by
  by_cases le : j≤e
  · exact Or.inr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) le)).trans_lt left)
  · have next : 3*3^e≤3^j :=by
      rw [Nat.mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Or.inl (right.trans_le (Nat.mul_le_mul_left _ next))
private theorem from_steps {n x e : ℕ} (v : steps n x (3^e)=true) :
    ∀ i<n,∀ j,Gap (2^i*x) (3^j) :=by
  induction n generalizing x e with
  | zero =>omega
  | succ n ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at v
    intro i bound j
    cases i with
    | zero =>simpa only [pow_zero,Nat.one_mul] using row v.1.1 v.1.2 j
    | succ i =>
      have ind : ∃ k,steps n (2*x) (3^k)=true :=by
        split at v
        · exact ⟨e+1,by simpa only [pow_succ,Nat.mul_comm (3^e) 3] using v.2⟩
        · exact ⟨e,v.2⟩
      obtain ⟨k,hk⟩:=ind
      have r:=ih hk i (by omega) j
      rw [pow_succ,Nat.mul_assoc];exact r
theorem powers {i : ℕ} (pos : 0 < i) (bound : i≤3903) (j : ℕ) : Gap (2^i) (3^j) :=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have cert : steps 3903 2 (3^0)=true :=ok
  simpa only [pow_succ] using from_steps cert d (by omega) j
#print axioms powers
end CollatzConjecture.DyadicTernaryGap
