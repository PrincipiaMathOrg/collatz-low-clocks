import Collatz.Community.Ledger.Row314Shared33Dispatch

namespace CollatzConjecture.Row314Shared33WordGrant
open Row314Shared33Dispatch
open Row314AffineWordReplay (run sound)
open Row314RunOneSourceOriginal (stock)
open Row314SmallerTransfers (Meets)

/-- Both source clocks have odd frontier strides. The grant parameter moves by m. -/
def target (kd upper : Bool) (r m : ℕ) : ℕ × ℕ :=
  if upper then (hi kd r, 50031545098999707*m)
  else (lo kd r, (if kd then 617673396283947 else 205891132094649)*m)

private theorem evaluate (kd upper : Bool) (r m k : ℕ) :
    (target kd upper r m).1+(target kd upper r m).2*k =
      if upper then hi kd (r+m*k) else lo kd (r+m*k) := by
  cases kd <;> cases upper <;> simp [target,hi,lo,U,L,X,Y] <;> ring

/-- Two finite affine-word checks and a priced original donor produce a complete direct grant. -/
theorem grant (kd cross : Bool) (r m d s h : ℕ)
    (wallet : ∀ k : ℕ, 0<d+s*k ∧ (d+s*k)%9=1 ∧ stock (d+s*k)<2^65*owner kd (r+m*k))
    (first : run h d s = some (target kd cross r m))
    (second : run h (9*d-1) (9*s) = some (target kd (!cross) r m)) :
    Grant kd r m .direct .direct := by
  intro k
  obtain ⟨pos,unit,lt⟩ := wallet k
  refine ⟨d+s*k,pos,unit,lt,?_⟩
  have lower := sound h d s (target kd cross r m).1 (target kd cross r m).2 first k
  have loEq := lower.trans (evaluate kd cross r m k)
  have upper := sound h (9*d-1) (9*s) (target kd (!cross) r m).1 (target kd (!cross) r m).2 second k
  have hiEq := upper.trans (evaluate kd (!cross) r m k)
  have dpos : 0<d := by simpa using (wallet 0).1
  have lifted : 9*d-1+9*s*k=9*(d+s*k)-1 := by
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [lifted] at hiEq
  cases cross
  · exact Or.inl ⟨⟨0,h,loEq.symm⟩,⟨0,h,hiEq.symm⟩⟩
  · exact Or.inr ⟨⟨0,h,hiEq.symm⟩,⟨0,h,loEq.symm⟩⟩

end CollatzConjecture.Row314Shared33WordGrant

namespace CollatzConjecture.Row314Shared33DispatchClient
open Row314Shared33Dispatch
open Row314RunOneSourceOriginalClient (Witness)

theorem original_witness (allRows : Covered 0 1) (v : ℕ) :
    Witness (1663047180191876914+2077601987473440768*v) :=
  witness_of_tree allRows v

#print axioms original_witness
#print axioms Row314Shared33WordGrant.grant
end CollatzConjecture.Row314Shared33DispatchClient
