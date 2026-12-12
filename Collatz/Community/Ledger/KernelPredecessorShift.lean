import Collatz.Community.Ledger.KernelSectionTransport

namespace CollatzConjecture.KernelPredecessorShift

open KernelSectionTransport

variable {α : Type*}

/-- Prepending an arbitrary zeroth term to a sequence with finite binary kernel
again gives a sequence with finite binary kernel. -/
theorem binFinite_of_succ {H : ℕ → α}
    (h : BinFinite (fun n => H (n+1))) : BinFinite H := by
  let prepend (b : ℕ → α) : ℕ → α
    | 0 => H 0
    | n+1 => b n
  refine (h.union (h.image prepend)).subset ?_
  rintro _ ⟨e,r,hr,rfl⟩
  cases r with
  | zero =>
    right
    have hpos : 0 < (2:ℕ)^e := Nat.two_pow_pos _
    refine ⟨fun n => H (2^e*n+(2^e-1)+1), ⟨e,2^e-1,by omega,rfl⟩, ?_⟩
    funext n
    cases n with
    | zero => simp [prepend]
    | succ n =>
      change H (2^e*n+(2^e-1)+1) = H (2^e*(n+1)+0)
      rw [Nat.mul_succ]
      congr 1
      omega
  | succ r =>
    left
    exact ⟨e,r,by omega,by simp [Nat.add_assoc]⟩

end CollatzConjecture.KernelPredecessorShift

#print axioms CollatzConjecture.KernelPredecessorShift.binFinite_of_succ
