import Collatz.Community.Ledger.Row314Common13NativePorts

namespace CollatzConjecture.Row314Common13TicketLift

/-- An original two-modulus ticket applies at the least nonnegative
representative and at every joint lift. -/
theorem mixed {n o b w m : ℕ}
    (co : Nat.Coprime b m) (os : o < b) (ws : w < m)
    (binary : n%b=o) (trit : n%m=(o+b*w)%m) :
    n=(o+b*w)+(b*m)*(n/(b*m)) := by
  have rsmall : o+b*w<b*m := by
    have left : o+b*w < b+b*w := Nat.add_lt_add_right os _
    have bound : b*(w+1) ≤ b*m := Nat.mul_le_mul_left b (by omega)
    have dist : b*(w+1)=b*w+b := by ring
    omega
  have equalBin : (o+b*w)%b=o := by simp [Nat.add_mod,Nat.mod_eq_of_lt os]
  have ebin : Nat.ModEq b n (o+b*w) := binary.trans equalBin.symm
  have etrit : Nat.ModEq m n (o+b*w) := trit
  have total := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨ebin,etrit⟩
  change n%(b*m)=(o+b*w)%(b*m) at total
  rw [Nat.mod_eq_of_lt rsmall] at total
  conv_rhs => rw [←total]
  exact (Nat.mod_add_div n (b*m)).symm

theorem cofactor {n o b w m : ℕ}
    (co : Nat.Coprime b m) (os : o<b) (ws : w < m)
    (binary : n%b=o) (trit : n%m=(o+b*w)%m) :
    ∃ k, n=(o+b*w)+(b*m)*k :=
  ⟨n/(b*m), mixed co os ws binary trit⟩

/-- Pure ternary tickets use their literal archive index. -/
theorem pure {n w m : ℕ} (trit : n%m=w) :
    n=w+m*(n/m) := by
  have saved := Nat.mod_add_div n m
  rw [trit] at saved
  exact saved.symm

#print axioms mixed
#print axioms cofactor
#print axioms pure
end CollatzConjecture.Row314Common13TicketLift
