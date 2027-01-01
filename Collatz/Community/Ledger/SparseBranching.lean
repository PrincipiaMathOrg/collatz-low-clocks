import Collatz.Community.Ledger.SparseActualBound
namespace CollatzConjecture.SparseBranching
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open SparseSuffixCap SparseActualBound SparseAddressBound
set_option maxHeartbeats 4500000
set_option maxRecDepth 27000

def K : ℕ := 196609
def R : ℕ := 9*K
def X (h r u i : ℕ) := 89 + 3^h*(16*(r+u*i))

theorem late (w : List Bool) (g : Good R w) : 26 ≤ w.length := by
  by_contra! early
  have le:=Nat.pow_le_pow_right (by decide : 0<3) (odds_le w)
  have t:=Nat.mul_le_mul (show R*2^w.length≤3^w.length from le_trans g le)
    (Nat.pow_le_pow_left (by decide : 2≤3) (25-w.length))
  rw [mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le (by omega : w.length≤25)] at t
  exact (by decide : ¬ R*2^25≤3^25) t

theorem restrict {h r u N : ℕ} (cop : Nat.Coprime 3 u)
    {s : Finset ℕ} (sm : ∀ i∈s,i<3^N) : Separate (X h r u) (N+h) s := by
  intro i hi j hj eq
  unfold X at eq
  rw [pow_add,mul_comm (3^N)] at eq
  have a:=Nat.ModEq.mul_left_cancel' (by positivity : 3^h≠0)
    (Nat.ModEq.add_left_cancel' 89 eq)
  have b:=Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 16).pow_left N) a
  exact (Nat.ModEq.cancel_left_of_coprime (cop.pow_left N)
    (Nat.ModEq.add_left_cancel' r b)).eq_of_lt_of_lt (sm i hi) (sm j hj)

theorem ratio {h r u N n C : ℕ} (cop : Nat.Coprime 3 u)
    {s : Finset ℕ} (sm : ∀ i∈s,i<3^N) (nl : n≤26)
    (fee : C*(3^h*cap n h 89) ≤ 2^n*R)
    (hit : ∀ i∈s,Can R (N+h) (X h r u i)) : C*s.card ≤ 3^N := by
  have phase : ∀ i∈s,0<X h r u i ∧ X h r u i ≡ 89 [MOD 3^h] := by
    intro i _
    unfold X
    exact ⟨by omega,by rw [Nat.ModEq,Nat.add_mul_mod_self_left]⟩
  have b:=conditioned s (restrict cop sm) hit (fun w hw => nl.trans (late w hw)) phase
  have p : 0<cap n h 89 := by
    suffices ∀ m k x, 0<cap m k x from this _ _ _
    intro m
    induction m with
    | zero => intros;rw [cap];decide
    | succ m ih =>
      intro k x
      cases k with
      | zero => rw [cap];positivity
      | succ k => rw [cap];exact Nat.add_pos_left (ih _ _) _
  rw [pow_add,←mul_assoc, mul_assoc (3^N)] at b
  have c:=(Nat.mul_le_mul_right s.card fee).trans b
  rw [mul_right_comm C] at c
  exact Nat.le_of_mul_le_mul_right c (by positivity)

theorem mixed_cap : cap 26 7 89=41632 := by decide +kernel

theorem original {r u N : ℕ} (cop : Nat.Coprime 3 u)
    {s : Finset ℕ} (sm : ∀ i∈s,i<3^N)
    (hit : ∀ i∈s,Can R (N+4) (X 4 r u i)) : 1200000*s.card ≤ 3^N :=
  ratio cop sm (n:=21) (by decide) (by rw [value];decide) hit

theorem mixed {r u N : ℕ} (cop : Nat.Coprime 3 u)
    {s : Finset ℕ} (sm : ∀ i∈s,i<3^N)
    (hit : ∀ i∈s,Can R (N+7) (X 7 r u i)) : 1300000*s.card ≤ 3^N :=
  ratio cop sm (n:=26) (by decide) (by rw [mixed_cap];decide) hit

#print axioms late
#print axioms mixed_cap
#print axioms ratio
#print axioms original
#print axioms mixed
end CollatzConjecture.SparseBranching
