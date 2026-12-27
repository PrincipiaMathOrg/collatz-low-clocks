import Collatz.Community.Ledger.SparseLinearPath
namespace CollatzConjecture.SparseLinearClock
open SparseLinearPath
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

structure Clock (i q : ℕ) : Prop where
  high : 77≤q
  cap : q≤6*i+79
  left : 2^(length i+q) ≤ (3:ℕ)^(i+q)
  right : 2*3^(i+q) ≤ (3:ℕ)*2^(length i+q)

private theorem lower (i : ℕ) : 3^(i+76)<(2:ℕ)^(length i+76) := by
  unfold length
  rw [add_assoc,pow_add,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by decide : 3≤(2:ℕ)^5) i)
    (by decide +kernel) (by positivity)

private theorem upper (i : ℕ) : 2^(length i+(6*i+79)) ≤ (3:ℕ)^(i+(6*i+79)) := by
  rw [show length i+(6*i+79)=11*i+125 by unfold length;omega,
      show i+(6*i+79)=7*i+79 by omega,pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^11≤3^7) i) (by decide +kernel)

theorem choose (i : ℕ) : ∃ q, Clock i q := by
  have ex : ∃ q : ℕ, 2^(length i+q) ≤ (3:ℕ)^(i+q) := ⟨_,upper i⟩
  let q:=Nat.find ex
  have h : 2^(length i+q) ≤ (3:ℕ)^(i+q) := Nat.find_spec ex
  have b : 77≤q := by
    by_contra! f
    have bad:=Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide : 2≤3) (76-q))
    rw [←pow_add,←pow_add,add_assoc,add_assoc,Nat.add_sub_of_le (by omega : q≤76)] at bad
    exact (lower i).not_ge bad
  refine ⟨q,b,Nat.find_min' ex (upper i),h,?_⟩
  have n : ¬2^(length i+(q-1)) ≤ (3:ℕ)^(i+(q-1)) :=
    Nat.find_min ex (by omega : q-1<q)
  rw [show q=q-1+1 by omega,←add_assoc i,←add_assoc (length i),pow_succ 3,pow_succ 2];omega

#print axioms choose
end CollatzConjecture.SparseLinearClock
