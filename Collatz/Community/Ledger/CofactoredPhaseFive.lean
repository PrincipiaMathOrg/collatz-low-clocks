import Collatz.Community.Ledger.CofactoredEvenHelpers
namespace CollatzConjecture.CofactoredPhaseFive
open MixedEvenExponentHelpers (a)
open CofactoredEvenHelpers (c size)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

private theorem invert (t : ℕ) : ∃ w : Fin 81, (2^(a t-4)*w.val)%81=16 := by
  let u:=(2:ℕ)^(a t-4)
  have odd3 (j : ℕ) : (4:ℕ)^j%3=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  have eu : u%3=1 := by
    dsimp [u]
    rw [show a t-4=2*(383+t) by unfold a;omega,pow_mul]
    exact odd3 _
  let r : Fin 81:=⟨u%81,Nat.mod_lt _ (by decide)⟩
  have good : r.val%3=1 := by dsimp [r];rwa [Nat.mod_mod_of_dvd u (by decide : 3∣81)]
  have table : ∀ r : Fin 81, r.val%3=1 → ∃ w : Fin 81,(r.val*w.val)%81=16 := by decide +kernel
  obtain ⟨w,hw⟩:=table r good
  refine ⟨w,?_⟩
  change (u*w.val)%81=16
  change ((u%81)*w.val)%81=16 at hw
  rwa [Nat.mod_mul_mod] at hw

noncomputable def mult (t : ℕ) := 81+(Classical.choose (invert t)).val
noncomputable def gate (t : ℕ) := c t (mult t)

theorem limits (t : ℕ) : 81 ≤ mult t ∧ mult t≤161 := by
  have h:=(Classical.choose (invert t)).isLt
  unfold mult;omega

theorem address (t : ℕ) : ∃ k,gate t=298+3456*(5+27*k) := by
  let u:=(2:ℕ)^(a t-4)
  let w:=Classical.choose (invert t)
  have f : (u*w.val)%81=16 := Classical.choose_spec (invert t)
  have eq : mult t=81+w.val := rfl
  have hit : (u*mult t)%81=16 := by rw [eq,Nat.mul_add,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod];exact f
  have split : (2:ℕ)^(a t)=16*u := by
    calc
      _ = 2^(4+(a t-4)) := congrArg (fun n : ℕ => 2^n) (by unfold a;omega)
      _ = 16*u := by rw [pow_add];rfl
  have raw : size t (mult t)=16*(u*mult t) := by unfold size;rw [split];ring
  refine ⟨(u*mult t)/81,?_⟩
  unfold gate c;rw [raw];omega

theorem growth (t : ℕ) : gate (t+1)≤8*gate t := by
  have up:=(limits (t+1)).2
  have low:=(limits t).1
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a t by unfold a;omega)
  have upper:=Nat.mul_le_mul_left ((2:ℕ)^(a t)) up
  have lower:=Nat.mul_le_mul_left ((2:ℕ)^(a t)) low
  unfold gate c size
  rw [show a (t+1)=a t+2 by unfold a;omega,pow_add,show 2^(a t)*2^2*mult (t+1)=4*(2^(a t)*mult (t+1)) by ring]
  omega

theorem unbounded (x : ℕ) : x<gate x := by
  have e : x+10≤a x := by unfold a;omega
  have hi:=Nat.lt_two_pow_self (n:=a x)
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤a x by unfold a;omega)
  have le:=(limits x).1
  have raw:=Nat.mul_le_mul_left ((2:ℕ)^(a x)) le
  unfold gate c size;omega

#print axioms address
#print axioms growth
end CollatzConjecture.CofactoredPhaseFive
