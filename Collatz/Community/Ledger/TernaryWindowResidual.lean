import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.TernaryWindowResidual
set_option maxHeartbeats 3000000

theorem centered (x t : ℕ) :
    let f := shortcutOddCount t x
    f ≤ t ∧ ∃ R : ℕ, 2^t*(shortcutStep^[t] x+1) = 3^f*(x+1)+R ∧
      R+3^f ≤ 2^(t-f)*3^f := by
  induction t with
  | zero => exact ⟨le_rfl,0,by simp [shortcutOddCount],by simp [shortcutOddCount]⟩
  | succ t ih =>
    obtain ⟨le,R,eq,bound⟩ := ih
    let f := shortcutOddCount t x
    let y := shortcutStep^[t] x
    change f ≤ t at le
    change 2^t*(y+1) = 3^f*(x+1)+R at eq
    change R+3^f ≤ 2^(t-f)*3^f at bound
    rw [shortcutOddCount_succ_last,Function.iterate_succ_apply']
    change f+y%2 ≤ t+1 ∧ ∃ R' : ℕ,
      2^(t+1)*(shortcutStep y+1) = 3^(f+y%2)*(x+1)+R' ∧
        R'+3^(f+y%2) ≤ 2^(t+1-(f+y%2))*3^(f+y%2)
    rcases Nat.mod_two_eq_zero_or_one y with h|h
    · rw [h,add_zero]
      refine ⟨by omega,R+2^t,?_,?_⟩
      · have step : 2*(shortcutStep y+1) = (y+1)+1 := by
          rw [shortcutStep_of_mod_two_eq_zero h]
          omega
        rw [pow_succ,mul_assoc,step,mul_add,eq,mul_one,add_assoc]
      · have aux : 2^t ≤ 2^(t-f)*3^f := by
          calc
            _ = 2^(t-f)*2^f := by rw [← pow_add,Nat.sub_add_cancel le]
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) f)
        rw [show t+1-f=t-f+1 by omega,pow_succ,
          show 2^(t-f)*2*3^f = 2^(t-f)*3^f + 2^(t-f)*3^f by ring]
        omega
    · rw [h]
      refine ⟨by omega,3*R,?_,?_⟩
      · have step : 2*(shortcutStep y+1) = 3*(y+1) := by
          rw [shortcutStep_of_mod_two_eq_one h]
          omega
        rw [pow_succ,mul_assoc,step,mul_left_comm,eq,pow_succ]
        ring
      · rw [show t+1-(f+1)=t-f by omega,pow_succ]
        nlinarith only [bound]

theorem residual (x t : ℕ) :
    let f := shortcutOddCount t x
    ∃ R : ℕ, 2^t*(shortcutStep^[t] x+1) = 3^f*(x+1)+R ∧
      R ≤ (2^(t-f)-1)*3^f ∧ R*2^f < 2^t*3^f := by
  obtain ⟨le,R,eq,bound⟩ := centered x t
  let f := shortcutOddCount t x
  change f ≤ t at le
  change R+3^f ≤ 2^(t-f)*3^f at bound
  refine ⟨R,eq,?_,?_⟩
  · rw [Nat.sub_mul,one_mul]
    exact Nat.le_sub_of_add_le bound
  · have lt : R < 2^(t-f)*3^f := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) bound
    calc
      R*2^f < (2^(t-f)*3^f)*2^f := Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ = 2^t*3^f := by rw [mul_right_comm,← pow_add,Nat.sub_add_cancel le]

/-- Pad an actual trajectory to the larger of two clocks. -/
theorem padded {x t b W N : ℕ} (hx : x+1 = 3^b*W) (le : t ≤ N) (window : 2^N ≤ W) :
    ∃ R, 2^N*(shortcutStep^[t] x+1) = 2^(N-t)*3^(b+shortcutOddCount t x)*W+R ∧
      R*2^shortcutOddCount t x < W*3^shortcutOddCount t x := by
  obtain ⟨r,eq,_,lt⟩ := residual x t
  have E : 2^(N-t)*2^t = 2^N := by rw [← pow_add,Nat.sub_add_cancel le]
  refine ⟨2^(N-t)*r,?_,?_⟩
  · rw [← E,mul_assoc,eq,hx,pow_add 3 b (shortcutOddCount t x)]
    ring
  · rw [mul_assoc]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by positivity : 0 < 2^(N-t)))
    rw [← mul_assoc,E]
    exact Nat.mul_le_mul_right _ window

#print axioms residual
#print axioms padded
end CollatzConjecture.TernaryWindowResidual
