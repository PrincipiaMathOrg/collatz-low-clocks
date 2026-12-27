import Collatz.Community.Ledger.ExactForkGain
import Collatz.Community.Ledger.ParityGainSum

/-!
For n ≡ -1 mod 128 the open interval (n,n+16) falls below n in at
most seven steps. The identities here are uniform affine formulas.
A gain rival in that interval can therefore be shortened at its front
without moving the prescribed endpoint.
-/
namespace CollatzConjecture.NearNeighborDescent
open Function CommonContinuation ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

theorem even (t : ℕ) : shortcutStep (2*t)=t := by
  rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
  omega

theorem odd (t : ℕ) : shortcutStep (2*t+1)=3*t+2 := by
  rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

theorem two (v : ℕ) : shortcutStep^[2] (4*v+1) = 3*v+1 := by
  rw [show 4*v+1=2*(2*v)+1 by ring,iterate_succ_apply,odd,iterate_one,
    show 3*(2*v)+2=2*(3*v+1) by ring,even]

theorem three (v : ℕ) : shortcutStep^[3] (8*v+3) = 9*v+4 := by
  rw [show 8*v+3=2*(4*v+1)+1 by ring,iterate_succ_apply,odd,
    show 3*(4*v+1)+2=4*(3*v+1)+1 by ring,two]
  ring

theorem four (v : ℕ) : shortcutStep^[4] (16*v+3) = 9*v+2 := by
  rw [show 16*v+3=8*(2*v)+3 by ring,iterate_succ_apply',three,
    show 9*(2*v)+4=2*(9*v+2) by ring,even]

theorem five (v : ℕ) : shortcutStep^[5] (32*v+11) = 27*v+10 := by
  rw [show 32*v+11=8*(4*v+1)+3 by ring,show 5=2+3 by rfl,iterate_add_apply,
    three,show 9*(4*v+1)+4=4*(9*v+3)+1 by ring,two]
  ring

theorem seven (v : ℕ) : shortcutStep^[7] (128*v+7) = 81*v+5 := by
  rw [show 128*v+7=2*(64*v+3)+1 by ring,iterate_succ_apply,odd,
    show 3*(64*v+3)+2=32*(6*v)+11 by ring,iterate_succ_apply',five,
    show 27*(6*v)+10=2*(81*v+5) by ring,even]

/-- The entire open interval, including both parities. -/
theorem interval {n m : ℕ} (hr : n%128=127) (hl : n < m) (hu : m < n+16) :
    ∃ d : ℕ, d ≤ 7 ∧ shortcutStep^[d] m < n := by
  have hn : 127 ≤ n := by omega
  by_cases he : m%2=0
  · refine ⟨1,by norm_num,?_⟩
    rw [iterate_one,show m=2*(m/2) by omega,even]
    omega
  by_cases hf : m%4=1
  · refine ⟨2,by norm_num,?_⟩
    rw [show m=4*(m/4)+1 by omega,two]
    omega
  let v := n/128+1
  have hx : n+1=128*v := by dsimp [v]; omega
  have ht : m=n+4 ∨ m=n+8 ∨ m=n+12 := by omega
  rcases ht with h|h|h
  · refine ⟨4,by norm_num,?_⟩
    rw [show m=16*(8*v)+3 by omega,four]
    omega
  · refine ⟨7,by norm_num,?_⟩
    rw [show m=128*v+7 by omega,seven]
    omega
  · refine ⟨5,by norm_num,?_⟩
    rw [show m=32*(4*v)+11 by omega,five]
    omega

/-- This shortening works for any two paths at any common value.
A drop on the visitor makes its remaining gain strictly larger. -/
theorem shorten {n m j d : ℕ} (hm : 0 < m) (hd : d ≤ j)
    (ht : shortcutStep^[d] m < n) (hl : n ≤ m) :
    0 < shortcutStep^[d] m ∧
    shortcutStep^[j-d] (shortcutStep^[d] m) = shortcutStep^[j] m ∧
    gain j m < gain (j-d) (shortcutStep^[d] m) := by
  have hh := positive_iter hm d
  have hg : gain d m < 1 := by
    by_contra! h
    have hx : (m:ℝ) ≤ shortcutStep^[d] m := by
      rw [← price_mul]
      exact (start_le _ _).trans (le_mul_of_one_le_right
        ((Nat.cast_nonneg m).trans (start_le _ _)) h)
    exact not_lt_of_ge (by exact_mod_cast hx : m ≤ shortcutStep^[d] m) (ht.trans_le hl)
  have hprod : gain j m = gain d m * gain (j-d) (shortcutStep^[d] m) := by
    conv_lhs => rw [← Nat.add_sub_of_le hd]
    rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
  refine ⟨hh,by rw [← iterate_add_apply,Nat.sub_add_cancel hd],?_⟩
  rw [hprod]
  exact mul_lt_of_lt_one_left (gain_pos _ _) hg

#print axioms interval
#print axioms shorten
end
end CollatzConjecture.NearNeighborDescent
