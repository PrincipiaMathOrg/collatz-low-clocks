import Collatz.Community.Ledger.TriplingDelayedVisitorCofinal
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.WidePaidProgression

/-! The paid comparison and the physical row-zero reserve for every cofactor of the wide family. -/
namespace CollatzConjecture.WidePaidPopulation

open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private odd_then_reserve reserve_growth from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private drops_of_iterate from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn
open private head_seven from Collatz.Community.Ledger.TriplingDelayedVisitorCofinal

theorem paid {m w : ℕ} (hm : 1 ≤ m) (wp : 0 < w) (hp : WidePaidProgression.Phase m w) :
    DelayedTwentyOneVisitor.Paid (2 * WidePaidProgression.index m w) := by
  have run := (WidePaidProgression.address hm hp).1.symm
  have phase : (3^(1000*m-21)*w) % 2^104 = 8571 := hp.1
  have gain := Nat.mod_add_div (3^(1000*m-21)*w) (2^104)
  rw [phase] at gain
  exact DelayedTwentyOneVisitor.paid_of_phase (r := 1000*m-21) (by omega) wp
    (by rwa [show 1000*m-21+21 = 1000*m by omega]) gain.symm

private theorem row_survival {j w H F : ℕ} (wp : 0 < w)
    (address : 2^H*w = 77 + 2187*j) (hf : 2*F ≤ H) :
    drops (39+1152*j) (F+H+7) (39+1152*j) = false := by
  have nlt : 39+1152*j < 2^H*w := by omega
  have grow := Nat.mul_le_mul_right w (reserve_growth F H hf)
  have scaled := Nat.mul_lt_mul_of_pos_left nlt (by positivity : 0 < 2^F)
  have shift : 2^F*(2^H*w) = 2^(H+F)*w := by rw [pow_add]; ring
  rw [shift] at scaled
  rw [head_seven, show 76+2187*j = 2^H*w-1 by omega]
  exact odd_then_reserve _ H F w wp (by omega) (by omega)

private theorem sparse_of_survival {j fuel : ℕ} (hj : 0 < j)
    (live : drops (39+1152*j) fuel (39+1152*j) = false)
    (size : (39+1152*j).size ≤ fuel) :
    TriplingMersenneSupport.S (10+288*j) := by
  apply TriplingMersenneSupport.sparse_of_row_zero _ (by omega) (by omega)
  rw [show 4*(10+288*j)-1 = 39+1152*j by omega, Bool.eq_false_iff]
  intro short
  have hit := drops_mono _ _ _ _ size short
  simp [live] at hit

private theorem not_forward_of_survival {j fuel : ℕ}
    (live : drops (39+1152*j) fuel (39+1152*j) = false)
    (clock : (10+288*j).log2+3 ≤ fuel) :
    ¬ forwardTest (10+288*j) (9*(10+288*j)-1) := by
  rintro ⟨i, hi, pos, fee⟩
  have first : shortcutStep^[2] (39+1152*j) = 9*(10+288*j)-1 := by
    change shortcutStep (shortcutStep _) = _
    rw [show 39+1152*j = 2*(19+576*j)+1 by omega, step_odd,
      show 3*(19+576*j)+2 = 2*(29+864*j)+1 by omega, step_odd]
    omega
  have path : shortcutStep^[i+2] (39+1152*j) = shortcutStep^[i] (9*(10+288*j)-1) := by
    rw [iterate_add_apply, first]
  have low : shortcutStep^[i] (9*(10+288*j)-1) < 39+1152*j := by omega
  have hit := drops_of_iterate (show i+2 ≤ fuel by omega) (path.symm ▸ pos) (path.symm ▸ low)
  simp [live] at hit

private theorem bank_clock_bound {m : ℕ} (hm : 1 ≤ m) :
    1250*m+6 < 3^(10*m-1) := by
  have height := Nat.pow_le_pow_right (by decide : 0 < 3) (show m+7 ≤ 10*m-1 by omega)
  rw [pow_add, show (3:ℕ)^7 = 2187 by decide] at height
  have self : m < 3^m :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)
  omega

/-- The full wide family is sparse and paid, and the physical forward recognizer fails. -/
theorem physical {m w : ℕ} (hm : 1 ≤ m) (wp : 0 < w)
    (bound : w < 2^(250*m+1)) (phase : WidePaidProgression.Phase m w) :
    let j := WidePaidProgression.index m w
    let B := 10 + 288*j
    TriplingMersenneSupport.S B ∧ DelayedTwentyOneVisitor.Paid (2*j) ∧
      (¬ forwardTest B (9*B-1)) ∧ (B+1).log2+5 < 3^(10*m-1) := by
  intro j B
  have address : 2^(1000*m)*w = 77+2187*j := (WidePaidProgression.address hm phase).1
  have growth := Nat.mul_lt_mul_of_pos_left bound (by positivity : 0 < (2:ℕ)^(1000*m))
  rw [← pow_add, address] at growth
  have npos := Nat.le_mul_of_pos_right (2^(1000*m)) wp
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ 1000*m by omega)
  have jp : 0 < j := by norm_num at large; omega
  have live := row_survival (F := 250*m+1) wp address (by omega)
  have size : (39+1152*j).size ≤ (250*m+1)+(1000*m)+7 :=
    Nat.size_le.mpr ((show 39+1152*j < 2^(1000*m+(250*m+1)) by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have lim : B.log2 < 1000*m+(250*m+1) :=
    (Nat.log2_lt (by dsimp [B]; omega)).mpr (by dsimp [B]; omega)
  have lim' : (B+1).log2 < 1000*m+(250*m+1) :=
    (Nat.log2_lt (by omega)).mpr (by dsimp [B]; omega)
  have cap := bank_clock_bound hm
  exact ⟨sparse_of_survival jp live size, paid hm wp phase,
    not_forward_of_survival live (by change B.log2+3 ≤ _; omega), by omega⟩

#print axioms physical

end CollatzConjecture.WidePaidPopulation
