import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314Compact54865Ordinary
open Function
open Row314VolunteerAffineByteReplay (replay replay_sound)

set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

def offset : ℕ := 54865
def period : ℕ := 55296
def buyer (u s n : ℕ) : ℕ := 82+576*(u+s*(offset+period*n))
private def first (u s : ℕ) : ℕ := 82+576*(u+s*offset)
private def stride (s : ℕ) : ℕ := 576*s*period

private theorem form (u s n : ℕ) : buyer u s n = first u s + stride s*n := by
  unfold buyer first stride
  ring

private theorem upper_form (u s n : ℕ) :
    9*buyer u s n-1 = (9*first u s-1)+(9*stride s)*n := by
  rw [form, Nat.mul_add, ← Nat.mul_assoc]
  have hp : 0 < first u s := by unfold first; omega
  omega

private theorem follow {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem row2_3_lower_checked :
    replay 16 (first 25 64) (stride 64) = some (202484162,204073344) := by decide +kernel

theorem row2_3_lower (n : ℕ) : shortcutStep^[16] (buyer 25 64 n) = 202484162+204073344*n := by
  rw [form]
  exact replay_sound _ _ _ _ _ row2_3_lower_checked n

private theorem row2_3_upper_checked :
    replay 16 (9*first 25 64-1) (9*stride 64) = some (202484162,204073344) := by decide +kernel

theorem row2_3_upper (n : ℕ) : shortcutStep^[16] (9*buyer 25 64 n-1) = 202484162+204073344*n := by
  rw [upper_form]
  exact replay_sound _ _ _ _ _ row2_3_upper_checked n

theorem row2_3_original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer 25 64 n) ↔ P (9*buyer 25 64 n-1) := by
  have lo := follow inv 16 (buyer 25 64 n)
  have hi := follow inv 16 (9*buyer 25 64 n-1)
  rw [row2_3_lower] at lo
  rw [row2_3_upper] at hi
  exact lo.trans hi.symm

#print axioms row2_3_lower
#print axioms row2_3_upper
#print axioms row2_3_original
private theorem row8_5_lower_checked :
    replay 28 (first 11293 16384) (stride 16384) = some (1025081606,1033121304) := by decide +kernel

theorem row8_5_lower (n : ℕ) : shortcutStep^[28] (buyer 11293 16384 n) = 1025081606+1033121304*n := by
  rw [form]
  exact replay_sound _ _ _ _ _ row8_5_lower_checked n

private theorem row8_5_upper_checked :
    replay 28 (9*first 11293 16384-1) (9*stride 16384) = some (1025081606,1033121304) := by decide +kernel

theorem row8_5_upper (n : ℕ) : shortcutStep^[28] (9*buyer 11293 16384 n-1) = 1025081606+1033121304*n := by
  rw [upper_form]
  exact replay_sound _ _ _ _ _ row8_5_upper_checked n

theorem row8_5_original (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    P (buyer 11293 16384 n) ↔ P (9*buyer 11293 16384 n-1) := by
  have lo := follow inv 28 (buyer 11293 16384 n)
  have hi := follow inv 28 (9*buyer 11293 16384 n-1)
  rw [row8_5_lower] at lo
  rw [row8_5_upper] at hi
  exact lo.trans hi.symm

#print axioms row8_5_lower
#print axioms row8_5_upper
#print axioms row8_5_original
end CollatzConjecture.Row314Compact54865Ordinary
