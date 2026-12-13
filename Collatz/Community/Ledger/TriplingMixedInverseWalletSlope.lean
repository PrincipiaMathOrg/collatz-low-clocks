import Collatz.Ledger.OddMergerObstruction

/-! Uniform economic test for every length and ordering of a genuine mixed
inverse route ending at the original operand 6B−1. -/
namespace CollatzConjecture.TriplingMixedInverseWalletSlope
open Function

/-- For a fixed odd/even count, the affine error in the plus-one coordinate
is bounded by the slope times two raised to the number of even branches. -/
theorem mixed_affine_bound (m y : ℕ) :
    let o:=shortcutOddCount m y
    2^m*(shortcutStep^[m] y+1) ≤ 3^o*y+3^o*2^(m-o) := by
  induction m generalizing y with
  | zero => simp [shortcutOddCount]
  | succ m ih =>
    let x:=shortcutStep y
    let o:=shortcutOddCount m x
    have count : o ≤ m := shortcutOddCount_le m x
    have tail := Nat.mul_le_mul_left 2 (ih x)
    change 2*(2^m*(shortcutStep^[m] x+1))≤2*(3^o*x+3^o*2^(m-o)) at tail
    have step : 2^(m+1)*(shortcutStep^[m+1] y+1)=2*(2^m*(shortcutStep^[m] x+1)) := by
      rw [pow_succ,iterate_succ_apply];dsimp [x];ring
    rw [step]
    by_cases even : Even y
    · have tre : 2*x=y := by dsimp [x,shortcutStep];rw [ite_eq_left even];rw [Nat.even_iff] at even;omega
      have form : shortcutOddCount (m+1) y=o := by simp [shortcutOddCount,even,o,x]
      simp only [form]
      rw [show m+1-o=(m-o)+1 by omega,pow_succ 2 (m-o)]
      nlinarith only [tail,congrArg (fun t : ℕ => 3^o*t) tre]
    · have tre : 2*x=3*y+1 := by dsimp [x,shortcutStep];rw [ite_eq_right even];rw [Nat.even_iff] at even;omega
      have form : shortcutOddCount (m+1) y=o+1 := by simp [shortcutOddCount,even,o,x]
      simp only [form,Nat.add_sub_add_right,pow_succ 3 o]
      have room : 3^o≤3^o*2^(m-o) := Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith only [tail,room,congrArg (fun t : ℕ => 3^o*t) tre]

/-- For large physical parents the original strict and weak prices agree
exactly with the single integer slope comparison, for any mixed word. -/
theorem priced_affine_orbit {a K B y m : ℕ} (ap : 0<a) (kp : 0<K) (bp : 0<B)
    (route : shortcutStep^[m] y=a*B-1)
    (large : K*3^(shortcutOddCount m y)*2^(m-shortcutOddCount m y)<B) :
    let o:=shortcutOddCount m y; let threshold:=a*K*2^m≤3^o
    (K*y<B ↔ threshold) ∧ (K*y≤B ↔ threshold) := by
  let o:=shortcutOddCount m y
  have payHi := mixed_affine_bound m y
  have payLo := (shortcutIterate_add_one_bounds m y).1
  have rel : a*B-1+1=a*B := Nat.sub_add_cancel (Nat.mul_pos ap bp)
  rw [route,rel] at payHi payLo
  rw [shortcutSlope_eq_three_pow] at payLo
  change 2^m*(a*B)≤3^o*y+3^o*2^(m-o) at payHi
  change 3^o*(y+1)≤2^m*(a*B) at payLo
  change K*3^o*2^(m-o)<B at large
  have sufficient (price : a*K*2^m≤3^o) : K*y<B := by
    have p := Nat.mul_le_mul_right (y+1) price
    have c : a*2^m*(K*(y+1))≤a*2^m*B := by nlinarith only [p,payLo]
    have k := Nat.le_of_mul_le_mul_left c (Nat.mul_pos ap (by positivity))
    rw [Nat.mul_add,Nat.mul_one] at k
    omega
  have necessary (paid : K*y≤B) : a*K*2^m≤3^o := by
    by_contra! excess
    have g := Nat.mul_le_mul_right B (show 3^o+1≤a*K*2^m by omega)
    have p := Nat.mul_le_mul_left (3^o) paid
    nlinarith only [Nat.mul_le_mul_left K payHi,p,g,large]
  exact ⟨⟨fun fee => necessary fee.le,sufficient⟩,⟨necessary,fun price => (sufficient price).le⟩⟩

theorem mixed_wallet_iff {B y m : ℕ} (bp : 0<B)
    (route : shortcutStep^[m] y=6*B-1)
    (large : 196609*3^(shortcutOddCount m y)*2^(m-shortcutOddCount m y)<B) :
    let o:=shortcutOddCount m y; let threshold:=6*196609*2^m≤3^o
    (196609*y<B ↔ threshold) ∧ (196609*y≤B ↔ threshold) :=
  priced_affine_orbit (by decide) (by decide) bp route large

#print axioms mixed_affine_bound
#print axioms mixed_wallet_iff
end CollatzConjecture.TriplingMixedInverseWalletSlope
