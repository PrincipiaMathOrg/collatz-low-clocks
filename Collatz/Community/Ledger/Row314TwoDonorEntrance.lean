import Collatz.Community.Ledger.OriginalSignedWallExitIteration

/-! A doubled-parent comparison admits a signed-wall run on physical row 314. -/
namespace CollatzConjecture.Row314TwoDonorEntrance

open OriginalSinglePairReduction (Coupled)
open OriginalSignedWallExitIteration (Run)

theorem coupled_of_doubled {r B C : ℕ} (run : Run (r+1) B C)
    (doubled : Coupled B (2*B)) : Coupled B C := by
  cases run with
  | succ head tail =>
    obtain ⟨l, r⟩ := head.reversed
    have reverseCoupling : Coupled _ (2*B) := .inr ⟨⟨29, 0, l⟩, ⟨29, 0, r⟩⟩
    exact (doubled.trans reverseCoupling.symm).trans
      (tail.coupled (.inr (by have := head.bounds.2.2.2; omega)))

theorem coupled314 {r k C : ℕ} (run : Run (r+1) (82+288*k) C) :
    Coupled (82+288*k) C := by
  apply coupled_of_doubled run
  apply OriginalPairDoublingTransfer.doubling_of_phase (d:=1) (u:=41+144*k)
  · omega
  · omega
  · change (3*(9*(41+144*k))) % 4 = 3
    omega

/-- The index of an affine row can retain any prescribed dyadic residue while
the parent reaches an arbitrary compatible ternary residue arbitrarily far out. -/
theorem cofinal_even_index {b s c : ℕ} (bc : b % 9 = 1) (cc : c % 9 = 1)
    (f k₀ L : ℕ) : ∃ k > L, k ≡ k₀ [MOD 2^f] ∧ c+288*k ≡ b [MOD 3^s] := by
  let m := 32 * 2^f
  let t := 3^s
  let a := c/9 + 32*k₀
  have cop : m.Coprime t :=
    ((by decide : (32 : ℕ).Coprime 3).mul_left
      ((by decide : (2 : ℕ).Coprime 3).pow_left f)).pow_right s
  obtain ⟨x, xa, xb⟩ := Nat.chineseRemainder cop a (b/9)
  let z := x + m*t*a
  have zp : a ≤ z := by
    have one : 1 ≤ m*t := Nat.succ_le_of_lt (by dsimp [m, t]; positivity)
    simpa [z] using (Nat.mul_le_mul_right a one).trans (Nat.le_add_left (m*t*a) x)
  have shift : m*t*a ≡ 0 [MOD m] := (Nat.modEq_zero_iff_dvd).mpr ⟨t*a, by ring⟩
  have shift' : m*t*a ≡ 0 [MOD t] := (Nat.modEq_zero_iff_dvd).mpr ⟨m*a, by ring⟩
  have za : z ≡ a [MOD m] := by simpa [z] using xa.add shift
  have zb : z ≡ b/9 [MOD t] := by simpa [z] using xb.add shift'
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add zp).mp za.symm
  let k := k₀ + 2^f*j
  have km : k ≡ k₀ [MOD 2^f] := by
    simp [k]
  have zform : z = c/9 + 32*k := by rw [hj]; dsimp [a, m, k]; ring
  have bk : c+288*k ≡ b [MOD t] := by
    have h := (zb.mul_left 9).add_right 1
    rw [zform, show 9*(b/9)+1=b by omega,
      show 9*(c/9+32*k)+1=c+288*k by omega] at h
    exact h
  let δ := 2^f*t*(L+1)
  have δlarge : L+1 ≤ δ := by
    have one : 1 ≤ 2^f*t := Nat.succ_le_of_lt (by dsimp [t]; positivity)
    simpa [δ] using Nat.mul_le_mul_right (L+1) one
  have δm : δ ≡ 0 [MOD 2^f] := Nat.modEq_zero_iff_dvd.mpr ⟨t*(L+1), by dsimp [δ]; ring⟩
  have δt : δ ≡ 0 [MOD t] := Nat.modEq_zero_iff_dvd.mpr ⟨2^f*(L+1), by dsimp [δ]; ring⟩
  refine ⟨k+δ, by omega, by simpa using km.add δm, ?_⟩
  simpa [Nat.mul_add, Nat.add_assoc] using bk.add (δt.mul_left 288)

end CollatzConjecture.Row314TwoDonorEntrance
