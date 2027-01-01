import Mathlib
import Collatz.Community.Ledger.TrancheCount

/-!
Finite S census at D = 18 (n-483d003b5d): with `T` the shortcut map,
`B = 10 + 144a`, `n = 4B - 1`,
`LiveS a :↔ ∀ i ≤ Nat.size n, n ≤ T^[i] n`, and
`#{a < 2^18 | LiveS a} = 35952`.

The count is checked by `decide +kernel` on a Bool mirror (`liveB`), proved
equivalent to `LiveS` for `a < 2^18`, in 16 chunks of `2^14` combined along the
`countK` tree (chunks split over four files for build time).  `Nat.size n`
is evaluated as `Nat.log2 n + 1`, proved equal.  The S-restricted `CoveredH a 256`
count is computed (35332 of the 35952, independent Python) but not formalized.
-/

namespace CollatzConjecture.LiveSCensus18

open TrancheCount

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def LiveS (a : ℕ) : Prop :=
  ∀ i ≤ Nat.size (4 * (10 + 144 * a) - 1),
    4 * (10 + 144 * a) - 1 ≤ T^[i] (4 * (10 + 144 * a) - 1)

instance (a : ℕ) : Decidable (LiveS a) := by unfold LiveS; infer_instance

/-- `Nat.size` via the kernel-accelerated `Nat.log2`. -/
theorem size_eq_log2 (n : ℕ) (hn : n ≠ 0) : Nat.size n = Nat.log2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.lt_log2_self)
  · exact Nat.lt_size.mpr (Nat.log2_self_le hn)

def chk (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (n ≤ x)
  | k + 1, x => decide (n ≤ x) && chk n k (T x)

theorem chk_iff (n : ℕ) : ∀ k x, chk n k x = true ↔ ∀ i ≤ k, n ≤ T^[i] x
  | 0, x => by
      constructor
      · intro h i hi
        have : i = 0 := by omega
        subst this
        simpa [chk] using h
      · intro h
        simpa [chk] using h 0 le_rfl
  | k + 1, x => by
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq, chk_iff n k (T x)]
      constructor
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact h i (by omega)
      · intro h
        refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this

def liveB (a : ℕ) : Bool :=
  chk (4 * (10 + 144 * a) - 1) (Nat.log2 (4 * (10 + 144 * a) - 1) + 1) (4 * (10 + 144 * a) - 1)

theorem liveB_iff (a : ℕ) : liveB a = true ↔ LiveS a := by
  have hn : 4 * (10 + 144 * a) - 1 ≠ 0 := by omega
  unfold liveB LiveS
  rw [size_eq_log2 _ hn, chk_iff]

theorem cs (M : ℕ) (Q : ℕ → Bool) (k lo : ℕ) :
    countK M Q (k + 1) lo = countK M Q k lo + countK M Q k (lo + 2 ^ k) := rfl

set_option maxHeartbeats 0 in
theorem c14_0 : countK 262144 liveB 14 0 = 3287 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_16384 : countK 262144 liveB 14 16384 = 2634 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_32768 : countK 262144 liveB 14 32768 = 2597 := by decide +kernel

set_option maxHeartbeats 0 in
theorem c14_49152 : countK 262144 liveB 14 49152 = 2457 := by decide +kernel

end CollatzConjecture.LiveSCensus18
