import Mathlib
import Collatz.Community.Ledger.SwapTruncStage1

/- Swap truncation stage 2 (lean-b48af2fb3259): position bounds from
strict monotonicity, feeding SwapTruncStage1.c_bounds. Odd positions
p_0 < ... < p_{k-1} of a length-L word with first letter 0 satisfy
p_0 >= 1 and p_{k-1} <= L-1 (explicit hypotheses); conclusion is the
item (4) C-bound with no position hypotheses left.
NOT established: last letters differ, swap0/swap1 truncation,
cluster equation, mu/Gamma. Abstract-conditional only. -/

namespace SwapTruncStage2

theorem strictMono_add_le {p : ℕ → ℕ} (hp : StrictMono p) :
    ∀ {a b : ℕ}, a ≤ b → p a + (b - a) ≤ p b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hlt : p b < p (b + 1) := hp (by omega)
    omega

theorem c_bounds_of_strictMono {k L : ℕ} {p : ℕ → ℕ} (hk : 0 < k)
    (hkL : k ≤ L) (hp : StrictMono p) (hp0 : 1 ≤ p 0)
    (hplast : p (k - 1) ≤ L - 1) :
    2 * (3 ^ k - 2 ^ k : ℤ)
        ≤ ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ (p j)
      ∧ ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ (p j)
        ≤ 2 ^ (L - k) * (3 ^ k - 2 ^ k : ℤ) := by
  apply SwapTruncStage1.c_bounds hkL
  · intro j _
    have h := strictMono_add_le hp (Nat.zero_le j)
    simp at h
    omega
  · intro j hj
    have h := strictMono_add_le hp (show j ≤ k - 1 by omega)
    omega

end SwapTruncStage2
