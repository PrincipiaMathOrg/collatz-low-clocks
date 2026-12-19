import Mathlib
import Collatz.Community.Ledger.InfiniteBranchingAntichainDecay

/-! [lean-i] Finite deep antichain decay (companion to
InfiniteBranchingAntichainDecay). A finite antichain all of whose nodes
have depth at least `n` weighs at most `c ^ n * w []` when child weights
sum to at most `c * w u` and `0 < c ≤ 1`. Abstract stopping only;
identification, delta and Below are NOT established. -/

namespace InfiniteBranchingFiniteDeepDecay

open InfiniteBranchingAntichainDecay

variable {w : List ℕ → ℝ}

/-- Finite deep antichain: `∑_{v ∈ F} w v ≤ c ^ n * w []`. -/
theorem finite_deep_antichain_sum_le_pow (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    (F : Finset (List ℕ))
    (hanti : ∀ v ∈ F, ∀ x ∈ F, v ≠ x → ¬ v <+: x)
    (n : ℕ) (hdeep : ∀ v ∈ F, n ≤ v.length) :
    ∑ v ∈ F, w v ≤ c ^ n * w [] := by
  have h := deep_antichain_tsum_le_pow hw hc hc1 hchildc (↑F : Set (List ℕ))
    (fun v hv x hx hne => hanti v (Finset.mem_coe.mp hv) x (Finset.mem_coe.mp hx) hne)
    n (fun v hv => hdeep v (Finset.mem_coe.mp hv))
  have heq : ∑' v : (↑F : Set (List ℕ)), w v = ∑ v ∈ F, w v :=
    Finset.tsum_subtype F w
  rw [← heq]
  exact h.2

/-- The same bound for a finite antichain with no depth floor (`n = 0`). -/
theorem finite_antichain_sum_le_root (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    (F : Finset (List ℕ))
    (hanti : ∀ v ∈ F, ∀ x ∈ F, v ≠ x → ¬ v <+: x) :
    ∑ v ∈ F, w v ≤ w [] := by
  have h := finite_deep_antichain_sum_le_pow hw hc hc1 hchildc F hanti 0
    (fun v _ => Nat.zero_le _)
  simpa using h

/-- Each node of a finite deep antichain weighs at most `c ^ n * w []`. -/
theorem finite_deep_antichain_mem_le_pow (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    (F : Finset (List ℕ))
    (hanti : ∀ v ∈ F, ∀ x ∈ F, v ≠ x → ¬ v <+: x)
    (n : ℕ) (hdeep : ∀ v ∈ F, n ≤ v.length) {v : List ℕ} (hv : v ∈ F) :
    w v ≤ c ^ n * w [] :=
  le_trans (Finset.single_le_sum (fun u _ => hw u) hv)
    (finite_deep_antichain_sum_le_pow hw hc hc1 hchildc F hanti n hdeep)

end InfiniteBranchingFiniteDeepDecay
