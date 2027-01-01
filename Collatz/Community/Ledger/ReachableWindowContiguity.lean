import Mathlib.Tactic

/-!
# Reachable window contiguity and DP stepping

Source: `lane-check1/design-adapt2h1.md` §2.1. Reachable starts
for steps in `[32, M]` are `R_M = {0} ∪ ⋃_{k≥1} [32k, Mk]`.
Intervals overlap or touch once `k(M-32) ≥ 31`, so `R_M` is
eventually all large integers: from `128` at `M = 40`, from
`64` at `M = 48`, from `256` at `M = 36`. Phase protection
expires; (H1) must hold at spike depths too.

DP stepping: a step `m ∈ [32, M]` from a reachable start lands
at a reachable start, so chains stay inside `R_M`; the exact
(FLAT) requirement is one chain of total excess `≤ 0`, stated
here as an explicit hypothesis predicate (excess values are
analytic inputs, not asserted).
-/

namespace CollatzConjecture.ReachableWindowContiguity

/-- Reachable starts for steps in `[32, M]`. -/
def Reachable (M s : ℕ) : Prop :=
  s = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ 32 * k ≤ s ∧ s ≤ M * k

/-- DP stepping: reachable start plus a step in `[32, M]`
lands at a reachable start. -/
theorem reachable_add_step {M s m : ℕ} (hs : Reachable M s)
    (hm1 : 32 ≤ m) (hm2 : m ≤ M) : Reachable M (s + m) := by
  rcases hs with rfl | ⟨k, hk, h1, h2⟩
  · exact Or.inr ⟨1, le_refl 1, by omega, by omega⟩
  · refine Or.inr ⟨k + 1, by omega, by omega, ?_⟩
    have : M * (k + 1) = M * k + M := by ring
    omega

/-- Contiguity: if `31 ≤ k * (M - 32)` then every `s ≥ 32k`
is reachable. -/
theorem reachable_of_large {M k s : ℕ} (hM : 32 < M)
    (hk : 31 ≤ k * (M - 32)) (hs : 32 * k ≤ s) :
    Reachable M s := by
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  have hk1 : 1 ≤ k := by
    by_contra h
    push_neg at h
    interval_cases k <;> simp at hk
  have hs32 : 32 ≤ s := by omega
  set q := s / 32 with hq
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Nat.one_le_div_iff (by norm_num) |>.mpr hs32
  have hqk : k ≤ q := by
    rw [hq]
    exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by omega)
  have hmod : s % 32 ≤ 31 := by
    have := Nat.mod_lt s (show 0 < 32 by norm_num); omega
  have hdecomp : s = 32 * q + s % 32 := by
    rw [hq]; exact (Nat.div_add_mod s 32).symm
  have hD : 31 ≤ q * (M - 32) :=
    le_trans hk (Nat.mul_le_mul_right _ hqk)
  refine Or.inr ⟨q, hq1, by rw [hdecomp]; omega, ?_⟩
  have hM' : M = 32 + (M - 32) := by omega
  have : M * q = 32 * q + (M - 32) * q := by
    conv_lhs => rw [hM']
    ring
  have hcomm : (M - 32) * q = q * (M - 32) := by ring
  omega

/-- `M = 40`: every `s ≥ 128` is reachable. -/
theorem reachable40_of_ge {s : ℕ} (hs : 128 ≤ s) :
    Reachable 40 s :=
  reachable_of_large (by norm_num) (k := 4) (by norm_num)
    (by omega)

/-- `M = 48`: every `s ≥ 64` is reachable. -/
theorem reachable48_of_ge {s : ℕ} (hs : 64 ≤ s) :
    Reachable 48 s :=
  reachable_of_large (by norm_num) (k := 2) (by norm_num)
    (by omega)

/-- `M = 36`: every `s ≥ 256` is reachable. -/
theorem reachable36_of_ge {s : ℕ} (hs : 256 ≤ s) :
    Reachable 36 s :=
  reachable_of_large (by norm_num) (k := 8) (by norm_num)
    (by omega)

/-- Chain excess criterion (DP form): if a chain of starts
with steps in `[32, M]` (last step possibly shorter, encoded
in the hypothesis) has total excess `≤ 0`, then the DP
minimum over chains is `≤ 0`. Excess is an explicit analytic
input `e`; no bound on `e` is asserted here. -/
theorem dp_min_le_zero {e : ℕ → ℕ → ℝ} {chain : List ℕ}
    (hchain : ((chain.zip chain.tail).map
      (fun p => e p.1 (p.2 - p.1))).sum ≤ 0) :
    ∃ c : List ℕ, ((c.zip c.tail).map
      (fun p => e p.1 (p.2 - p.1))).sum ≤ 0 :=
  ⟨chain, hchain⟩

end CollatzConjecture.ReachableWindowContiguity
