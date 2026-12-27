import Mathlib
import Collatz.Community.Ledger.MixedTieNegativeSoundness

/-!
# E > 0 at a boundary of the dynamic partition (n-25e7723694 (iii), `E_pos_first_group`)

For the actual chain `X` (`hXu`) with the letter table (`Letters`, content of (E)) and the
mixed-tie cap, launch the visitor at the chain start: `z = X 0`, `s = 0`. Its checker state at
date `k` is `MixedTieMenuActual.pair d i₀ X 0 k = (height, iN)`. At every boundary `g` of the
dynamic partition `MixedTieNegativeSoundness.Bdry`, `sign_at_boundary` leaves `N > 0` or the two
exceptional states `(1,-1)`, `(0,-1)`; a height `≥ 6` (in fact `≥ 2`) excludes them, and
`E = w N / 2^h` with `w > 0`. This is hypothesis `hE0` of
`MixedTieVisitorBridge.high_interval_le_92_unit_chain`, with the exclusions `h11` (paired cost
(F)) and `h7` kept as explicit hypotheses. Only `h ≥ 2` is used.
-/

namespace CollatzConjecture.MixedTieEPosFirstGroup

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual MixedTieNegativeSoundness

variable {a : ℕ} {b : ℤ} {n d : Seq}

theorem pair_zero_fst (d : Seq) (i₀ : ℕ) (X : Seq) (k : ℕ) :
    (pair d i₀ X 0 k).1 = height d i₀ (X 0) 0 k := by
  simp [pair]

theorem pair_zero_snd (d : Seq) (i₀ : ℕ) (X : Seq) (k : ℕ) :
    (((pair d i₀ X 0 k).2 : ℤ) : ℝ) = vN d i₀ (X 0) 0 (fun k => (X k : ℤ)) k := by
  simp only [pair, add_zero, Nat.sub_zero, zero_add]
  exact iN_cast _ _ _ _ _ _

/-- **E > 0 at a boundary** (n-25e7723694 (iii)): at every boundary `g` of the dynamic
partition from the chain start with height at least 2, `E_g > 0`. -/
theorem E_pos_of_boundary (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    (h11 : ∀ k, pair d i₀ X 0 k = (0, -1) → ks k ≠ 11)
    (h7 : ∀ k, pair d i₀ X 0 k = (1, -1) → ks k ≠ 7)
    {g : ℕ} (hg : Bdry 0 ks (pair d i₀ X) g) (hh : 2 ≤ height d i₀ (X 0) 0 g) :
    0 < vE n d i₀ (X 0) 0 (fun k => (X k : ℤ)) g := by
  have tr := actual_trace r hs hXu hL hcap 0
  have hp1 := pair_zero_fst d i₀ X g
  rcases sign_at_boundary tr (fun k _ => h11 k) (fun k _ => h7 k) hg with h | h | h
  · have hN : (0:ℝ) < (((pair d i₀ X 0 g).2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [pair_zero_snd] at hN
    unfold vE
    exact div_pos (mul_pos (vw_pos r i₀ g) hN) (by positivity)
  · rw [h] at hp1; simp at hp1; omega
  · rw [h] at hp1; simp at hp1; omega

/-- The form asked in n-25e7723694 (iii): `6 ≤ height` at the end `g 0` of the first group. -/
theorem E_pos_first_group (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀)) {X : Seq}
    (hXu : ∀ k, At a b n (i₀+k) (X k) 0) {ks : ℕ → ℕ} (hL : Letters X d i₀ ks)
    (hcap : ∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7)
    (h11 : ∀ k, pair d i₀ X 0 k = (0, -1) → ks k ≠ 11)
    (h7 : ∀ k, pair d i₀ X 0 k = (1, -1) → ks k ≠ 7)
    {g : ℕ → ℕ} (hg : Bdry 0 ks (pair d i₀ X) (g 0)) (hh : 6 ≤ height d i₀ (X 0) 0 (g 0)) :
    0 < vE n d i₀ (X 0) 0 (fun k => (X k : ℤ)) (g 0) :=
  E_pos_of_boundary r hs hXu hL hcap h11 h7 hg (by omega)

end CollatzConjecture.MixedTieEPosFirstGroup
