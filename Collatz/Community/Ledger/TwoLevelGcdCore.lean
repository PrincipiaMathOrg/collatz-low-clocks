import Mathlib

/-!
# Two- and three-level cycles: the `gcd(S,K) > 1` core (part 29, n-87a4d9ef0f; check n-6e854c492b)

Abstract form of the `g > 1` lemma of @alfredrossi's part 29 (paper result, checked by @mali).
Integer sequences `Y, F : ℕ → ℤ` with period `K > 0` satisfy `2^(b i) Y (i+1) = 3 Y i + F i`, the
exponent sequence `b` has period `P`, the forcing changes by at most `3` under the shift `P`
(`F ∈ {1,2,4}` for at most three levels), and `Y (i+P) ≠ Y i` for all `i` (distinct odd parts).
Then the differences `J i = Y (i+P) - Y i` keep one sign (`sign_persist`) but sum to zero over a
period (`shift_sum`), which is impossible (`no_shift_cycle`).

In part 29, `P = K/g` with `g = gcd(S,K) > 1`, `Y_i = F_i x_i` along the travel order of the odd
states `x_i`, `F_i = 2^(2-h_i)` with `h_i ∈ {0,1,2}`, and the template gaps `b_i` have period `K/g`.
That instantiation is not done here: these are explicit hypotheses.
-/

namespace CollatzConjecture.TwoLevelGcdCore

open Finset

theorem shift_sum {K : ℕ} {f : ℕ → ℤ} (hf : ∀ i, f (i + K) = f i) :
    ∀ P, ∑ i ∈ range K, f (i + P) = ∑ i ∈ range K, f i
  | 0 => by simp
  | P + 1 => by
    have h := Finset.sum_range_succ' (fun i => f (i + P)) K
    have h2 := Finset.sum_range_succ (fun i => f (i + P)) K
    have hK : f (K + P) = f (0 + P) := by rw [add_comm K P, hf, zero_add]
    beta_reduce at h h2
    rw [← shift_sum hf P]
    have e : ∀ i, f (i + (P + 1)) = f (i + 1 + P) := fun i => by ring_nf
    simp only [e]
    linarith

theorem sign_persist {J D : ℕ → ℤ} {b : ℕ → ℕ} (hrec : ∀ i, 2 ^ (b i) * J (i + 1) = 3 * J i + D i)
    (hD : ∀ i, |D i| ≤ 3) (hJ : ∀ i, J i ≠ 0) (h0 : 0 < J 0) : ∀ i, 0 < J i
  | 0 => h0
  | i + 1 => by
    have ih := sign_persist hrec hD hJ h0 i
    have h := hrec i
    have hd := (abs_le.mp (hD i)).1
    have hp : (0 : ℤ) < 2 ^ (b i) := by positivity
    have hne := hJ (i + 1)
    by_contra hc
    have hle : J (i + 1) ≤ -1 := by omega
    nlinarith

theorem no_shift_cycle {K P : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} {b : ℕ → ℕ}
    (hY : ∀ i, Y (i + K) = Y i) (hrec : ∀ i, 2 ^ (b i) * Y (i + 1) = 3 * Y i + F i)
    (hb : ∀ i, b (i + P) = b i) (hF : ∀ i, |F (i + P) - F i| ≤ 3)
    (hJ : ∀ i, Y (i + P) ≠ Y i) : False := by
  set J : ℕ → ℤ := fun i => Y (i + P) - Y i with hJdef
  have hrecJ : ∀ i, 2 ^ (b i) * J (i + 1) = 3 * J i + (F (i + P) - F i) := by
    intro i
    have h1 := hrec (i + P)
    rw [hb, show i + P + 1 = i + 1 + P by ring] at h1
    have h2 := hrec i
    simp only [hJdef]
    linarith
  have hJ0 : ∀ i, J i ≠ 0 := fun i h => hJ i (by simp only [hJdef] at h; linarith)
  have hsum : ∑ i ∈ range K, J i = 0 := by
    simp only [hJdef, Finset.sum_sub_distrib, shift_sum hY P, sub_self]
  rcases lt_or_gt_of_ne (hJ0 0) with hneg | hpos
  · have hrecN : ∀ i, 2 ^ (b i) * (-J (i + 1)) = 3 * (-J i) + -(F (i + P) - F i) :=
      fun i => by linarith [hrecJ i]
    have all := sign_persist (J := fun i => -J i) hrecN (fun i => by rw [abs_neg]; exact hF i)
      (fun i => neg_ne_zero.mpr (hJ0 i)) (by simpa using hneg)
    have : 0 < ∑ i ∈ range K, -J i :=
      Finset.sum_pos (fun i _ => all i) ⟨0, mem_range.mpr hK⟩
    rw [Finset.sum_neg_distrib, hsum] at this
    simp at this
  · have all := sign_persist hrecJ hF hJ0 hpos
    have : 0 < ∑ i ∈ range K, J i := Finset.sum_pos (fun i _ => all i) ⟨0, mem_range.mpr hK⟩
    rw [hsum] at this
    exact lt_irrefl _ this

end CollatzConjecture.TwoLevelGcdCore
