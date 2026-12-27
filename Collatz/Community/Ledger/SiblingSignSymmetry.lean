import Mathlib
import Collatz.Community.Ledger.ParityBinomialReduction

/-!
# Sibling sign symmetry in the parity-correlation pair recursion

With `signF`/`corr` from `ParityBinomialReduction`
(`corr m a z = 2^(-(m+1)) * ∑ x < 2^(m+1), signF m x * signF m (a*x+z)`,
so `corr (k-1) (3^e) z` is the delegated `C_{k-1}(e,z)`), for `m ≥ 2`
and the exponent shift `s = 2^(m-1)` (the delegated `2^(k-2)`):

* (i) `corr m (3^(e+s)) w = corr m (3^e) w` for all `w`;
* (ii)/(iii) the two sibling values `siblingA m e z`, `siblingB m e z`
  of a level-`m+1` state `(e,z)` (even `z`: `(e,z/2)`,
  `(e,(3z+1-3^e)/2)`; odd `z`: `(e+1,(3z+1)/2)`, `(e-1,(z-3^(e-1))/2)`)
  satisfy `siblingA m (e+s) z = siblingA m e z` and, for `e ≥ 1`,
  `siblingB m (e+s) z = -siblingB m e z`;
* corollary: over any finite exponent set paired by an involution
  moving each exponent by `±s` (the finite form of invariance under
  `e ↦ e + s` modulo `2^(k-1)`), every odd moment
  `∑ e, ∑ z, siblingA^j * siblingB^(n-j)` with `n-j` odd vanishes.

The mechanism is `3^s = 1 + 2^(m+1) * u` with `u` odd (so
`3^(e+s) = 3^e + 2^(m+1) * U`, `U` odd), the period of `corr m` in
both arguments, and the half-period flip
`signF m (y + 2^m) = -signF m y`.
-/

namespace SiblingSignSymmetry

open ParityBinomialReduction

/-- Half-period flip of the parity sign. -/
theorem signF_add_pow_flip (m : ℕ) (y : ℤ) :
    signF m (y + 2 ^ m) = -signF m y := by
  have h : y + 2 ^ m = y + 2 ^ m * 1 := by ring
  unfold signF
  rw [h, iterate_step_add_pow_mul]
  have hodd : Odd ((3 : ℤ) ^ oddCount m y) := Odd.pow (by norm_num)
  have hne : ¬Even ((3 : ℤ) ^ oddCount m y) := Int.not_even_iff_odd.mpr hodd
  by_cases hE : Even (step^[m] y) <;> simp [hE, Int.even_add, hne]

/-- Half-period flip of the correlation in its shift argument. -/
theorem corr_add_half_period (m : ℕ) (a w : ℤ) :
    corr m a (w + 2 ^ m) = -corr m a w := by
  have hsum : (∑ x ∈ Finset.range (2 ^ (m + 1)),
        signF m (x : ℤ) * signF m (a * (x : ℤ) + (w + 2 ^ m)))
      = -∑ x ∈ Finset.range (2 ^ (m + 1)),
          signF m (x : ℤ) * signF m (a * (x : ℤ) + w) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have harg : a * (x : ℤ) + (w + 2 ^ m) = (a * (x : ℤ) + w) + 2 ^ m := by ring
    rw [harg, signF_add_pow_flip]
    ring
  unfold corr
  rw [hsum]
  ring

/-- Half-period flip by an odd multiple of the half period. -/
theorem corr_add_half_period_mul_odd (m : ℕ) (a w : ℤ) {t : ℤ} (ht : Odd t) :
    corr m a (w + 2 ^ m * t) = -corr m a w := by
  obtain ⟨r, hr⟩ := ht
  have harg : w + 2 ^ m * t = (w + 2 ^ m) + 2 ^ (m + 1) * r := by
    rw [hr]; ring
  rw [harg, corr_add_period_mul_z, corr_add_half_period]

/-- `3^(2^(r+1)) = 1 + 2^(r+3) * u` with `u` odd (LTE at `2`). -/
theorem three_pow_two_pow (r : ℕ) :
    ∃ u : ℤ, Odd u ∧ (3 : ℤ) ^ (2 ^ (r + 1)) = 1 + 2 ^ (r + 3) * u := by
  induction r with
  | zero =>
    refine ⟨1, by norm_num, by norm_num⟩
  | succ r ih =>
    obtain ⟨u, hu, h3⟩ := ih
    refine ⟨u + 2 ^ (r + 2) * u ^ 2, ?_, ?_⟩
    · have hev : Even (2 ^ (r + 2) * u ^ 2) := by
        rw [show (2 : ℤ) ^ (r + 2) * u ^ 2 = 2 * (2 ^ (r + 1) * u ^ 2) by ring]
        exact even_two_mul _
      exact hu.add_even hev
    · have hpow : (2 : ℕ) ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := by ring
      rw [hpow, show 2 * 2 ^ (r + 1) = 2 ^ (r + 1) * 2 by ring, pow_mul, h3]
      ring

/-- `3^(e + 2^(m-1)) = 3^e + 2^(m+1) * U` with `U` odd, for `m ≥ 2`. -/
theorem three_pow_add_shift {m : ℕ} (hm : 2 ≤ m) (e : ℕ) :
    ∃ U : ℤ, Odd U ∧ (3 : ℤ) ^ (e + 2 ^ (m - 1)) = 3 ^ e + 2 ^ (m + 1) * U := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  obtain ⟨u, hu, h3⟩ := three_pow_two_pow r
  refine ⟨3 ^ e * u, Odd.mul (Odd.pow (by norm_num)) hu, ?_⟩
  have hs : r + 2 - 1 = r + 1 := by omega
  rw [hs, pow_add, h3]
  ring

/-- (i) Shifting the exponent by `2^(m-1)` does not change `corr m`. -/
theorem corr_three_pow_shift {m : ℕ} (hm : 2 ≤ m) (e : ℕ) (w : ℤ) :
    corr m (3 ^ (e + 2 ^ (m - 1))) w = corr m (3 ^ e) w := by
  obtain ⟨U, -, hU⟩ := three_pow_add_shift hm e
  rw [hU, corr_add_period_mul_a]

/-- First sibling value of the level-`m+1` state `(e, z)`. -/
def siblingA (m e : ℕ) (z : ℤ) : ℚ :=
  if Even z then corr m (3 ^ e) (z / 2)
  else corr m (3 ^ (e + 1)) ((3 * z + 1) / 2)

/-- Second sibling value of the level-`m+1` state `(e, z)`. -/
def siblingB (m e : ℕ) (z : ℤ) : ℚ :=
  if Even z then corr m (3 ^ e) ((3 * z + 1 - 3 ^ e) / 2)
  else corr m (3 ^ (e - 1)) ((z - 3 ^ (e - 1)) / 2)

/-- (ii)/(iii), first sibling: unchanged under `e ↦ e + 2^(m-1)`. -/
theorem siblingA_shift {m : ℕ} (hm : 2 ≤ m) (e : ℕ) (z : ℤ) :
    siblingA m (e + 2 ^ (m - 1)) z = siblingA m e z := by
  unfold siblingA
  by_cases hz : Even z <;> simp only [hz, ite_true, ite_false]
  · exact corr_three_pow_shift hm e _
  · have h : e + 2 ^ (m - 1) + 1 = (e + 1) + 2 ^ (m - 1) := by ring
    rw [h]
    exact corr_three_pow_shift hm (e + 1) _

/-- (ii)/(iii), second sibling: sign flip under `e ↦ e + 2^(m-1)`. -/
theorem siblingB_shift {m : ℕ} (hm : 2 ≤ m) {e : ℕ} (he : 1 ≤ e) (z : ℤ) :
    siblingB m (e + 2 ^ (m - 1)) z = -siblingB m e z := by
  unfold siblingB
  by_cases hz : Even z <;> simp only [hz, ite_true, ite_false]
  · obtain ⟨U, hUodd, hU⟩ := three_pow_add_shift hm e
    have harg : (3 * z + 1 - 3 ^ (e + 2 ^ (m - 1))) / 2
        = (3 * z + 1 - 3 ^ e) / 2 + 2 ^ m * (-U) := by
      obtain ⟨t, ht⟩ := hz
      have hodd : Odd ((3 : ℤ) ^ e) := Odd.pow (by norm_num)
      obtain ⟨q, hq⟩ := hodd
      have hc : (2 : ℤ) ^ (m + 1) * U = -2 * (2 ^ m * -U) := by ring
      omega
    rw [harg, corr_three_pow_shift hm e,
      corr_add_half_period_mul_odd m _ _ (Odd.neg hUodd)]
  · have hodd_z : Odd z := Int.not_even_iff_odd.mp hz
    have hexp : e + 2 ^ (m - 1) - 1 = (e - 1) + 2 ^ (m - 1) := by
      have hs : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      omega
    obtain ⟨U, hUodd, hU⟩ := three_pow_add_shift hm (e - 1)
    have harg : (z - 3 ^ (e + 2 ^ (m - 1) - 1)) / 2
        = (z - 3 ^ (e - 1)) / 2 + 2 ^ m * (-U) := by
      rw [hexp]
      obtain ⟨t, ht⟩ := hodd_z
      have hodd : Odd ((3 : ℤ) ^ (e - 1)) := Odd.pow (by norm_num)
      obtain ⟨q, hq⟩ := hodd
      have hc : (2 : ℤ) ^ (m + 1) * U = -2 * (2 ^ m * -U) := by ring
      omega
    rw [harg, hexp, corr_three_pow_shift hm (e - 1),
      corr_add_half_period_mul_odd m _ _ (Odd.neg hUodd)]

/-- Abstract odd-moment cancellation under an involution flipping `B`. -/
theorem sum_odd_moment_eq_zero {ι : Type*} (S : Finset ι) (σ : ι → ι)
    (hσ : ∀ e ∈ S, σ e ∈ S) (hσσ : ∀ e ∈ S, σ (σ e) = e)
    (A B : ι → ℤ → ℚ)
    (hA : ∀ e ∈ S, ∀ z, A (σ e) z = A e z)
    (hB : ∀ e ∈ S, ∀ z, B (σ e) z = -B e z)
    (Z : Finset ℤ) {n j : ℕ} (hodd : Odd (n - j)) :
    ∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j) = 0 := by
  have hreindex : ∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j)
      = ∑ e ∈ S, ∑ z ∈ Z, A (σ e) z ^ j * B (σ e) z ^ (n - j) := by
    refine Finset.sum_bij' (fun e _ => σ e) (fun e _ => σ e) ?_ ?_ ?_ ?_ ?_
    · intro e he; exact hσ e he
    · intro e he; exact hσ e he
    · intro e he; exact hσσ e he
    · intro e he; exact hσσ e he
    · intro e he
      rw [hσσ e he]
  have hneg : ∀ e ∈ S, (∑ z ∈ Z, A (σ e) z ^ j * B (σ e) z ^ (n - j))
      = -∑ z ∈ Z, A e z ^ j * B e z ^ (n - j) := by
    intro e he
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [hA e he z, hB e he z, hodd.neg_pow]
    ring
  have hself : (∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j))
      = -∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j) := by
    calc (∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j))
        = ∑ e ∈ S, ∑ z ∈ Z, A (σ e) z ^ j * B (σ e) z ^ (n - j) := hreindex
      _ = ∑ e ∈ S, (-∑ z ∈ Z, A e z ^ j * B e z ^ (n - j)) :=
          Finset.sum_congr rfl hneg
      _ = -∑ e ∈ S, ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j) :=
          Finset.sum_neg_distrib (fun e => ∑ z ∈ Z, A e z ^ j * B e z ^ (n - j))
  linarith

/-- Corollary: odd sibling moments vanish over any finite exponent set
paired by an involution moving each exponent by `±2^(m-1)`. -/
theorem sibling_odd_moment_eq_zero {m : ℕ} (hm : 2 ≤ m)
    (S : Finset ℕ) (σ : ℕ → ℕ)
    (hσ : ∀ e ∈ S, σ e ∈ S) (hσσ : ∀ e ∈ S, σ (σ e) = e)
    (hpair : ∀ e ∈ S, 1 ≤ e ∧ 1 ≤ σ e ∧
      (σ e = e + 2 ^ (m - 1) ∨ e = σ e + 2 ^ (m - 1)))
    (Z : Finset ℤ) {n j : ℕ} (hodd : Odd (n - j)) :
    ∑ e ∈ S, ∑ z ∈ Z, siblingA m e z ^ j * siblingB m e z ^ (n - j) = 0 := by
  refine sum_odd_moment_eq_zero S σ hσ hσσ _ _ ?_ ?_ Z hodd
  · intro e he z
    obtain ⟨-, -, hcase⟩ := hpair e he
    rcases hcase with h | h
    · rw [h]; exact siblingA_shift hm e z
    · calc siblingA m (σ e) z = siblingA m (σ e + 2 ^ (m - 1)) z :=
            (siblingA_shift hm (σ e) z).symm
          _ = siblingA m e z := by rw [← h]
  · intro e he z
    obtain ⟨he1, hσ1, hcase⟩ := hpair e he
    rcases hcase with h | h
    · rw [h]; exact siblingB_shift hm he1 z
    · have hflip := siblingB_shift hm hσ1 z
      rw [← h] at hflip
      rw [hflip, neg_neg]

end SiblingSignSymmetry
