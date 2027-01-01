import Collatz.Community.Ledger.RamanujanPrimePower

/-!
# Path-pair formula, exact form (n-04247b0495, eq. (1))

Write `ψ = ZMod.stdAddChar` on `ZMod 3^(s+1)` and `N = 2·3^s`. Set
`rho3 s a = 1` if `a = 0`, `rho3 s a = -1/2` if `3a = 0` but `a ≠ 0`, and `rho3 s a = 0` otherwise.

* `mean_two_pow` : `(1/N) ∑_{r<N} ψ(2^r a) = rho3 s a`.
* `mean_two_pow_unit` : for any unit `u`, the mean at `u·a` equals the mean at `a`. Since 2 is a
  unit, this is the statement that a dyadic numerator `a/2^m` has the same mean as `a`.
* `path_pair_mean` (finite path family) and `path_pair_mean_tsum` (countable family with
  absolutely summable weights) give
  `(1/N) ∑_{r<N} ∑_I w_I ψ(2^r A'_I) = ∑_I w_I rho3 s (A'_I)`.
  With `w_I = w_{I}w_{J}` and `A'_I = u + 3 D_s^H` reduced mod `3^(s+1)`, this is eq. (1):
  `E_s(H,u) = E[ρ_s(u + 3 D_s^H)]`.
-/

open Finset

namespace RamanujanPathPairMean

open RamanujanPrimePower

/-- The Ramanujan weight `ρ` on `ZMod 3^(s+1)`. -/
noncomputable def rho3 (s : ℕ) (a : ZMod (3 ^ (s + 1))) : ℂ :=
  if a = 0 then 1 else if (3 : ZMod (3 ^ (s + 1))) * a = 0 then -1 / 2 else 0

theorem mean_two_pow (s : ℕ) (a : ZMod (3 ^ (s + 1))) :
    (1 / ((2 * 3 ^ s : ℕ) : ℂ)) *
        ∑ r ∈ range (2 * 3 ^ s), ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * a)
      = rho3 s a := by
  rw [sum_two_pow_eq_units, ramanujan_primePow (p := 3) s a]
  unfold rho3
  have h3 : ((3 : ℂ) ^ s) ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : ((3 : ℕ) : ZMod (3 ^ (s + 1))) = 3 := by norm_num
  rw [e]
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem rho3_unit (s : ℕ) (u : (ZMod (3 ^ (s + 1)))ˣ) (a : ZMod (3 ^ (s + 1))) :
    rho3 s ((u : ZMod (3 ^ (s + 1))) * a) = rho3 s a := by
  unfold rho3
  have h1 : ((u : ZMod (3 ^ (s + 1))) * a = 0) ↔ a = 0 := Units.mul_right_eq_zero u
  have h2 : ((3 : ZMod (3 ^ (s + 1))) * ((u : ZMod (3 ^ (s + 1))) * a) = 0) ↔
      (3 : ZMod (3 ^ (s + 1))) * a = 0 := by
    rw [mul_left_comm]; exact Units.mul_right_eq_zero u
  simp only [h1, h2]

theorem mean_two_pow_unit (s : ℕ) (u : (ZMod (3 ^ (s + 1)))ˣ) (a : ZMod (3 ^ (s + 1))) :
    (1 / ((2 * 3 ^ s : ℕ) : ℂ)) *
        ∑ r ∈ range (2 * 3 ^ s),
          ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * ((u : ZMod (3 ^ (s + 1))) * a))
      = (1 / ((2 * 3 ^ s : ℕ) : ℂ)) *
        ∑ r ∈ range (2 * 3 ^ s), ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * a) := by
  rw [mean_two_pow, mean_two_pow, rho3_unit]

/-- **Path-pair formula, finite family.** -/
theorem path_pair_mean {ι : Type*} (t : Finset ι) (s : ℕ) (w : ι → ℂ)
    (A : ι → ZMod (3 ^ (s + 1))) :
    (1 / ((2 * 3 ^ s : ℕ) : ℂ)) *
        ∑ r ∈ range (2 * 3 ^ s), ∑ i ∈ t,
          w i * ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * A i)
      = ∑ i ∈ t, w i * rho3 s (A i) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, ← mean_two_pow]
  ring

/-- **Path-pair formula, countable family with absolutely summable weights.** -/
theorem path_pair_mean_tsum {ι : Type*} (s : ℕ) (w : ι → ℂ)
    (hw : Summable fun i => ‖w i‖) (A : ι → ZMod (3 ^ (s + 1))) :
    (1 / ((2 * 3 ^ s : ℕ) : ℂ)) *
        ∑ r ∈ range (2 * 3 ^ s), ∑' i,
          w i * ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * A i)
      = ∑' i, w i * rho3 s (A i) := by
  have hs : ∀ r ∈ range (2 * 3 ^ s),
      Summable fun i => w i * ZMod.stdAddChar ((2 : ZMod (3 ^ (s + 1))) ^ r * A i) := by
    intro r _
    refine Summable.of_norm_bounded hw (fun i => ?_)
    rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  rw [← Summable.tsum_finsetSum hs, ← Summable.tsum_mul_left]
  · congr 1
    funext i
    rw [← Finset.mul_sum, ← mean_two_pow]
    ring
  · exact summable_sum hs

end RamanujanPathPairMean
