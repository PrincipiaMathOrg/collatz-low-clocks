import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.PhysicalFirstClockRay

open Function
open scoped BigOperators

private theorem affine_tail {x y u v k : ℕ} (h : x + u*k = y + v*k)
    (hx : x < k) (hy : y < k) (m : ℕ) : x + u*m = y + v*m := by
  have hs : u = v := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with huv | hvu
    · have hmul := Nat.mul_le_mul_right k (show u+1 ≤ v from huv)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · have hmul := Nat.mul_le_mul_right k (show v+1 ≤ u from hvu)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  subst v
  have he : x = y := by omega
  rw [he]

/-- A common clock valid on an affine ray admits a cofinal dyadic subray on which the
first common clock is constant. The two affine arms need not have the same slope. -/
theorem first_clock_on_refinement (a b c e t : ℕ)
    (h : ∀ n, (shortcutStep^[t]) (a*n+b) = (shortcutStep^[t]) (c*n+e)) :
    ∃ T ≤ t, ∃ s : ℕ, ∀ n : ℕ,
      let k := 2^t*(n+s)
      (shortcutStep^[T]) (a*k+b) = (shortcutStep^[T]) (c*k+e) ∧
      ∀ j < T, (shortcutStep^[j]) (a*k+b) ≠ (shortcutStep^[j]) (c*k+e) := by
  classical
  let Q (j : ℕ) := ∀ n : ℕ,
    (shortcutStep^[j]) (a*(2^t*n)+b) = (shortcutStep^[j]) (c*(2^t*n)+e)
  have ex : ∃ j, Q j := ⟨t, fun n => h (2^t*n)⟩
  let T := Nat.find ex
  have hT : T ≤ t := Nat.find_min' ex (fun n => h (2^t*n))
  let s := (∑ j ∈ Finset.range t, ((shortcutStep^[j]) b + (shortcutStep^[j]) e)) + 1
  refine ⟨T, hT, s, fun n => ⟨Nat.find_spec ex (n+s), ?_⟩⟩
  intro j hj eqn
  have hjt : j < t := lt_of_lt_of_le hj hT
  have hm : (shortcutStep^[j]) b + (shortcutStep^[j]) e ≤ s - 1 := by
    dsimp [s]
    exact Finset.single_le_sum (f := fun i => (shortcutStep^[i]) b + (shortcutStep^[i]) e)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjt)
  have affine (u v m : ℕ) :
      (shortcutStep^[j]) (u*(2^t*m)+v) =
        (shortcutStep^[j]) v + (shortcutSlope j v * (u*2^(t-j))) * m := by
    have hpow : (2 : ℕ)^t = 2^j * 2^(t-j) := by
      rw [← pow_add, Nat.add_sub_of_le hjt.le]
    rw [show u*(2^t*m)+v = v + 2^j*((u*2^(t-j))*m) by rw [hpow]; ring]
    simpa only [Nat.mul_assoc] using shortcutIterate_add_pow j v ((u*2^(t-j))*m)
  apply Nat.find_min ex hj
  intro m
  rw [affine, affine]
  have eqn' : (shortcutStep^[j]) b + (shortcutSlope j b * (a*2^(t-j))) * (n+s) =
      (shortcutStep^[j]) e + (shortcutSlope j e * (c*2^(t-j))) * (n+s) := by
    rw [affine, affine] at eqn
    exact eqn
  exact affine_tail eqn' (by omega) (by omega) m

#print axioms first_clock_on_refinement

end CollatzConjecture.PhysicalFirstClockRay
