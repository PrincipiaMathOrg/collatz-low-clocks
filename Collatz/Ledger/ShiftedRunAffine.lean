import Collatz.Ledger.OddRunUnits

/-! # Exact shifted corrections for finite parity segments -/

namespace CollatzConjecture

open Function

/-- Each even input contributes its power of two times the slope of the remaining path. -/
theorem shortcutShiftedCorrection_eq_sum (k x : ℕ) :
    shortcutShiftedCorrection k x =
      ∑ j ∈ Finset.range k, if Even (shortcutStep^[j] x) then
        2 ^ j * shortcutSlope (k - (j + 1)) (shortcutStep^[j + 1] x)
      else 0 := by
  induction k generalizing x with
  | zero => simp [shortcutShiftedCorrection]
  | succ k ih =>
    rw [shortcutShiftedCorrection, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [iterate_zero_apply, pow_zero, one_mul,
      show k + 1 - (0 + 1) = k by omega]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show k + 1 - (j + 1 + 1) = k - (j + 1) by omega, pow_succ]
    by_cases he : Even (shortcutStep^[j] (shortcutStep x))
    · simp [iterate_succ_apply, he, Nat.mul_right_comm]
      exact Nat.mul_comm _ _
    · simp [iterate_succ_apply, he]

/-- Appending a block propagates the first correction by the second block's slope. -/
theorem shortcutShiftedCorrection_add (i f x : ℕ) :
    shortcutShiftedCorrection (i + f) x =
      shortcutSlope f (shortcutStep^[i] x) * shortcutShiftedCorrection i x +
        2 ^ i * shortcutShiftedCorrection f (shortcutStep^[i] x) := by
  let y := shortcutStep^[i] x
  have hy : shortcutStep^[i + f] x = shortcutStep^[f] y := by
    rw [Nat.add_comm i f, iterate_add_apply]
  have ha := shortcutShifted_affine (i + f) x
  rw [hy, pow_add, shortcutSlope_add] at ha
  change (2 ^ i * 2 ^ f) * (shortcutStep^[f] y + 1) =
    (shortcutSlope i x * shortcutSlope f y) * (x + 1) +
      shortcutShiftedCorrection (i + f) x at ha
  have hb : (2 ^ i * 2 ^ f) * (shortcutStep^[f] y + 1) =
      (shortcutSlope i x * shortcutSlope f y) * (x + 1) +
        (shortcutSlope f y * shortcutShiftedCorrection i x +
          2 ^ i * shortcutShiftedCorrection f y) := by
    calc
      _ = 2 ^ i * (2 ^ f * (shortcutStep^[f] y + 1)) := by ring
      _ = shortcutSlope f y * (2 ^ i * (y + 1)) +
          2 ^ i * shortcutShiftedCorrection f y := by
        rw [shortcutShifted_affine f y]
        ring
      _ = _ := by
        dsimp only [y]
        rw [shortcutShifted_affine i x]
        ring
  exact Nat.add_left_cancel (ha.symm.trans hb)

private theorem shortcutSlope_of_allEven {f x : ℕ}
    (h : ∀ j < f, Even (shortcutStep^[j] x)) : shortcutSlope f x = 1 := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    have he : Even x := by simpa using h 0 (by omega)
    rw [shortcutSlope, ite_eq_left he, one_mul]
    exact ih fun j hj => by
      simpa only [iterate_succ_apply] using h (j + 1) (by omega)

/-- Consecutive even contributions form the geometric correction of that block. -/
theorem shortcutShiftedCorrection_of_allEven {f x : ℕ}
    (h : ∀ j < f, Even (shortcutStep^[j] x)) :
    shortcutShiftedCorrection f x = 2 ^ f - 1 := by
  induction f generalizing x with
  | zero => simp [shortcutShiftedCorrection]
  | succ f ih =>
    have he : Even x := by simpa using h 0 (by omega)
    have ht : ∀ j < f, Even (shortcutStep^[j] (shortcutStep x)) := by
      intro j hj
      simpa only [iterate_succ_apply] using h (j + 1) (by omega)
    rw [shortcutShiftedCorrection, ite_eq_left he, ih ht, shortcutSlope_of_allEven ht, pow_succ]
    have hp : 0 < (2 : ℕ) ^ f := by positivity
    omega

/-- Repeating the same affine parity word removes its constant term after centering. -/
theorem repeatedShortcutAffine_centered {h k e x : ℕ} {c : ℤ}
    (hw : ∀ j < e, (2 : ℤ) ^ h * (shortcutStep^[h * (j + 1)] x : ℤ) =
      (3 : ℤ) ^ k * (shortcutStep^[h * j] x : ℤ) + c) :
    (2 : ℤ) ^ (h * e) * (((2 : ℤ) ^ h - (3 : ℤ) ^ k) *
        (shortcutStep^[h * e] x : ℤ) - c) =
      (3 : ℤ) ^ (k * e) * (((2 : ℤ) ^ h - (3 : ℤ) ^ k) * x - c) := by
  let D : ℤ := (2 : ℤ) ^ h - (3 : ℤ) ^ k
  induction e with
  | zero => simp
  | succ e ih =>
    have hl := ih (fun j hj => hw j (Nat.lt_succ_of_lt hj))
    have hs : (2 : ℤ) ^ h * (D * (shortcutStep^[h * (e + 1)] x : ℤ) - c) =
        (3 : ℤ) ^ k * (D * (shortcutStep^[h * e] x : ℤ) - c) := by
      dsimp only [D]
      linear_combination ((2 : ℤ) ^ h - (3 : ℤ) ^ k) * hw e (Nat.lt_succ_self e)
    change _ * (D * _ - c) = _ * (D * _ - c)
    change _ * (D * _ - c) = _ * (D * _ - c) at hl
    rw [Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    linear_combination ((2 : ℤ) ^ (h * e)) * hs + ((3 : ℤ) ^ k) * hl

/-- The repeated word consumes dyadic divisibility of the centered integer at its entrance. -/
theorem repeatedShortcutAffine_two_pow_dvd {h k e x : ℕ} {c : ℤ}
    (hw : ∀ j < e, (2 : ℤ) ^ h * (shortcutStep^[h * (j + 1)] x : ℤ) =
      (3 : ℤ) ^ k * (shortcutStep^[h * j] x : ℤ) + c) :
    (2 : ℤ) ^ (h * e) ∣ ((2 : ℤ) ^ h - (3 : ℤ) ^ k) * x - c := by
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hp : IsCoprime ((2 : ℤ) ^ (h * e)) ((3 : ℤ) ^ (k * e)) :=
    hc.pow_left.pow_right
  apply hp.dvd_of_dvd_mul_left
  rw [← repeatedShortcutAffine_centered hw]
  exact dvd_mul_right _ _

/-- Each change of center contributes an integer weighted by its dyadic and ternary clocks. -/
theorem affinePacket_centers_telescope (n K : ℕ) (t k : ℕ → ℕ) (z c : ℕ → ℤ)
    (ht : Monotone t) (hk : Monotone k) (hK : k (n + 1) ≤ K)
    (hstep : ∀ i ≤ n, (2 : ℤ) ^ (t (i + 1) - t i) * (z (i + 1) - c i) =
      (3 : ℤ) ^ (k (i + 1) - k i) * (z i - c i)) :
    let E := fun i => (2 : ℤ) ^ t i * (3 : ℤ) ^ (K - k i)
    E (n + 1) * (z (n + 1) - c n) =
      E 0 * (z 0 - c 0) + ∑ i ∈ Finset.range n, E (i + 1) * (c i - c (i + 1)) := by
  let E := fun i => (2 : ℤ) ^ t i * (3 : ℤ) ^ (K - k i)
  have hweighted (i) (hi : i ≤ n) : E (i + 1) * (z (i + 1) - c i) =
      E i * (z i - c i) := by
    have hti : t i + (t (i + 1) - t i) = t (i + 1) :=
      Nat.add_sub_of_le (ht (Nat.le_succ i))
    have hki : k i ≤ k (i + 1) := hk (Nat.le_succ i)
    have hkiK : k (i + 1) ≤ K := (hk (show i + 1 ≤ n + 1 by omega)).trans hK
    have hkadd : K - k (i + 1) + (k (i + 1) - k i) = K - k i := by omega
    have hp : (2 : ℤ) ^ t (i + 1) = 2 ^ t i * 2 ^ (t (i + 1) - t i) := by
      rw [← pow_add, hti]
    have hq : (3 : ℤ) ^ (K - k (i + 1)) * 3 ^ (k (i + 1) - k i) = 3 ^ (K - k i) := by
      rw [← pow_add, hkadd]
    calc
      E (i + 1) * (z (i + 1) - c i) =
          (2 ^ t i * 3 ^ (K - k (i + 1))) *
            (2 ^ (t (i + 1) - t i) * (z (i + 1) - c i)) := by
        dsimp only [E]
        rw [hp]
        ring
      _ = E i * (z i - c i) := by
        rw [hstep i hi]
        dsimp only [E]
        rw [← hq]
        ring
  have hsum (m) (hm : m ≤ n) : E (m + 1) * (z (m + 1) - c m) =
      E 0 * (z 0 - c 0) + ∑ i ∈ Finset.range m, E (i + 1) * (c i - c (i + 1)) := by
    induction m with
    | zero => simpa using hweighted 0 hm
    | succ m ih =>
      rw [hweighted (m + 1) hm, Finset.sum_range_succ]
      linear_combination ih (by omega)
  exact hsum n le_rfl

#print axioms shortcutShiftedCorrection_eq_sum
#print axioms shortcutShiftedCorrection_add
#print axioms shortcutShiftedCorrection_of_allEven
#print axioms repeatedShortcutAffine_centered
#print axioms repeatedShortcutAffine_two_pow_dvd
#print axioms affinePacket_centers_telescope

end CollatzConjecture
