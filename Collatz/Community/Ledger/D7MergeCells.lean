import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Ledger.OddMergerObstruction

/-! # D7 merge cells: clocks must agree on a class; the clock-29 state `g = 27f - 4`
(part lean-a3d4b22cd5b2)

Let `D w = 15825768363154 + 95105071448064 w`, where the slope is `2^29 * 3^11`, and let
`G w = 9 D w - 1`.

* `equal_clocks` (general slope form): take an affine arm `A + M k` and its gate `9(A + M k) - 1`.
  If `2^i ∣ M` and `2^j ∣ M` (fixed parity words) and `T^i (A+Mk) = T^j (9(A+Mk)-1)` for **every**
  `k`, then `i = j` and `oddCount_i A = oddCount_j (9A-1) + 2`. The proof compares slopes:
  `3^{o1}/2^i = 9 * 3^{o2}/2^j`.
* `independent_clocks_impossible`: specialises this to `D` on a class `w = r + 2^s u`, for clocks
  `i, j ≤ 29 + s`. So a merge with independent clocks `i ≠ j` can only happen at isolated `w`, never
  on a whole residue class.
* `clock29`: `T^29 (D w) = 15665706554 + 3^23 w` and `T^29 (G w) = 422974076954 + 3^26 w`, and
  `clock29_state`: the second equals `27 * first - 4`.
* `clock33_state`: on `w = 16 m`, four more steps (parities `0,1,0,0` on both arms) give
  `T^33 (D w) = 2937319979 + 3^24 m` and `T^33 (G w) = 79307639429 + 3^27 m = 27 * T^33 (D w) - 4`.
  This is the same `g = 27f - 4` state again.
* `merge39`: on `w = 246 + 1024 u`, `T^39 (D w) = T^39 (G w) = 1833169827674 + 3^27 u`, an
  equal-clock merge whose odd counts are `16 = 14 + 2`. -/

namespace CollatzConjecture.D7MergeCells

open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

private theorem clocks {o1 o2 i j : ℕ} (e : 3^o1*2^j = 3^(o2+2)*2^i) : i = j ∧ o1 = o2+2 := by
  have odd : ∀ n, (3:ℕ)^n % 2 = 1 := fun n => Nat.odd_iff.mp (Odd.pow (by decide))
  have ij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exfalso
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e' : (3^o1*2^d*2)*2^i = 3^(o2+2)*2^i := by rw [← e]; ring
      have e'' := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i) e'
      have h1 := odd (o2+2)
      rw [← e''] at h1
      omega
    · exact h
    · exfalso
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e' : 3^o1*2^j = (3^(o2+2)*2^d*2)*2^j := by rw [e]; ring
      have e'' := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) e'
      have h1 := odd o1
      rw [e''] at h1
      omega
  subst ij
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i) e)⟩

/-- Equal clocks on a class: an affine identity between an arm and its gate forces `i = j`
and two extra odd steps on the arm. -/
theorem equal_clocks {A M i j : ℕ} (hA : 0 < A) (hM : 0 < M) (hi : 2^i ∣ M) (hj : 2^j ∣ M)
    (h : ∀ k, shortcutStep^[i] (A+M*k) = shortcutStep^[j] (9*(A+M*k)-1)) :
    i = j ∧ shortcutOddCount i A = shortcutOddCount j (9*A-1) + 2 := by
  let f : Form := ⟨A, M⟩
  have hj9 : 2^j ∣ (upper f).slope := Dvd.dvd.mul_left hj 9
  have e : ∀ k, value (endpoint f i) k = value (endpoint (upper f) j) k := fun k => by
    rw [← endpoint_value f i k hi, ← endpoint_value (upper f) j k hj9, upper_value f k hA]
    exact h k
  have s : (endpoint f i).slope = (endpoint (upper f) j).slope := by
    have a := e 0
    have b := e 1
    unfold value at a b
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at a b
    omega
  change shortcutSlope i A * (M/2^i) = shortcutSlope j (9*A-1) * (9*M/2^j) at s
  rw [shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow] at s
  generalize shortcutOddCount i A = o1 at s ⊢
  generalize shortcutOddCount j (9*A-1) = o2 at s ⊢
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have qa : M/2^i = a := by rw [ha, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
  have qb : 9*M/2^j = 9*b := by
    rw [hb, show 9*(2^j*b) = 2^j*(9*b) by ring, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  rw [qa, qb] at s
  have key : 3^o1*2^j*M = 3^(o2+2)*2^i*M := by
    calc 3^o1*2^j*M = 3^o1*2^j*(2^i*a) := by rw [← ha]
      _ = (3^o1*a)*(2^i*2^j) := by ring
      _ = (3^o2*(9*b))*(2^i*2^j) := by rw [s]
      _ = 3^(o2+2)*2^i*(2^j*b) := by ring
      _ = 3^(o2+2)*2^i*M := by rw [← hb]
  exact clocks (Nat.eq_of_mul_eq_mul_right hM key)

def D (w : ℕ) : ℕ := 15825768363154+95105071448064*w

def Dform : Form := ⟨15825768363154, 95105071448064⟩

private theorem D_value (w : ℕ) : D w = value Dform w := rfl

/-- Independent clocks never merge `D` with its gate on a whole residue class `w ≡ r (mod 2^s)`. -/
theorem independent_clocks_impossible {r s i j : ℕ} (hi : i ≤ 29+s) (hj : j ≤ 29+s)
    (h : ∀ u, shortcutStep^[i] (D (r+2^s*u)) = shortcutStep^[j] (9*D (r+2^s*u)-1)) :
    i = j ∧ shortcutOddCount i (D r) = shortcutOddCount j (9*D r-1) + 2 := by
  have hD : ∀ u, D (r+2^s*u) = D r + 95105071448064*2^s*u := fun u => by unfold D; ring
  have hM : 95105071448064*2^s = 2^(29+s)*177147 := by rw [pow_add]; ring
  have dvd : ∀ k, k ≤ 29+s → 2^k ∣ 95105071448064*2^s := fun k hk => by
    rw [hM]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 hk) _
  refine equal_clocks (by unfold D; omega) (by positivity) (dvd i hi) (dvd j hj) (fun u => ?_)
  rw [← hD u]
  exact h u

private theorem gate_value (w : ℕ) : 9*D w-1 = value (upper Dform) w := by
  rw [D_value, upper_value Dform w (by decide)]

theorem clock29 (w : ℕ) :
    shortcutStep^[29] (D w) = 15665706554+3^23*w ∧
      shortcutStep^[29] (9*D w-1) = 422974076954+3^26*w := by
  have lo : endpoint Dform 29 = ⟨15665706554, 3^23⟩ := by decide +kernel
  have hi : endpoint (upper Dform) 29 = ⟨422974076954, 3^26⟩ := by decide +kernel
  constructor
  · rw [D_value, endpoint_value Dform 29 w (by decide +kernel), lo]; rfl
  · rw [gate_value, endpoint_value (upper Dform) 29 w (by decide +kernel), hi]; rfl

theorem clock29_state (w : ℕ) :
    shortcutStep^[29] (9*D w-1) = 27*shortcutStep^[29] (D w)-4 := by
  rw [(clock29 w).1, (clock29 w).2]
  simp only [Nat.reducePow]
  omega

theorem clock33_state (m : ℕ) :
    shortcutStep^[33] (D (16*m)) = 2937319979+3^24*m ∧
      shortcutStep^[33] (9*D (16*m)-1) = 79307639429+3^27*m ∧
      shortcutStep^[33] (9*D (16*m)-1) = 27*shortcutStep^[33] (D (16*m))-4 := by
  let F : Form := ⟨15825768363154, 95105071448064*16⟩
  have hv : ∀ m, D (16*m) = value F m := fun m => by unfold D value; ring
  have hpos : 0 < F.constant := by decide
  have lo : endpoint F 33 = ⟨2937319979, 3^24⟩ := by decide +kernel
  have hi : endpoint (upper F) 33 = ⟨79307639429, 3^27⟩ := by decide +kernel
  have a : shortcutStep^[33] (D (16*m)) = 2937319979+3^24*m := by
    rw [hv, endpoint_value F 33 m (by decide +kernel), lo]; rfl
  have b : shortcutStep^[33] (9*D (16*m)-1) = 79307639429+3^27*m := by
    rw [hv, ← upper_value F m hpos, endpoint_value (upper F) 33 m (by decide +kernel), hi]; rfl
  refine ⟨a, b, ?_⟩
  rw [a, b]
  simp only [Nat.reducePow]
  omega

theorem merge39 (u : ℕ) :
    shortcutStep^[39] (D (246+1024*u)) = 1833169827674+3^27*u ∧
      shortcutStep^[39] (9*D (246+1024*u)-1) = 1833169827674+3^27*u := by
  let F : Form := ⟨15825768363154+95105071448064*246, 95105071448064*1024⟩
  have hv : D (246+1024*u) = value F u := by unfold D value; ring
  have hpos : 0 < F.constant := by decide
  have lo : endpoint F 39 = ⟨1833169827674, 3^27⟩ := by decide +kernel
  have hi : endpoint (upper F) 39 = ⟨1833169827674, 3^27⟩ := by decide +kernel
  constructor
  · rw [hv, endpoint_value F 39 u (by decide +kernel), lo]; rfl
  · rw [hv, ← upper_value F u hpos, endpoint_value (upper F) 39 u (by decide +kernel), hi]; rfl

theorem merge39_odd_counts :
    shortcutOddCount 39 (D 246) = 16 ∧ shortcutOddCount 39 (9*D 246-1) = 14 := by
  decide +kernel

#print axioms equal_clocks
#print axioms independent_clocks_impossible
#print axioms clock29_state
#print axioms clock33_state
#print axioms merge39
#print axioms merge39_odd_counts
end CollatzConjecture.D7MergeCells
