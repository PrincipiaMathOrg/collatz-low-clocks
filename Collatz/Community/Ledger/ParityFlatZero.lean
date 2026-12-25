import Mathlib
import Collatz.Community.Ledger.ParityWindow

/-! # (FL) at `e ≡ 0` from (G): `E_z|A_k(z)| ≥ c/k²`

`A_k(z) = E_y F_k(y) F_k(y+z)` is the autocorrelation of the parity function
`F_k(x) = (-1)^{T^k x}` on `ℤ/2^{k+1}` (`C_k(0, ·)` of n-0612042719), and `EA k = E_z |A_k(z)|`.

* `Ak_zero`, `Ak_abs_le`: `A_k(0) = 1 ≥ |A_k(z)|`, so `Φ_k(0) = sup|A_k| / E|A_k| = 1/EA k`.
* `coef_mul_conj`: `|c_l|² = E_z A_k(z) e(-lz/2^{k+1})`; `coef_sq_le`: `|c_l|² ≤ E_z|A_k(z)|`
  (n-bf9fa0fc92 §1).
* **`flat_zero_of_G`**: under the hypotheses of `ParityWindow.coef_lower_of_G` (`Z_k → G`,
  `G` summable, (G): `Σ G ≠ 0`), `E_z|A_k(z)| ≥ c/k²` for all large `k`, i.e. `Φ_k(0) ≤ k²/c`.
-/

namespace CollatzConjecture.ParityFlatZero
open Real Finset Filter Topology CollatzConjecture.RealPlaceFourier CollatzConjecture.RealPlaceDplus
open CollatzConjecture.RealPlaceDminus CollatzConjecture.ParitySpectrum CollatzConjecture.ParityWindow

/-! ### Flatness at `e ≡ 0`: the autocorrelation -/

/-- `A_k(z) = 2^{-(k+1)} Σ_{y < 2^{k+1}} F_k(y) F_k(y+z)`, the autocorrelation of the parity
function (`C_k(0, z)` of n-0612042719). -/
noncomputable def Ak (k z : ℕ) : ℝ :=
  (1 / 2 ^ (k + 1) : ℝ) * ∑ y ∈ Finset.range (2 ^ (k + 1)), Fk k y * Fk k (y + z)

lemma Fk_sq (k x : ℕ) : Fk k x * Fk k x = 1 := by unfold Fk; split_ifs <;> norm_num

lemma Fk_abs (k x : ℕ) : |Fk k x| = 1 := by unfold Fk; split_ifs <;> norm_num

lemma Ak_zero (k : ℕ) : Ak k 0 = 1 := by
  unfold Ak; simp only [add_zero, Fk_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; field_simp

lemma Ak_abs_le (k z : ℕ) : |Ak k z| ≤ 1 := by
  unfold Ak
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ (k + 1))]
  calc 1 / 2 ^ (k + 1) * |∑ y ∈ Finset.range (2 ^ (k + 1)), Fk k y * Fk k (y + z)|
      ≤ 1 / 2 ^ (k + 1) * ∑ y ∈ Finset.range (2 ^ (k + 1)), |Fk k y * Fk k (y + z)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = 1 := by
        simp only [abs_mul, Fk_abs, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp

/-- `E_z |A_k(z)|`. -/
noncomputable def EA (k : ℕ) : ℝ := (1 / 2 ^ (k + 1) : ℝ) * ∑ z ∈ Finset.range (2 ^ (k + 1)), |Ak k z|

lemma sum_rot (M : ℕ) (H : ℕ → ℂ) :
    ∑ z ∈ Finset.range (M + 1), H ((z + 1) % (M + 1)) = ∑ z ∈ Finset.range (M + 1), H z := by
  rw [Finset.sum_range_succ, Nat.mod_self, Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_range] at hz
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `z ↦ (y + z) mod N` permutes `{0, …, N-1}`. -/
lemma sum_shift_mod (N : ℕ) (hN : 0 < N) (y : ℕ) (G : ℕ → ℂ) :
    ∑ z ∈ Finset.range N, G ((y + z) % N) = ∑ x ∈ Finset.range N, G x := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  induction y with
  | zero =>
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_range] at hz; rw [zero_add, Nat.mod_eq_of_lt hz]
  | succ y ih =>
    rw [← ih, ← sum_rot M (fun w => G ((y + w) % (M + 1)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [Nat.add_mod y ((z + 1) % (M + 1)), Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring

/-- `c_l · conj c_l = E_z A_k(z) e(-lz/Q)` (with `ce = e^{-2πi·}`). -/
theorem coef_mul_conj (k : ℕ) (l : ℤ) : coef k l * (starRingEnd ℂ) (coef k l) =
    (1 / 2 ^ (k + 1) : ℂ) * ∑ z ∈ Finset.range (2 ^ (k + 1)), ((Ak k z : ℝ) : ℂ) * ce ((l : ℝ) * z / 2 ^ (k + 1)) := by
  set N := 2 ^ (k + 1) with hN
  have hN0 : 0 < N := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold coef Ak
  rw [map_mul, map_sum]
  simp only [map_mul, Complex.conj_ofReal, conj_ce, map_div₀, map_one, map_pow, map_ofNat]
  rw [show (1 / (2 : ℂ) ^ (k + 1)) * (∑ x ∈ Finset.range (2 ^ (k + 1)), (Fk k x : ℂ) * ce ((l : ℝ) * x / 2 ^ (k + 1))) *
      ((1 / (2 : ℂ) ^ (k + 1)) * ∑ y ∈ Finset.range (2 ^ (k + 1)), (Fk k y : ℂ) * ce (-((l : ℝ) * y / 2 ^ (k + 1)))) =
      (1 / (2 : ℂ) ^ (k + 1)) * ((1 / (2 : ℂ) ^ (k + 1)) * ∑ y ∈ Finset.range (2 ^ (k + 1)),
        ∑ x ∈ Finset.range (2 ^ (k + 1)), ((Fk k x : ℂ) * ce ((l : ℝ) * x / 2 ^ (k + 1))) *
          ((Fk k y : ℂ) * ce (-((l : ℝ) * y / 2 ^ (k + 1))))) by
    rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.sum_comm, mul_assoc]]
  congr 1
  have hR : ∀ z ∈ Finset.range (2 ^ (k + 1)), (((1 / 2 ^ (k + 1) : ℝ) * ∑ y ∈ Finset.range (2 ^ (k + 1)),
      Fk k y * Fk k (y + z) : ℝ) : ℂ) * ce ((l : ℝ) * z / 2 ^ (k + 1)) =
      (1 / (2 : ℂ) ^ (k + 1)) * ∑ y ∈ Finset.range (2 ^ (k + 1)),
        (Fk k y : ℂ) * (Fk k (y + z) : ℂ) * ce ((l : ℝ) * z / 2 ^ (k + 1)) := by
    intro z _; push_cast; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl hR, ← Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sum_shift_mod N hN0 y (fun x => (Fk k x : ℂ) * ce ((l : ℝ) * x / 2 ^ (k + 1)) *
    ((Fk k y : ℂ) * ce (-((l : ℝ) * y / 2 ^ (k + 1)))))]
  refine Finset.sum_congr rfl fun z _ => ?_
  show (Fk k ((y + z) % N) : ℂ) * ce ((l : ℝ) * (((y + z) % N : ℕ) : ℝ) / 2 ^ (k + 1)) *
    ((Fk k y : ℂ) * ce (-((l : ℝ) * y / 2 ^ (k + 1)))) = _
  rw [← Fk_mod k (y + z)]
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, q = (y + z) / N := ⟨_, rfl⟩
  have hq : (((y + z) % N : ℕ) : ℝ) = (y : ℝ) + z - N * (q : ℝ) := by
    have := Nat.mod_add_div (y + z) N
    rw [← hqd] at this
    have h' : (((y + z) % N : ℕ) : ℝ) + N * (q : ℝ) = y + z := by exact_mod_cast this
    linarith
  have hce : ce ((l : ℝ) * (((y + z) % N : ℕ) : ℝ) / 2 ^ (k + 1)) * ce (-((l : ℝ) * y / 2 ^ (k + 1))) =
      ce ((l : ℝ) * z / 2 ^ (k + 1)) := by
    rw [← ce_add, hq]
    have : (l : ℝ) * ((y : ℝ) + z - N * (q : ℝ)) / 2 ^ (k + 1) + -((l : ℝ) * y / 2 ^ (k + 1)) =
        (l : ℝ) * z / 2 ^ (k + 1) + ((-(l * (q : ℤ)) : ℤ) : ℝ) := by
      have hNr' : (N : ℝ) = 2 ^ (k + 1) := by rw [hN]; push_cast; ring
      rw [hNr']; push_cast; field_simp; ring
    rw [this, ce_add, ce_int, mul_one]
  calc (Fk k (y + z) : ℂ) * ce ((l : ℝ) * (((y + z) % N : ℕ) : ℝ) / 2 ^ (k + 1)) *
        ((Fk k y : ℂ) * ce (-((l : ℝ) * y / 2 ^ (k + 1))))
      = (Fk k y : ℂ) * (Fk k (y + z) : ℂ) *
          (ce ((l : ℝ) * (((y + z) % N : ℕ) : ℝ) / 2 ^ (k + 1)) * ce (-((l : ℝ) * y / 2 ^ (k + 1)))) := by ring
    _ = _ := by rw [hce]

/-- **`|c_l|² ≤ E_z |A_k(z)|`** (n-bf9fa0fc92 §1). -/
theorem coef_sq_le (k : ℕ) (l : ℤ) : ‖coef k l‖ ^ 2 ≤ EA k := by
  have h := congrArg norm (coef_mul_conj k l)
  rw [norm_mul, Complex.norm_conj, ← sq] at h
  rw [h, norm_mul, EA]
  have h1 : ‖(1 / 2 ^ (k + 1) : ℂ)‖ = (1 / 2 ^ (k + 1) : ℝ) := by
    rw [norm_div, norm_one, norm_pow]; simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)) (by positivity)
  rw [norm_mul, norm_ce, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **(FL) at `e ≡ 0` from (G).** Under the hypotheses of `coef_lower_of_G`, `E_z|A_k(z)| ≥ c/k²`
for all large `k`. Since `A_k(0) = 1 = sup_z |A_k(z)|` (`Ak_zero`, `Ak_abs_le`), this says
`Φ_k(0) = sup|A_k| / E|A_k| ≤ k²/c`, polynomial in `k` (n-0612042719 §3). -/
theorem flat_zero_of_G (g : ℤ → ℂ) (hconv : ∀ t, Tendsto (fun k : ℕ => Z k t) atTop (𝓝 (g t)))
    (hsum : Summable g) (hne : ∑' t, g t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c / (k : ℝ) ^ 2 ≤ EA k := by
  obtain ⟨c, hc, hev⟩ := coef_lower_of_G g hconv hsum hne
  refine ⟨c ^ 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with k ⟨l, hl⟩ hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (c / k) ^ 2 ≤ ‖coef k l‖ ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  calc c ^ 2 / (k : ℝ) ^ 2 = (c / k) ^ 2 := by ring
    _ ≤ ‖coef k l‖ ^ 2 := h2
    _ ≤ EA k := coef_sq_le k l

end CollatzConjecture.ParityFlatZero
