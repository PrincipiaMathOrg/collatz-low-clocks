import Mathlib
import Collatz.Community.Ledger.TimeWindowCertificate

/-!
# The time-window theorem without a coefficient hypothesis (tw-general §1)

The landed `TimeWindowCertificate` (lean-37) proves TW under the hypothesis that the top window
coefficient is prime to 3 (`Nint_ne_zero`). Here that hypothesis is removed: for every word with
positive letters, `K ≥ 2` and `gcd(S, K) = 1`, every admissible window integer is nonzero.

Notation: `K = |w|`, `S = Σ w`, `c_i = G.coeff (d_i)` with `G = defectPoly w sh`, and `σ, μ ∈ ℕ`
with `σ S = μ K + 1`, `σ ≤ K`. Extend the letters periodically (`letter`) and the prefix sums
(`eP`, so `eP (j + K) = eP j + S`), and put
`A b = Σ_{k<K} 2^{eP (b+k)} 3^{K−1−k}`, so `A b = 2^{P_b}·N_b` with `N_b` the numerator of the
`b`-th rotation of `w`.

* **Window identity** (`window_identity`, tw-general Lemma 1.2 in orbit form, any letters):
  `2^{t_lo + μ}·3^{K−1−s}·N_int = 2^{sh}·(A(lo+σ) − 2^μ A(lo))` in `ℤ`.
  Proof: the linear functional `L : ℤ[X] → ℚ`, `X^m ↦ 2^t 3^{−j}` for the unique `(t, j)` with
  `Kt − jS = m`, `j ∈ [lo, lo+K)`, kills `X^K − 2`, so `L G = L((X−1)Q)`; on `G` it gives the
  window sum, on `(X−1)Q` the difference of two shifted rotation sums.
* **Rigidity** (`A_ne`): for positive letters, `K ≥ 2`, `gcd(S,K) = 1`:
  `A(lo+σ) ≠ 2^μ A(lo)`. Equality propagates along the orbit (`A(b+1) = 3A(b) + 2^{P_b}D`) and,
  since every `N_b` is odd, forces `e_{j+σ} = e_j` for all `j`, i.e. a constant word, `K ∣ S`.
* **`Nint_ne_zero_of_word`**: `N_int ≠ 0`, no hypothesis on the coefficients.
* **TW, unconditional** (`not_dvd_wordNumerator_of_size`, `not_cycle_of_size`,
  `not_cycle_of_size_real`): positive letters, `K ≥ 2`, coprime, top coefficient `≠ 0` and
  `2·max(2^S,3^K)·C·3^s ≤ 3^K·|D|` ⇒ not a cycle (both signs of `D`).
-/

namespace CollatzConjecture.TimeWindowUnconditional

open Finset Polynomial CollatzConjecture.TimeWindowCertificate

/-! ## Periodic sums -/

theorem sum_periodic {M : Type*} [AddCancelCommMonoid M] {K : ℕ} (h : ℕ → M)
    (hp : ∀ j, h (j + K) = h j) (c : ℕ) :
    ∑ k ∈ range K, h (c + k) = ∑ k ∈ range K, h k := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ' (fun k => h (c + k)) K
    simp only [Finset.sum_range_succ, add_zero, hp] at h1
    have h2 := add_right_cancel h1
    rw [h2]
    refine sum_congr rfl fun k _ => ?_
    rw [show c + 1 + k = c + (k + 1) by omega]

/-- `2^x u = 2^y v` with `u, v` odd forces `x = y`. -/
theorem two_pow_inj {x y u v : ℕ} (hu : Odd u) (hv : Odd v) (h : 2 ^ x * u = 2 ^ y * v) :
    x = y := by
  have key : ∀ {x y u v : ℕ}, Odd u → 2 ^ x * u = 2 ^ y * v → ¬ x < y := by
    intro x y u v hu h hxy
    have hu' : u = 2 ^ (y - x) * v := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos two_pos x)
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hxy.le]
    have he : Even u := by
      rw [hu']; exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _
    exact (Nat.not_even_iff_odd.2 hu) he
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd hxy (key hu h)
  · exact hxy
  · exact absurd hxy (key hv h.symm)

/-! ## Periodic letters, extended prefix sums, rotation sums -/

section Word

variable (w : List ℕ)

/-- The periodic letter `e_j = w[j mod K]`. -/
def letter (j : ℕ) : ℕ := w.getD (j % w.length) 0

/-- Extended prefix sums `P_j = Σ_{k<j} e_k`. -/
def eP (j : ℕ) : ℕ := ∑ k ∈ range j, letter w k

/-- Rotation sum `A b = Σ_{k<K} 2^{P_{b+k}} 3^{K−1−k}` (`= 2^{P_b}·` rotation numerator). -/
def A (b : ℕ) : ℕ := ∑ k ∈ range w.length, 2 ^ eP w (b + k) * 3 ^ (w.length - 1 - k)

theorem letter_add_mul (j n : ℕ) : letter w (j + n * w.length) = letter w j := by
  unfold letter; rw [Nat.add_mul_mod_self_right]

theorem letter_add_len (j : ℕ) : letter w (j + w.length) = letter w j := by
  simpa using letter_add_mul w j 1

theorem letter_of_lt {i : ℕ} (hi : i < w.length) : letter w i = w[i] := by
  unfold letter
  rw [Nat.mod_eq_of_lt hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem letter_pos (hpos : ∀ e ∈ w, 0 < e) (hK : 0 < w.length) (j : ℕ) : 0 < letter w j := by
  have hj := Nat.mod_lt j hK
  unfold letter
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact hpos _ (List.getElem_mem hj)

theorem eP_succ (j : ℕ) : eP w (j + 1) = eP w j + letter w j := by
  unfold eP; rw [sum_range_succ]

theorem eP_mono {j j' : ℕ} (h : j ≤ j') : eP w j ≤ eP w j' := by
  unfold eP; exact Finset.sum_le_sum_of_subset (range_mono h)

theorem eP_eq_prefixSum {i : ℕ} (hi : i ≤ w.length) : eP w i = prefixSum w i := by
  show _ = (w.take i).sum
  induction i with
  | zero => simp [eP]
  | succ i ih =>
    rw [eP_succ, ih (by omega), List.sum_take_succ _ _ (by omega), letter_of_lt w (by omega)]

theorem eP_length : eP w w.length = w.sum := by
  rw [eP_eq_prefixSum w le_rfl]
  show (w.take w.length).sum = _
  rw [List.take_length]

theorem eP_add_len (j : ℕ) : eP w (j + w.length) = eP w j + w.sum := by
  rw [← eP_length]
  unfold eP
  rw [sum_range_add, sum_periodic (letter w) (letter_add_len w) j]

/-- `A(b+1) + 2^{P_b} 3^K = 3 A(b) + 2^{P_b + S}`, i.e. `A(b+1) = 3A(b) + 2^{P_b} D`. -/
theorem A_succ (b : ℕ) :
    A w (b + 1) + 2 ^ eP w b * 3 ^ w.length = 3 * A w b + 2 ^ (eP w b + w.sum) := by
  have h1 := Finset.sum_range_succ' (fun k => 2 ^ eP w (b + k) * 3 ^ (w.length - k)) w.length
  simp only [Finset.sum_range_succ, add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
    eP_add_len] at h1
  unfold A
  rw [Finset.mul_sum]
  have e1 : ∑ k ∈ range w.length, 2 ^ eP w (b + 1 + k) * 3 ^ (w.length - 1 - k) =
      ∑ k ∈ range w.length, 2 ^ eP w (b + (k + 1)) * 3 ^ (w.length - (k + 1)) :=
    sum_congr rfl fun k _ => by
      rw [show b + 1 + k = b + (k + 1) by omega, show w.length - 1 - k = w.length - (k + 1) by omega]
  have e2 : ∑ k ∈ range w.length, 3 * (2 ^ eP w (b + k) * 3 ^ (w.length - 1 - k)) =
      ∑ k ∈ range w.length, 2 ^ eP w (b + k) * 3 ^ (w.length - k) :=
    sum_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [show w.length - k = (w.length - 1 - k) + 1 by omega, pow_succ]; ring
  rw [e1, e2]
  omega

/-- `A b = 2^{P_b}·u` with `u` odd (positive letters). -/
theorem A_eq (hpos : ∀ e ∈ w, 0 < e) (hK : 0 < w.length) (b : ℕ) :
    ∃ u, Odd u ∧ A w b = 2 ^ eP w b * u := by
  refine ⟨∑ k ∈ range w.length, 2 ^ (eP w (b + k) - eP w b) * 3 ^ (w.length - 1 - k), ?_, ?_⟩
  · obtain ⟨K', hK'⟩ : ∃ K', w.length = K' + 1 := ⟨w.length - 1, by omega⟩
    rw [hK', sum_range_succ']
    simp only [add_zero, Nat.sub_self, pow_zero, one_mul]
    apply Even.add_odd
    · refine even_iff_two_dvd.2 (Finset.dvd_sum fun k _ => ?_)
      apply Dvd.dvd.mul_right
      apply dvd_pow_self 2
      have h1 := eP_mono w (show b + 1 ≤ b + (k + 1) by omega)
      have h2 := eP_succ w b
      have h3 := letter_pos w hpos hK b
      omega
    · exact Odd.pow (by decide)
  · unfold A; rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (eP_mono w (by omega))]

end Word

/-! ## The window functional `L` -/

section Window

variable (S K lo : ℕ)

/-- Window normaliser: `j + K·nn j ∈ [lo, lo + K)`. -/
def nn (j : ℤ) : ℤ := ((lo : ℤ) + K - 1 - j) / K

/-- `g t j = 2^t 3^{−j}`, moved into the window `[lo, lo+K)` along `(t, j) ~ (t + S, j + K)`. -/
def g (t j : ℤ) : ℚ := (2 : ℚ) ^ (t + S * nn K lo j) * (3 : ℚ) ^ (-(j + K * nn K lo j))

theorem nn_add (hK : 0 < K) (j n : ℤ) : nn K lo (j + n * K) = nn K lo j - n := by
  unfold nn
  rw [show (lo : ℤ) + K - 1 - (j + n * K) = ((lo : ℤ) + K - 1 - j) + (-n) * K by ring,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hK.ne')]
  ring

theorem g_periodic (hK : 0 < K) (t j n : ℤ) :
    g S K lo (t + n * S) (j + n * K) = g S K lo t j := by
  unfold g
  rw [nn_add K lo hK]
  have e1 : t + n * S + S * (nn K lo j - n) = t + S * nn K lo j := by ring
  have e2 : -(j + n * K + K * (nn K lo j - n)) = -(j + K * nn K lo j) := by ring
  rw [e1, e2]

theorem g_add (t j : ℤ) (n : ℕ) : g S K lo (t + n) j = 2 ^ n * g S K lo t j := by
  unfold g
  rw [show t + n + S * nn K lo j = (t + S * nn K lo j) + n by ring, zpow_add₀ two_ne_zero,
    zpow_natCast]
  ring

theorem g_window (_hK : 0 < K) {j : ℤ} (h1 : (lo : ℤ) ≤ j) (h2 : j < lo + K) (t : ℤ) :
    g S K lo t j = 2 ^ t * 3 ^ (-j) := by
  have : nn K lo j = 0 := by
    unfold nn; exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  unfold g; rw [this]; simp

theorem bezout (hcop : Nat.Coprime S K) :
    (S : ℤ) * Nat.gcdA S K + K * Nat.gcdB S K = 1 := by
  have := Nat.gcd_eq_gcd_ab S K
  rw [hcop] at this; push_cast at this; linarith

/-- `W m = L(X^m)`. -/
def W (m : ℕ) : ℚ := g S K lo (m * Nat.gcdB S K) (-(m * Nat.gcdA S K))

theorem W_spec (hK : 0 < K) (hcop : Nat.Coprime S K) (m : ℕ) (t j : ℤ)
    (h : (K : ℤ) * t - j * S = m) : W S K lo m = g S K lo t j := by
  have hab := bezout S K hcop
  have hk : (K : ℤ) * (t - m * Nat.gcdB S K) = S * (j + m * Nat.gcdA S K) := by
    linear_combination h - (m : ℤ) * hab
  have hc : IsCoprime (K : ℤ) (S : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  obtain ⟨n, hn⟩ := hc.dvd_of_dvd_mul_left ⟨_, hk.symm⟩
  have hK' : (K : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  have ht : t = m * Nat.gcdB S K + n * S := by
    have h2 : (K : ℤ) * (t - m * Nat.gcdB S K) = K * (n * S) := by rw [hk, hn]; ring
    have := mul_left_cancel₀ hK' h2
    linarith
  have hj : j = -(m * Nat.gcdA S K) + n * K := by linarith
  rw [ht, hj, g_periodic S K lo hK]
  rfl

theorem W_add (hK : 0 < K) (hcop : Nat.Coprime S K) (m : ℕ) :
    W S K lo (m + K) = 2 * W S K lo m := by
  have hab := bezout S K hcop
  rw [W_spec S K lo hK hcop (m + K) (m * Nat.gcdB S K + ((1 : ℕ) : ℤ)) (-(m * Nat.gcdA S K))
    (by push_cast; linear_combination (m : ℤ) * hab), g_add, pow_one]
  rfl

/-- The window functional `L(X^m) = W m`, extended `ℤ`-linearly. -/
noncomputable def L : ℤ[X] →ₗ[ℤ] ℚ :=
  Polynomial.lsum fun m => LinearMap.toSpanSingleton ℤ ℚ (W S K lo m)

theorem L_monomial (m : ℕ) (c : ℤ) : L S K lo (monomial m c) = c * W S K lo m := by
  simp [L, Polynomial.lsum_apply, Polynomial.sum_monomial_index, zsmul_eq_mul]

theorem L_X_pow (m : ℕ) : L S K lo (X ^ m) = W S K lo m := by
  rw [X_pow_eq_monomial, L_monomial]; simp

theorem L_X_pow_mul (hK : 0 < K) (hcop : Nat.Coprime S K) (p : ℤ[X]) :
    L S K lo (X ^ K * p) = 2 * L S K lo p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial m c =>
    rw [X_pow_mul_monomial, L_monomial, L_monomial, W_add S K lo hK hcop]; ring

theorem L_kill (hK : 0 < K) (hcop : Nat.Coprime S K) (q : ℤ[X]) :
    L S K lo ((X ^ K - C 2) * q) = 0 := by
  have h2 : (C 2 : ℤ[X]) * q = q + q := by rw [← two_mul]; simp
  rw [sub_mul, map_sub, L_X_pow_mul S K lo hK hcop, h2, map_add]; ring

end Window

/-! ## `L` on the defect polynomial -/

section Defect

variable (w : List ℕ)

theorem L_defectPoly (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (lo sh : ℕ) :
    L w.sum w.length lo (defectPoly w sh) =
      ∑ i ∈ range w.length,
        (W w.sum w.length lo (w.length * (prefixSum w i + sh) - i * w.sum + 1)
          - W w.sum w.length lo (w.length * (prefixSum w i + sh) - i * w.sum)) := by
  have hm := modByMonic_add_div ((X - 1) * pathPoly w sh) (X ^ w.length - C 2)
  have h1 : L w.sum w.length lo (defectPoly w sh) =
      L w.sum w.length lo ((X - 1) * pathPoly w sh) := by
    conv_rhs => rw [← hm]
    rw [map_add, L_kill _ _ _ hK hcop, add_zero]
    rfl
  rw [h1]
  show L _ _ _ ((X - 1) *
    ∑ i ∈ range w.length, X ^ (w.length * (prefixSum w i + sh) - i * w.sum)) = _
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_mul, map_sub, one_mul, ← pow_succ', L_X_pow, L_X_pow]

theorem L_eq_window (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (lo sh : ℕ) :
    L w.sum w.length lo (defectPoly w sh) =
      ∑ i ∈ Ico lo (lo + w.length), ((defectPoly w sh).coeff (height w.sum w.length i) : ℚ) *
        ((2 : ℚ) ^ ctime w.sum w.length i * (3 : ℚ) ^ (-(i : ℤ))) := by
  conv_lhs => rw [as_sum_range' (defectPoly w sh) w.length (natDegree_defectPoly w hK sh)]
  rw [map_sum]
  simp only [L_monomial]
  rw [sum_range_eq_sum_window hcop hK lo]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.1 hi
  have hh : (height w.sum w.length i : ℤ) + i * w.sum = w.length * ctime w.sum w.length i := by
    exact_mod_cast height_add (S := w.sum) hK i
  rw [W_spec _ _ lo hK hcop _ (ctime w.sum w.length i) i (by linarith),
    g_window _ _ _ hK (by omega) (by omega), zpow_natCast]

theorem Nint_eq (c : ℕ → ℤ) (S K lo s : ℕ) :
    (2 : ℚ) ^ ctime S K lo * (Nint c S K lo s : ℚ) =
      3 ^ (lo + s) * ∑ i ∈ Icc lo (lo + s), (c i : ℚ) * (2 ^ ctime S K i * 3 ^ (-(i : ℤ))) := by
  delta Nint
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hi
  have e2 : (2 : ℚ) ^ ctime S K i = 2 ^ ctime S K lo * 2 ^ (ctime S K i - ctime S K lo) := by
    rw [← pow_add, Nat.add_sub_cancel' (ctime_mono h1)]
  have e3 : (3 : ℚ) ^ (lo + s) = 3 ^ (lo + s - i) * 3 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have e4 : (3 : ℚ) ^ i * 3 ^ (-(i : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  rw [e2, e3]
  linear_combination (-((c i : ℚ) * 2 ^ ctime S K lo * 2 ^ (ctime S K i - ctime S K lo) *
    3 ^ (lo + s - i))) * e4

/-- `rot0 j = g(P_j, j)`. -/
def rot0 (lo j : ℕ) : ℚ := g w.sum w.length lo (eP w j) j

/-- `rot1 j = g(P_{j+σ} − μ, j)`. -/
def rot1 (lo σ μ j : ℕ) : ℚ := g w.sum w.length lo ((eP w (j + σ) : ℤ) - μ) j

theorem rot0_periodic (hK : 0 < w.length) (lo j : ℕ) : rot0 w lo (j + w.length) = rot0 w lo j := by
  unfold rot0
  rw [eP_add_len, ← g_periodic w.sum w.length lo hK (eP w j) j 1]
  congr 1 <;> push_cast <;> ring

theorem rot1_periodic (hK : 0 < w.length) (lo σ μ j : ℕ) :
    rot1 w lo σ μ (j + w.length) = rot1 w lo σ μ j := by
  unfold rot1
  rw [show j + w.length + σ = (j + σ) + w.length by omega, eP_add_len,
    ← g_periodic w.sum w.length lo hK ((eP w (j + σ) : ℤ) - μ) j 1]
  congr 1 <;> push_cast <;> ring

theorem sum_W_E (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (lo sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) :
    ∑ i ∈ range w.length, W w.sum w.length lo (w.length * (prefixSum w i + sh) - i * w.sum) =
      2 ^ sh * ∑ k ∈ range w.length, rot0 w lo (lo + k) := by
  rw [sum_periodic (rot0 w lo) (rot0_periodic w hK lo) lo, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [W_spec _ _ lo hK hcop _ ((prefixSum w i : ℤ) + (sh : ℕ)) i
    (by rw [Nat.cast_sub (hsh i hi')]; push_cast; ring), g_add]
  unfold rot0
  rw [eP_eq_prefixSum w hi'.le]

theorem sum_W_E1 (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (lo sh σ μ : ℕ)
    (hσK : σ ≤ w.length) (hσ : σ * w.sum = μ * w.length + 1)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) :
    ∑ i ∈ range w.length,
        W w.sum w.length lo (w.length * (prefixSum w i + sh) - i * w.sum + 1) =
      2 ^ sh * ∑ k ∈ range w.length, rot1 w lo σ μ (lo + k) := by
  rw [sum_periodic (rot1 w lo σ μ) (rot1_periodic w hK lo σ μ) lo,
    ← sum_periodic (rot1 w lo σ μ) (rot1_periodic w hK lo σ μ) (w.length - σ), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have hσ' : (σ : ℤ) * w.sum = μ * w.length + 1 := by exact_mod_cast hσ
  rw [W_spec _ _ lo hK hcop _ ((prefixSum w i : ℤ) + w.sum - μ + (sh : ℕ))
    ((w.length - σ + i : ℕ) : ℤ)
    (by rw [Nat.cast_add, Nat.cast_sub hσK, Nat.cast_add, Nat.cast_sub (hsh i hi')]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        linear_combination hσ'), g_add]
  unfold rot1
  rw [show w.length - σ + i + σ = i + w.length by omega, eP_add_len, eP_eq_prefixSum w hi'.le]
  push_cast; ring_nf

/-- **Window identity** (tw-general Lemma 1.2, orbit form). For any word, any admissible shift and
any window `[lo, lo+s]` containing all nonzero time coefficients (`s < K`), and `σ S = μ K + 1`:
`2^{t_lo + μ}·3^{K−1−s}·N_int = 2^{sh}·(A(lo+σ) − 2^μ·A(lo))`. -/
theorem window_identity (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (σ μ : ℕ) (hσK : σ ≤ w.length) (hσ : σ * w.sum = μ * w.length + 1) :
    (2 : ℤ) ^ (ctime w.sum w.length lo + μ) * 3 ^ (w.length - 1 - s) *
        Nint (fun i => (defectPoly w sh).coeff (height w.sum w.length i)) w.sum w.length lo s =
      2 ^ sh * ((A w (lo + σ) : ℤ) - 2 ^ μ * A w lo) := by
  set K := w.length with hKdef
  set S := w.sum with hSdef
  set c := fun i => (defectPoly w sh).coeff (height S K i) with hc
  set T := ∑ i ∈ Ico lo (lo + K), ((defectPoly w sh).coeff (height S K i) : ℚ) *
        ((2 : ℚ) ^ ctime S K i * (3 : ℚ) ^ (-(i : ℤ))) with hT
  set H1 := ∑ k ∈ range K, rot1 w lo σ μ (lo + k) with hH1
  set H0 := ∑ k ∈ range K, rot0 w lo (lo + k) with hH0
  set Z := (3 : ℚ) ^ (lo + K - 1) with hZ
  -- (a) the window integer
  have ha : (2 : ℚ) ^ ctime S K lo * (Nint c S K lo s : ℚ) = 3 ^ (lo + s) * T := by
    rw [Nint_eq, hT]
    congr 1
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi hni
      simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hi hni
      show ((defectPoly w sh).coeff (height S K i) : ℚ) * _ = 0
      rw [hsupp i (hni hi.1) hi.2]
      simp
  -- (b) `T = L G`
  have hb : T = 2 ^ sh * (H1 - H0) := by
    rw [hT, ← L_eq_window w hK hcop lo sh, L_defectPoly w hK hcop lo sh, sum_sub_distrib,
      sum_W_E w hK hcop lo sh hsh, sum_W_E1 w hK hcop lo sh σ μ hσK hσ hsh]
    ring
  -- (c) the rotation sums
  have three_cancel : ∀ k < K, Z * (3 : ℚ) ^ (-((lo + k : ℕ) : ℤ)) = 3 ^ (K - 1 - k) := by
    intro k hk
    rw [hZ, show lo + K - 1 = (K - 1 - k) + (lo + k) by omega, pow_add, mul_assoc, zpow_neg,
      zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
  have hc0 : Z * H0 = (A w lo : ℚ) := by
    rw [hH0, mul_sum, A]; push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    unfold rot0
    rw [g_window _ _ _ hK (by push_cast; omega) (by push_cast; omega), zpow_natCast,
      ← three_cancel k hk']
    ring
  have hc1 : Z * 2 ^ μ * H1 = (A w (lo + σ) : ℚ) := by
    rw [hH1, mul_sum, A]; push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    unfold rot1
    rw [g_window _ _ _ hK (by push_cast; omega) (by push_cast; omega), zpow_sub₀ two_ne_zero,
      zpow_natCast, zpow_natCast, ← three_cancel k hk', show lo + k + σ = lo + σ + k by omega]
    field_simp
  have hz : (3 : ℚ) ^ (K - 1 - s) * 3 ^ (lo + s) = Z := by
    rw [hZ, ← pow_add]; congr 1; omega
  have key : ((2 : ℚ) ^ (ctime S K lo + μ) * 3 ^ (K - 1 - s) * (Nint c S K lo s : ℚ)) =
      2 ^ sh * ((A w (lo + σ) : ℚ) - 2 ^ μ * A w lo) := by
    rw [pow_add]
    linear_combination (2 ^ μ * 3 ^ (K - 1 - s)) * ha + (2 ^ μ * T) * hz + (2 ^ μ * Z) * hb +
      2 ^ sh * hc1 - 2 ^ sh * 2 ^ μ * hc0
  exact_mod_cast key

end Defect

/-! ## Rigidity: a non-constant word has `A(lo+σ) ≠ 2^μ A(lo)` -/

theorem A_ne (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (lo σ μ : ℕ) (hσ : σ * w.sum = μ * w.length + 1) :
    A w (lo + σ) ≠ 2 ^ μ * A w lo := by
  intro hA
  have hK : 0 < w.length := by omega
  have hval : ∀ b b', A w b' = 2 ^ μ * A w b → eP w b' = μ + eP w b := by
    intro b b' h
    obtain ⟨u, hu, hu'⟩ := A_eq w hpos hK b
    obtain ⟨v, hv, hv'⟩ := A_eq w hpos hK b'
    rw [hu', hv', ← mul_assoc, ← pow_add] at h
    exact two_pow_inj hv hu h
  have hstep : ∀ k, A w (lo + σ + k) = 2 ^ μ * A w (lo + k) := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      have he := hval _ _ ih
      have e1 := A_succ w (lo + σ + k)
      have e2 := A_succ w (lo + k)
      rw [he] at e1
      have p1 : (2 : ℕ) ^ (μ + eP w (lo + k)) = 2 ^ μ * 2 ^ eP w (lo + k) := pow_add _ _ _
      have p2 : (2 : ℕ) ^ (μ + eP w (lo + k) + w.sum) =
          2 ^ μ * 2 ^ (eP w (lo + k) + w.sum) := by rw [add_assoc, pow_add]
      rw [p1, p2] at e1
      show A w (lo + σ + k + 1) = 2 ^ μ * A w (lo + k + 1)
      zify at e1 e2 ih ⊢
      linear_combination e1 - 2 ^ μ * e2 + 3 * ih
  have hlet : ∀ k, letter w (lo + σ + k) = letter w (lo + k) := by
    intro k
    have h1 : eP w (lo + σ + k + 1) = μ + eP w (lo + k + 1) := hval _ _ (hstep (k + 1))
    have h2 := hval _ _ (hstep k)
    rw [eP_succ, eP_succ] at h1
    omega
  have hper : ∀ j, letter w (j + σ) = letter w j := by
    intro j
    obtain ⟨M, hM⟩ : ∃ M, M = lo * w.length := ⟨_, rfl⟩
    have hle : lo ≤ M := hM ▸ Nat.le_mul_of_pos_right lo hK
    have := hlet (j + M - lo)
    rw [show lo + σ + (j + M - lo) = (j + σ) + lo * w.length by omega,
      show lo + (j + M - lo) = j + lo * w.length by omega, letter_add_mul, letter_add_mul] at this
    exact this
  have hiter : ∀ n j, letter w (j + n * σ) = letter w j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro j; rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have hconst : ∀ j, letter w j = letter w 0 := by
    intro j
    have e : 0 + (j * w.sum) * σ = j + (j * μ) * w.length := by
      rw [zero_add, mul_assoc, mul_comm w.sum σ, hσ]; ring
    rw [← letter_add_mul w j (j * μ), ← e, hiter]
  have hS : w.sum = w.length * letter w 0 := by
    rw [← eP_length]
    unfold eP
    rw [sum_congr rfl fun k _ => hconst k, sum_const, card_range, smul_eq_mul]
  have := Nat.Coprime.eq_one_of_dvd hcop.symm ⟨_, hS⟩
  omega

/-! ## Nonvanishing and the unconditional TW -/

theorem exists_sigma (S K : ℕ) (hcop : Nat.Coprime S K) (hK : 1 < K) :
    ∃ σ μ : ℕ, σ ≤ K ∧ σ * S = μ * K + 1 := by
  obtain ⟨σ, hσK, hσ⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hK
  refine ⟨σ, S * σ / K, hσK.le, ?_⟩
  have := Nat.div_add_mod (S * σ) K
  rw [hσ] at this
  rw [mul_comm σ S]; linarith

/-- **`N_int ≠ 0` for every word-derived window** (positive letters, `K ≥ 2`, coprime);
no hypothesis on the coefficients. -/
theorem Nint_ne_zero_of_word (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0) :
    Nint (fun i => (defectPoly w sh).coeff (height w.sum w.length i)) w.sum w.length lo s ≠ 0 := by
  intro hN
  obtain ⟨σ, μ, hσK, hσ⟩ := exists_sigma w.sum w.length hcop (by omega)
  have hid := window_identity w (by omega) hcop sh hsh lo s hs hsupp σ μ hσK hσ
  rw [hN, mul_zero, eq_comm, mul_eq_zero] at hid
  rcases hid with h | h
  · exact absurd h (by positivity)
  · exact A_ne w hpos hK2 hcop lo σ μ hσ (by exact_mod_cast sub_eq_zero.1 h)

theorem sum_pos_of_pos (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e) (hK : 0 < w.length) : 0 < w.sum := by
  rw [← eP_length]
  have h1 := eP_mono w (show 1 ≤ w.length by omega)
  have h2 := eP_succ w 0
  have h3 := letter_pos w hpos hK 0
  simp only [zero_add] at h2
  have : eP w 0 = 0 := by simp [eP]
  omega

/-- **TW, unconditional (divisibility form).** -/
theorem not_dvd_wordNumerator_of_size (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e)
    (hK2 : 2 ≤ w.length) (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (htop : (defectPoly w sh).coeff (height w.sum w.length (lo + s)) ≠ 0)
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) *
        (∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) * 3 ^ s ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) :
    ¬ cycleDenominator w ∣ (wordNumerator w : ℤ) := by
  intro hdvd
  have hK : 0 < w.length := by omega
  set c := fun i => (defectPoly w sh).coeff (height w.sum w.length i)
  have hd := dvd_Nint_of_dvd w hK (sum_pos_of_pos w hpos hK) hcop sh hsh lo s hs hsupp hdvd
  have hne := Nint_ne_zero_of_word w hpos hK2 hcop sh hsh lo s hs hsupp
  have hlt := three_pow_mul_abs_Nint_lt (S := w.sum) hK c lo s hs.le htop
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 ((abs_dvd _ _).2 hd))
  have h3K : (0 : ℤ) < 3 ^ w.length := by positivity
  have := mul_le_mul_of_nonneg_left hle h3K.le
  linarith

/-- **TW, unconditional**: no `3`-divisibility hypothesis on any coefficient. -/
theorem not_cycle_of_size (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e)
    (hK2 : 2 ≤ w.length) (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (htop : (defectPoly w sh).coeff (height w.sum w.length (lo + s)) ≠ 0)
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) *
        (∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) * 3 ^ s ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) (x : ℕ) :
    ¬ AffineWord w x x := by
  intro h
  apply not_dvd_wordNumerator_of_size w hpos hK2 hcop sh hsh lo s hs hsupp htop hbound
  have hf : (2 : ℤ) ^ w.sum * x = 3 ^ w.length * x + wordNumerator w := by
    exact_mod_cast affineWord_formula h
  exact ⟨x, by delta cycleDenominator; linarith⟩

/-- **TW, unconditional, real form**: `2·max(1, 2^S/3^K)·C·3^s < |D|`. -/
theorem not_cycle_of_size_real (w : List ℕ) (hpos : ∀ e ∈ w, 0 < e)
    (hK2 : 2 ≤ w.length) (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (htop : (defectPoly w sh).coeff (height w.sum w.length (lo + s)) ≠ 0)
    (hbound : 2 * max 1 ((2 : ℝ) ^ w.sum / 3 ^ w.length) *
        ((∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) : ℤ) *
          3 ^ s < |((cycleDenominator w : ℤ) : ℝ)|) (x : ℕ) :
    ¬ AffineWord w x x :=
  not_cycle_of_size w hpos hK2 hcop sh hsh lo s hs hsupp htop (int_bound_of_real hbound) x

end CollatzConjecture.TimeWindowUnconditional

#print axioms CollatzConjecture.TimeWindowUnconditional.window_identity
#print axioms CollatzConjecture.TimeWindowUnconditional.A_ne
#print axioms CollatzConjecture.TimeWindowUnconditional.Nint_ne_zero_of_word
#print axioms CollatzConjecture.TimeWindowUnconditional.not_dvd_wordNumerator_of_size
#print axioms CollatzConjecture.TimeWindowUnconditional.not_cycle_of_size
#print axioms CollatzConjecture.TimeWindowUnconditional.not_cycle_of_size_real
