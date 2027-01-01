import Mathlib

/-!
# World scaling: `3x+d` is `3x+1` on `(1/d)ℤ`

For an integer `d`, let `T d x = x/2` if `x` is even and `(3x+d)/2` if `x` is odd.
For odd `d` the dilation `n ↦ d·n` conjugates `T 1` to `T d` (`T d (d n) = d (T 1 n)`).
Hence cycles scale, bounded orbits correspond, parity words agree, and (Terras for every
odd `d`) the start with a given parity word of length `k` under `T d` is `d` times the start
under `T 1` modulo `2^k`.  This is the finite form of the connecting lemma `Φ_d = d·Φ_1`
(UNIFIED-v4, div-d1 Lemma 1.1).
-/

namespace CollatzConjecture.Ceiling.WorldScaling

/-- The `3x+d` map on `ℤ`. -/
def T (d x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + d) / 2

/-- Parity word letter `i` of `x` in world `d`. -/
def word (d x : ℤ) (i : ℕ) : ℤ := (T d)^[i] x % 2

theorem T_def (d x : ℤ) : T d x = if x % 2 = 0 then x / 2 else (3 * x + d) / 2 := rfl

theorem word_def (d x : ℤ) (i : ℕ) : word d x i = (T d)^[i] x % 2 := rfl

theorem mul_emod_two_of_odd {d : ℤ} (hd : d % 2 = 1) (n : ℤ) : d * n % 2 = n % 2 := by
  rw [Int.mul_emod, hd, one_mul, Int.emod_emod_of_dvd _ (dvd_refl _)]

/-- **Connecting lemma.** For odd `d`, `T d (d n) = d · T 1 n`. -/
theorem T_mul {d : ℤ} (hd : d % 2 = 1) (n : ℤ) : T d (d * n) = d * T 1 n := by
  rw [T_def, T_def, mul_emod_two_of_odd hd]
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show d * (2 * m) = 2 * (d * m) by ring, Int.mul_ediv_cancel_left _ two_ne_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  · obtain ⟨m, hm⟩ : ∃ m, 3 * n + 1 = 2 * m := ⟨(3 * n + 1) / 2, by omega⟩
    rw [show 3 * (d * n) + d = 2 * (d * m) by linear_combination d * hm, hm,
      Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem semiconj {d : ℤ} (hd : d % 2 = 1) : Function.Semiconj (d * ·) (T 1) (T d) :=
  fun n => (T_mul hd n).symm

/-- Iterates scale: `T_d^k (d n) = d · T_1^k n`. -/
theorem iterate_mul {d : ℤ} (hd : d % 2 = 1) (k : ℕ) (n : ℤ) :
    (T d)^[k] (d * n) = d * (T 1)^[k] n :=
  ((semiconj hd).iterate_right k n).symm

/-- Parity words agree: `Q_d(d n) = Q_1(n)`. -/
theorem word_mul {d : ℤ} (hd : d % 2 = 1) (n : ℤ) (i : ℕ) : word d (d * n) i = word 1 n i := by
  rw [word_def, word_def, iterate_mul hd, mul_emod_two_of_odd hd]

/-- Cycles of `T 1` scale to cycles of `T d`. -/
theorem cycle_mul {d : ℤ} (hd : d % 2 = 1) {n : ℤ} {p : ℕ} (h : (T 1)^[p] n = n) :
    (T d)^[p] (d * n) = d * n := by
  rw [iterate_mul hd, h]

/-- And conversely (`d ≠ 0`). -/
theorem cycle_mul_iff {d : ℤ} (hd : d % 2 = 1) (n : ℤ) (p : ℕ) :
    (T d)^[p] (d * n) = d * n ↔ (T 1)^[p] n = n := by
  have : d ≠ 0 := by rintro rfl; simp at hd
  rw [iterate_mul hd]
  exact mul_right_inj' this

/-- Bounded orbits correspond; equivalently unbounded orbits correspond. -/
theorem bounded_iff {d : ℤ} (hd : d % 2 = 1) (n : ℤ) :
    (∃ B : ℤ, ∀ k, |(T d)^[k] (d * n)| ≤ B) ↔ ∃ B : ℤ, ∀ k, |(T 1)^[k] n| ≤ B := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hpos : 0 < |d| := abs_pos.mpr hd0
  simp only [iterate_mul hd, abs_mul]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun k => ?_⟩
    have := hB k
    nlinarith [abs_nonneg ((T 1)^[k] n)]
  · rintro ⟨B, hB⟩
    exact ⟨|d| * B, fun k => mul_le_mul_of_nonneg_left (hB k) hpos.le⟩

theorem unbounded_iff {d : ℤ} (hd : d % 2 = 1) (n : ℤ) :
    (∀ B : ℤ, ∃ k, B < |(T d)^[k] (d * n)|) ↔ ∀ B : ℤ, ∃ k, B < |(T 1)^[k] n| := by
  have := bounded_iff hd n
  constructor
  · intro h B; by_contra hc; push_neg at hc
    obtain ⟨B', hB'⟩ := this.mpr ⟨B, hc⟩; obtain ⟨k, hk⟩ := h B'; linarith [hB' k]
  · intro h B; by_contra hc; push_neg at hc
    obtain ⟨B', hB'⟩ := this.mp ⟨B, hc⟩; obtain ⟨k, hk⟩ := h B'; linarith [hB' k]

/-- **Terras for world `d` (`d` odd).** Equal parity words of length `k` force
congruence mod `2^k`. -/
theorem modEq_of_word {d : ℤ} (hd : d % 2 = 1) :
    ∀ (k : ℕ) (x y : ℤ), (∀ i < k, word d x i = word d y i) → x ≡ y [ZMOD 2 ^ k] := by
  intro k
  induction k with
  | zero => intro x y _; simp [Int.modEq_one]
  | succ k ih =>
    intro x y h
    have h0 : x % 2 = y % 2 := h 0 (Nat.succ_pos _)
    have hT : T d x ≡ T d y [ZMOD 2 ^ k] := ih _ _ fun i hi => by
      have := h (i + 1) (by omega)
      simpa only [word_def, Function.iterate_succ_apply] using this
    have hk : (2 : ℤ) ^ k ∣ T d y - T d x := (Int.ModEq.dvd hT)
    apply Int.modEq_of_dvd
    rw [T_def, T_def] at hk
    by_cases hx : x % 2 = 0
    · have hy : y % 2 = 0 := by omega
      rw [if_pos hx, if_pos hy] at hk
      rw [show y - x = 2 * (y / 2 - x / 2) by omega, pow_succ, mul_comm (2 ^ k)]
      exact mul_dvd_mul_left 2 hk
    · have hy : ¬ y % 2 = 0 := by omega
      rw [if_neg hx, if_neg hy] at hk
      have h3 : 3 * (y - x) = 2 * ((3 * y + d) / 2 - (3 * x + d) / 2) := by omega
      have hdiv : (2 : ℤ) ^ (k + 1) ∣ 3 * (y - x) := by
        rw [h3, pow_succ, mul_comm (2 ^ k)]; exact mul_dvd_mul_left 2 hk
      have hc : IsCoprime ((2 : ℤ) ^ (k + 1)) 3 :=
        IsCoprime.pow_left (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
      exact hc.dvd_of_dvd_mul_left hdiv

/-- **`Φ_d = d·Φ_1`, finite form.** If `y` has, in world `d`, the same first `k` parity letters
as `x` has in world `1`, then `y ≡ d·x (mod 2^k)`.  Letting `k → ∞` this is `Φ_d(w) = d·Φ_1(w)`
in `ℤ_2` for every parity word `w`. -/
theorem phi_mul {d : ℤ} (hd : d % 2 = 1) (k : ℕ) (x y : ℤ)
    (h : ∀ i < k, word d y i = word 1 x i) : y ≡ d * x [ZMOD 2 ^ k] :=
  modEq_of_word hd k y (d * x) fun i hi => by rw [h i hi, word_mul hd]

end CollatzConjecture.Ceiling.WorldScaling
