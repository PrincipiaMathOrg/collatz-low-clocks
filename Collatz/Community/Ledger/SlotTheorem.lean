import Mathlib

/-!
# Slot theorem: threshold `≤ (3/2)^k - 1`, exact `v2`

Part `lean-da49d1c7ec9e`, abstract core of note `n-a3a7d4ca53`, in
0-based indexing: gaps `g i ≥ 1`, `G i = g 0 + … + g (i-1)`,
`b 0 = b0`, `b (i+1) = 2^(g i) * b i - 3^i`, and
`c 0 = 0`, `c (i+1) = 2^(g i) * c i + 3^i`, so
`b i = 2^(G i) * b0 - c i` and `thr i = c i / 2^(G i)`.

Correction to the part text: the stated integral form
`c k ≤ 3^k - 2^k` is false in general (gaps `(1,2)` give `c 2 = 7 > 5`,
while `thr 2 = 7/8 ≤ 5/4`). The correct integral form of
`thr k ≤ (3/2)^k - 1` proved here is
`c k + 2^(G k) ≤ 3^k * 2^(G k - k)`, with equality iff every gap is `1`.

Census support/determinism/`g1 = 6` absence claims from the part text
are not claimed; neither Collatz open step is discharged.
-/

namespace SlotTheorem

/-- Partial gap sums `G i = g 0 + … + g (i-1)`. -/
def G (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => G g i + g i

/-- Threshold numerators `c i`, with `thr i = c i / 2^(G i)`. -/
def c (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ (g i) * c g i + 3 ^ i

/-- The slot chain `b (i+1) = 2^(g i) * b i - 3^i`. -/
def b (g : ℕ → ℕ) (b0 : ℤ) : ℕ → ℤ
  | 0 => b0
  | i + 1 => 2 ^ (g i) * b g b0 i - 3 ^ i

/-- Rational threshold `thr i = c i / 2^(G i)`. -/
def thr (g : ℕ → ℕ) (i : ℕ) : ℚ := (c g i : ℚ) / 2 ^ (G g i)

theorem G_succ (g : ℕ → ℕ) (i : ℕ) : G g (i + 1) = G g i + g i := rfl

theorem c_succ (g : ℕ → ℕ) (i : ℕ) :
    c g (i + 1) = 2 ^ (g i) * c g i + 3 ^ i := rfl

theorem b_succ (g : ℕ → ℕ) (b0 : ℤ) (i : ℕ) :
    b g b0 (i + 1) = 2 ^ (g i) * b g b0 i - 3 ^ i := rfl

theorem le_G {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) (i : ℕ) : i ≤ G g i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
      rw [G_succ]
      have := hg i
      omega

theorem G_eq_iff {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) (i : ℕ) :
    G g i = i ↔ ∀ j < i, g j = 1 := by
  induction i with
  | zero => simp [G]
  | succ i ih =>
      constructor
      · intro h j hj
        rw [G_succ] at h
        have h1 := le_G hg i
        have h2 := hg i
        have hGi : G g i = i := by omega
        have hgi : g i = 1 := by omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact (ih.mp hGi) j hj
        · rw [hj]; exact hgi
      · intro h
        rw [G_succ, ih.mpr (fun j hj => h j (Nat.lt_succ_of_lt hj)),
          h i (Nat.lt_succ_self i)]

/-- (1) Closed form `b i = 2^(G i) * b0 - c i`. -/
theorem b_formula (g : ℕ → ℕ) (b0 : ℤ) (i : ℕ) :
    b g b0 i = 2 ^ (G g i) * b0 - (c g i : ℤ) := by
  induction i with
  | zero => simp [b, G, c]
  | succ i ih =>
      rw [b_succ, ih, G_succ, c_succ]
      push_cast
      rw [pow_add]
      ring

/-- Generic bound step: `a ≤ t * x` gives `2 * y * a + t ≤ 3 * t * (x * y)`
for `1 ≤ t, x, y`. -/
theorem bound_step {a t x y : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : a ≤ t * x) : 2 * y * a + t ≤ 3 * t * (x * y) := by
  have h1 : 2 * y * a ≤ 2 * y * (t * x) := Nat.mul_le_mul_left _ h
  have h2 : t ≤ t * (x * y) := by
    calc t = t * 1 := (mul_one t).symm
      _ ≤ t * (x * y) := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul hx hy)
  calc 2 * y * a + t ≤ 2 * y * (t * x) + t * (x * y) :=
        Nat.add_le_add h1 h2
    _ = 3 * t * (x * y) := by ring

/-- Equality in the bound step forces `x * y = 1` and `a = t * x`. -/
theorem bound_step_eq {a t x y : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : a ≤ t * x) (heq : 2 * y * a + t = 3 * t * (x * y)) :
    x * y = 1 ∧ a = t * x := by
  have h1 : 2 * y * a ≤ 2 * y * (t * x) := Nat.mul_le_mul_left _ h
  have hxy : t * (x * y) ≤ t := by
    have : 3 * t * (x * y) ≤ 2 * t * (x * y) + t := by
      calc 3 * t * (x * y) = 2 * y * a + t := heq.symm
        _ ≤ 2 * y * (t * x) + t := Nat.add_le_add_right h1 t
        _ = 2 * t * (x * y) + t := by ring
    ring_nf at this ⊢
    omega
  have hxy1 : x * y ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h2t : t * 2 ≤ t * (x * y) := Nat.mul_le_mul_left t hcon
    omega
  have hxy_eq : x * y = 1 :=
    Nat.le_antisymm hxy1 (by simpa using Nat.mul_le_mul hx hy)
  have hx1 : x = 1 := Nat.eq_one_of_mul_eq_one_right hxy_eq
  have hy1 : y = 1 := Nat.eq_one_of_mul_eq_one_left hxy_eq
  refine ⟨hxy_eq, ?_⟩
  rw [hx1, hy1] at heq
  rw [hx1] at h ⊢
  omega

/-- (2) Integral threshold bound, with equality iff every gap is `1`. -/
theorem c_bound {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) (i : ℕ) :
    c g i + 2 ^ (G g i) ≤ 3 ^ i * 2 ^ (G g i - i) ∧
      (c g i + 2 ^ (G g i) = 3 ^ i * 2 ^ (G g i - i) →
        ∀ j < i, g j = 1) := by
  induction i with
  | zero => simp [c, G]
  | succ i ih =>
      obtain ⟨ihb, ihe⟩ := ih
      have hGi := le_G hg i
      have hgi := hg i
      set X := 2 ^ (G g i - i) with hX
      set Y := 2 ^ (g i - 1) with hY
      have hX1 : 1 ≤ X := Nat.one_le_two_pow
      have hY1 : 1 ≤ Y := Nat.one_le_two_pow
      have ht1 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
      have hpow_g : (2 : ℕ) ^ (g i) = 2 * Y := by
        rw [hY, ← pow_succ']
        congr 1
        omega
      have hexp : G g (i + 1) - (i + 1) = (G g i - i) + (g i - 1) := by
        rw [G_succ]; omega
      have hLHS : c g (i + 1) + 2 ^ (G g (i + 1))
          = 2 * Y * (c g i + 2 ^ (G g i)) + 3 ^ i := by
        rw [c_succ, G_succ, pow_add, hpow_g]
        ring
      have hRHS : 3 ^ (i + 1) * 2 ^ (G g (i + 1) - (i + 1))
          = 3 * 3 ^ i * (X * Y) := by
        rw [hexp, pow_add, pow_succ]
        ring
      constructor
      · rw [hLHS, hRHS]
        exact bound_step ht1 hX1 hY1 ihb
      · intro heq j hj
        rw [hLHS, hRHS] at heq
        obtain ⟨hxy, ha⟩ := bound_step_eq ht1 hX1 hY1 ihb heq
        have hXeq : X = 1 := Nat.eq_one_of_mul_eq_one_right hxy
        have hYeq : Y = 1 := Nat.eq_one_of_mul_eq_one_left hxy
        have hGi_eq : G g i = i := by
          have : G g i - i = 0 := by
            by_contra hne
            have : 2 ^ (G g i - i) ≥ 2 := by
              obtain ⟨k, hk⟩ : ∃ k, G g i - i = k + 1 := ⟨G g i - i - 1, by omega⟩
              rw [hk, pow_succ]
              have := Nat.two_pow_pos k
              omega
            omega
          omega
        have hgi_eq : g i = 1 := by
          have : g i - 1 = 0 := by
            by_contra hne
            have : 2 ^ (g i - 1) ≥ 2 := by
              obtain ⟨k, hk⟩ : ∃ k, g i - 1 = k + 1 := ⟨g i - 2, by omega⟩
              rw [hk, pow_succ]
              have := Nat.two_pow_pos k
              omega
            omega
          omega
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact ((G_eq_iff hg i).mp hGi_eq) j hj
        · rw [hj]; exact hgi_eq

/-- `G` is monotone in the index. -/
theorem G_mono_add (g : ℕ → ℕ) (i n : ℕ) : G g i ≤ G g (i + n) := by
  induction n with
  | zero => simp
  | succ n ihn =>
      calc G g i ≤ G g (i + n) := ihn
        _ ≤ G g (i + n) + g (i + n) := Nat.le_add_right _ _
        _ = G g (i + (n + 1)) := by
            rw [show i + (n + 1) = (i + n) + 1 from by ring, G_succ]

/-- Scaled monotonicity of `c`: later thresholds dominate earlier ones. -/
theorem c_scaled_mono (g : ℕ → ℕ) (i n : ℕ) :
    2 ^ (G g (i + n) - G g i) * c g i ≤ c g (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hGmono : G g i ≤ G g (i + n) := G_mono_add g i n
      have hexp : G g (i + (n + 1)) - G g i
          = g (i + n) + (G g (i + n) - G g i) := by
        rw [show i + (n + 1) = (i + n) + 1 from by ring, G_succ]
        omega
      calc 2 ^ (G g (i + (n + 1)) - G g i) * c g i
          = 2 ^ (g (i + n)) * (2 ^ (G g (i + n) - G g i) * c g i) := by
            rw [hexp, pow_add]; ring
        _ ≤ 2 ^ (g (i + n)) * c g (i + n) := Nat.mul_le_mul_left _ ih
        _ ≤ 2 ^ (g (i + n)) * c g (i + n) + 3 ^ (i + n) :=
            Nat.le_add_right _ _
        _ = c g (i + (n + 1)) := by
            rw [show i + (n + 1) = (i + n) + 1 from by ring, c_succ]

/-- Every `b i` is odd when `b0` is odd and gaps are at least `1`. -/
theorem b_odd {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) {b0 : ℤ} (hb0 : Odd b0)
    (i : ℕ) : Odd (b g b0 i) := by
  induction i with
  | zero => exact hb0
  | succ i ih =>
      rw [b_succ]
      have heven : Even ((2 : ℤ) ^ (g i) * b g b0 i) := by
        obtain ⟨k, hk⟩ : ∃ k, g i = k + 1 := ⟨g i - 1, by have := hg i; omega⟩
        rw [hk, pow_succ]
        exact ⟨2 ^ k * b g b0 i, by ring⟩
      exact heven.sub_odd (Odd.pow (by decide : Odd (3 : ℤ)))

/-- (3) Positivity below the threshold: `c k < 2^(G k) * b0`
(the integral form of `b0 > thr k`) gives `0 < b i` for all `i ≤ k`. -/
theorem b_pos_of_threshold {g : ℕ → ℕ} {b0 : ℤ} {k : ℕ}
    (hthr : (c g k : ℤ) < 2 ^ (G g k) * b0) {i : ℕ} (hik : i ≤ k) :
    0 < b g b0 i := by
  by_contra hle
  push_neg at hle
  rw [b_formula] at hle
  have hci : 2 ^ (G g i) * b0 ≤ (c g i : ℤ) := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, k = i + n := ⟨k - i, by omega⟩
  have hscaled := c_scaled_mono g i n
  have hGmono : G g i ≤ G g (i + n) := G_mono_add g i n
  have hpow : (2 : ℤ) ^ (G g (i + n) - G g i) * 2 ^ (G g i)
      = 2 ^ (G g (i + n)) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : (0 : ℤ) < 2 ^ (G g (i + n) - G g i) := by positivity
  have h1 : 2 ^ (G g (i + n)) * b0
      ≤ 2 ^ (G g (i + n) - G g i) * (c g i : ℤ) := by
    calc 2 ^ (G g (i + n)) * b0
        = 2 ^ (G g (i + n) - G g i) * (2 ^ (G g i) * b0) := by
          rw [← hpow]; ring
      _ ≤ 2 ^ (G g (i + n) - G g i) * (c g i : ℤ) :=
          mul_le_mul_of_nonneg_left hci (le_of_lt hpos)
  have h2 : 2 ^ (G g (i + n) - G g i) * (c g i : ℤ) ≤ (c g (i + n) : ℤ) := by
    exact_mod_cast hscaled
  linarith

/-- (3) Exact `v2`: below threshold, `b (i+1) + 3^i = 2^(g i) * u`
with `u = b i` odd positive, and `2^(g i + 1)` does not divide it. -/
theorem exact_v2 {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) {b0 : ℤ} (hb0 : Odd b0)
    {k i : ℕ} (hik : i + 1 ≤ k)
    (hthr : (c g k : ℤ) < 2 ^ (G g k) * b0) :
    ∃ u : ℕ, Odd u ∧ 0 < u ∧
      b g b0 (i + 1) + 3 ^ i = (2 ^ (g i) * u : ℕ) ∧
      ¬ ((2 : ℤ) ^ (g i + 1) ∣ b g b0 (i + 1) + 3 ^ i) := by
  have hpos : 0 < b g b0 i :=
    b_pos_of_threshold hthr (by omega)
  have hodd : Odd (b g b0 i) := b_odd hg hb0 i
  refine ⟨(b g b0 i).toNat, ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hodd
    refine ⟨m.toNat, ?_⟩
    have hmpos : 0 ≤ m := by omega
    rw [hm]
    simp [Int.toNat_add, Int.toNat_mul, hmpos]
  · omega
  · rw [b_succ]
    have : ((b g b0 i).toNat : ℤ) = b g b0 i := Int.toNat_of_nonneg (le_of_lt hpos)
    push_cast
    rw [this]
    ring
  · intro hdvd
    obtain ⟨z, hz⟩ := hdvd
    rw [b_succ] at hz
    have hbi : b g b0 i = 2 * z := by
      have h2g : ((2 : ℤ) ^ (g i)) ≠ 0 := by positivity
      have : (2 : ℤ) ^ (g i) * b g b0 i = (2 : ℤ) ^ (g i) * (2 * z) := by
        calc (2 : ℤ) ^ (g i) * b g b0 i
            = (2 ^ (g i) * b g b0 i - 3 ^ i) + 3 ^ i := by ring
          _ = (2 : ℤ) ^ (g i + 1) * z := hz
          _ = (2 : ℤ) ^ (g i) * (2 * z) := by rw [pow_succ]; ring
      exact mul_left_cancel₀ h2g this
    obtain ⟨m, hm⟩ := hodd
    omega

/-- (2) Rational form: `thr k ≤ (3/2)^k - 1`. -/
theorem thr_bound {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) (k : ℕ) :
    thr g k ≤ (3 / 2 : ℚ) ^ k - 1 := by
  obtain ⟨hb, -⟩ := c_bound hg k
  have hkG := le_G hg k
  have hpos : (0 : ℚ) < 2 ^ (G g k) := by positivity
  rw [thr, div_le_iff₀ hpos]
  have hbq : (c g k : ℚ) + 2 ^ (G g k) ≤ 3 ^ k * 2 ^ (G g k - k) := by
    exact_mod_cast hb
  have hsplit : (2 : ℚ) ^ (G g k) = 2 ^ (G g k - k) * 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : ((3 / 2 : ℚ) ^ k - 1) * 2 ^ (G g k)
      = 3 ^ k * 2 ^ (G g k - k) - 2 ^ (G g k) := by
    rw [hsplit, div_pow]
    field_simp
  rw [h3]
  linarith

/-- (2) `thr` is strictly increasing. -/
theorem thr_strictMono (g : ℕ → ℕ) (i : ℕ) : thr g i < thr g (i + 1) := by
  have hdecomp : thr g (i + 1)
      = thr g i + (3 : ℚ) ^ i / 2 ^ (G g (i + 1)) := by
    rw [thr, thr, c_succ, G_succ, pow_add]
    push_cast
    field_simp
  rw [hdecomp]
  have hpos : (0 : ℚ) < (3 : ℚ) ^ i / 2 ^ (G g (i + 1)) := by positivity
  linarith

/-- (4) Corollary `k = 4`: every gap word and odd `b0 ≥ 5` gives an
odd positive chain with exact `v2 = g i` at each step `i < 4`. -/
theorem corollary_four {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) {b0 : ℤ}
    (hb0 : Odd b0) (hb0ge : 5 ≤ b0) (i : ℕ) (hi : i < 4) :
    0 < b g b0 (i + 1) ∧ Odd (b g b0 (i + 1)) ∧
      ∃ u : ℕ, Odd u ∧ 0 < u ∧
        b g b0 (i + 1) + 3 ^ i = (2 ^ (g i) * u : ℕ) ∧
        ¬ ((2 : ℤ) ^ (g i + 1) ∣ b g b0 (i + 1) + 3 ^ i) := by
  have hthr : (c g 4 : ℤ) < 2 ^ (G g 4) * b0 := by
    obtain ⟨hb, -⟩ := c_bound hg 4
    have hG4 := le_G hg 4
    set X : ℕ := 2 ^ (G g 4 - 4) with hX
    have hXpos : 0 < X := Nat.two_pow_pos _
    have hsplit : (2 : ℕ) ^ (G g 4) = 16 * X := by
      rw [hX, show G g 4 = (G g 4 - 4) + 4 from by omega, pow_add]
      norm_num
      ring
    have hc : c g 4 < 5 * 2 ^ (G g 4) := by
      rw [hsplit] at hb ⊢
      nlinarith [hb, hXpos]
    calc (c g 4 : ℤ) < 5 * 2 ^ (G g 4) := by exact_mod_cast hc
      _ ≤ 2 ^ (G g 4) * b0 := by
          have : (0 : ℤ) < 2 ^ (G g 4) := by positivity
          nlinarith [hb0ge, this]
  exact ⟨b_pos_of_threshold hthr (by omega), b_odd hg hb0 _,
    exact_v2 hg hb0 (by omega) hthr⟩

/-- (4) Sharpness: all-ones gaps with `b0 = 3` give `b 4 = -17`. -/
theorem sharp_example : b (fun _ => 1) 3 4 = -17 := by
  norm_num [b]

end SlotTheorem
