import Mathlib

/-!
# 4534 I/J margin finite table + divisibility algebra

Abstract/finite formalization of the checkable core of note n-6c733cbb42
(paper + finite check, not Lean there).  `Z = 192 * a - 13 * b` with
`b = 2 ^ (s + imin n) * 3 ^ n`, `imin = (11, 9, 6, 5, 4, 2, 1, 0)`.

The finite exact-state list below is an explicit hypothesis input: it is
the list of `(n, s, a)` for `n = 0, s ≤ 3`, `n = 3, s = 0`, `n = 4, s ≤ 1`,
`n = 5, s ≤ 3`, `n = 6, s ≤ 4` whose `alpha = a / 2 ^ s` satisfies the
exact Phi chain recursion of n-bfe2260ca5 ending at `alpha_7 = 152`
(replayed exactly in Python before formalizing).  Completeness of the
list (Phi identification) is NOT proved here and is not claimed; the
table theorem is conditional on membership in the list.  `Q`/`R3`/`V`
standalone statements are not claimed.
-/

namespace IJMargin4534

/-- Minimum binary exponent offset by `n`. -/
def imin : ℕ → ℕ
  | 0 => 11
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 2
  | 6 => 1
  | _ => 0

/-- The margin quantity `Z = 192a - 13b`, `b = 2^(s + imin n) * 3^n`. -/
def Zval (n s a : ℕ) : ℤ :=
  192 * a - 13 * (2 ^ (s + imin n) * 3 ^ n : ℕ)

/-- I-validity: `a ≡ 2 [MOD 3]` and `n ≥ 1`. -/
def IValid (n a : ℕ) : Prop := 1 ≤ n ∧ a % 3 = 2

/-- J-validity: `a ≡ 5 [MOD 8]` and `i = s + imin n ≥ 3`. -/
def JValid (n s a : ℕ) : Prop := a % 8 = 5 ∧ 3 ≤ s + imin n

instance (n a : ℕ) : Decidable (IValid n a) := by
  unfold IValid; infer_instance

instance (n s a : ℕ) : Decidable (JValid n s a) := by
  unfold JValid; infer_instance

/-- Letter transitions on `Z`, as rational maps. -/
def zH (Z : ℚ) : ℚ := Z / 2
def zD (Z : ℚ) : ℚ := 2 * Z
def zO (Z : ℚ) : ℚ := (3 * Z + 192) / 2
def zA (Z : ℚ) : ℚ := 4 * Z + 192
def zI (Z : ℚ) : ℚ := (2 * Z - 192) / 3
def zJ (Z : ℚ) : ℚ := (Z - 192) / 4

theorem zH_nonneg {Z : ℚ} (h : 0 ≤ Z) : 0 ≤ zH Z := by
  unfold zH; linarith

theorem zD_nonneg {Z : ℚ} (h : 0 ≤ Z) : 0 ≤ zD Z := by
  unfold zD; linarith

theorem zO_nonneg {Z : ℚ} (h : 0 ≤ Z) : 0 ≤ zO Z := by
  unfold zO; linarith

theorem zA_nonneg {Z : ℚ} (h : 0 ≤ Z) : 0 ≤ zA Z := by
  unfold zA; linarith

/-- The I margin `Z ≥ 96` is exactly what `I` needs to preserve `Z ≥ 0`. -/
theorem zI_nonneg {Z : ℚ} (h : 96 ≤ Z) : 0 ≤ zI Z := by
  unfold zI; linarith

/-- The J margin `Z ≥ 192` is exactly what `J` needs to preserve `Z ≥ 0`. -/
theorem zJ_nonneg {Z : ℚ} (h : 192 ≤ Z) : 0 ≤ zJ Z := by
  unfold zJ; linarith

/-- Transition identities: each letter is affine with the stated slope. -/
theorem transitions_affine (Z : ℚ) :
    zH Z = Z / 2 ∧ zD Z = 2 * Z ∧ zO Z = 3 * (Z / 2) + 96 ∧
    zA Z = 4 * Z + 192 ∧ zI Z = 2 * (Z / 3) - 64 ∧ zJ Z = Z / 4 - 48 := by
  unfold zH zD zO zA zI zJ
  refine ⟨rfl, rfl, by ring, rfl, by ring, by ring⟩

/-- `tau_Y - 7/32 = 3Z / (32b)` where `tau_Y = 18a/b - 1`, `Z = 192a - 13b`. -/
theorem tau_sub (a b : ℚ) (hb : b ≠ 0) :
    (18 * a / b - 1) - 7 / 32 = 3 * (192 * a - 13 * b) / (32 * b) := by
  field_simp
  ring

/-- Hence `Z ≥ 0` and `b > 0` give `tau_Y ≥ 7/32`. -/
theorem tau_ge (a b : ℚ) (hb : 0 < b) (hZ : 0 ≤ 192 * a - 13 * b) :
    7 / 32 ≤ 18 * a / b - 1 := by
  have h := tau_sub a b (ne_of_gt hb)
  have hnonneg : 0 ≤ 3 * (192 * a - 13 * b) / (32 * b) := by
    apply div_nonneg _ (by linarith)
    linarith
  linarith

/-- `192 ∣ 2^i * 3^n` for `n ≥ 1`, `i ≥ 6` (since `192 = 64 * 3`). -/
theorem dvd_192 (i n : ℕ) (hi : 6 ≤ i) (hn : 1 ≤ n) :
    192 ∣ 2 ^ i * 3 ^ n := by
  obtain ⟨i', rfl⟩ : ∃ i', i = 6 + i' := ⟨i - 6, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = 1 + n' := ⟨n - 1, by omega⟩
  use 2 ^ i' * 3 ^ n'
  ring

/-- Divisibility margin: `192 ∣ b`, `Z = 192a - 13b > 0` gives `Z ≥ 192`. -/
theorem margin_of_dvd (a b : ℤ) (hdvd : (192 : ℤ) ∣ b)
    (hpos : 0 < 192 * a - 13 * b) : 192 ≤ 192 * a - 13 * b := by
  obtain ⟨c, rfl⟩ := hdvd
  have h : (192 : ℤ) ∣ 192 * a - 13 * (192 * c) := by
    use a - 13 * c; ring
  obtain ⟨k, hk⟩ := h
  rw [hk] at hpos ⊢
  have : 0 < k := by
    by_contra hcon
    push Not at hcon
    have : 192 * k ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hcon (by norm_num : (0 : ℤ) ≤ 192)
      simpa using this
    linarith
  have : (1 : ℤ) ≤ k := this
  have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℤ) ≤ 192)
  simpa using this

/-- The `n = 2` algebra: `a = 39 * 2^s + r`, `b = 576 * 2^s` gives `Z = 192r`. -/
theorem n2_Z (s r : ℕ) :
    192 * ((39 * 2 ^ s + r : ℕ) : ℤ) - 13 * (576 * 2 ^ s : ℕ) = 192 * r := by
  push_cast
  ring

/-- `Zval 2 s a` in the `a = 39 * 2^s + r` form. -/
theorem n2_Zval (s r : ℕ) : Zval 2 s (39 * 2 ^ s + r) = 192 * r := by
  unfold Zval
  show 192 * ((39 * 2 ^ s + r : ℕ) : ℤ) - 13 * ((2 ^ (s + 6) * 3 ^ 2 : ℕ) : ℤ)
      = 192 * r
  have hb : (2 ^ (s + 6) * 3 ^ 2 : ℕ) = 576 * 2 ^ s := by
    rw [pow_add]; ring
  rw [hb]
  exact n2_Z s r

/-- The `r = 0` family `a = 39 * 2^s` is never I-valid: `a % 3 = 0`. -/
theorem n2_r0_not_IValid (s : ℕ) : ¬ IValid 2 (39 * 2 ^ s) := by
  unfold IValid
  rintro ⟨-, h⟩
  have hdvd : (3 : ℕ) ∣ 39 * 2 ^ s := Dvd.dvd.mul_right (by norm_num) _
  have : (39 * 2 ^ s) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

/-- The `r = 0` family has `a % 8 ∈ {7, 6, 4, 0}`, never J-valid. -/
theorem n2_r0_mod8 (s : ℕ) :
    (39 * 2 ^ s) % 8 = 7 ∨ (39 * 2 ^ s) % 8 = 6 ∨
    (39 * 2 ^ s) % 8 = 4 ∨ (39 * 2 ^ s) % 8 = 0 := by
  match s with
  | 0 => left; norm_num
  | 1 => right; left; norm_num
  | 2 => right; right; left; norm_num
  | s + 3 =>
    right; right; right
    have : (8 : ℕ) ∣ 39 * 2 ^ (s + 3) := by
      use 39 * 2 ^ s
      rw [pow_add]; ring
    exact Nat.mod_eq_zero_of_dvd this

theorem n2_r0_not_JValid (s : ℕ) : ¬ JValid 2 s (39 * 2 ^ s) := by
  unfold JValid
  rintro ⟨h, -⟩
  rcases n2_r0_mod8 s with h' | h' | h' | h' <;> omega

/-- `n = 2`, valid (I or J) forces `r ≥ 1`, hence `Z ≥ 192`. -/
theorem n2_margin_I (s r : ℕ) (h : IValid 2 (39 * 2 ^ s + r)) :
    192 ≤ Zval 2 s (39 * 2 ^ s + r) := by
  rw [n2_Zval]
  have hr : r ≠ 0 := by
    rintro rfl
    simp at h
    exact n2_r0_not_IValid s h
  have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have : (192 : ℤ) ≤ 192 * r := by
    have h1 : (1 : ℤ) ≤ r := by exact_mod_cast this
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℤ) ≤ 192)
    simpa using this
  exact this

theorem n2_margin_J (s r : ℕ) (h : JValid 2 s (39 * 2 ^ s + r)) :
    192 ≤ Zval 2 s (39 * 2 ^ s + r) := by
  rw [n2_Zval]
  have hr : r ≠ 0 := by
    rintro rfl
    simp at h
    exact n2_r0_not_JValid s h
  have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have h1 : (1 : ℤ) ≤ r := by exact_mod_cast this
  have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℤ) ≤ 192)
  simpa using this

/-- The `n = 7` value: `alpha = 152`, `a = 152 * 2^s`, `b = 2187 * 2^s`,
`Z = 753 * 2^s`. -/
theorem n7_Z (s : ℕ) : Zval 7 s (152 * 2 ^ s) = 753 * 2 ^ s := by
  unfold Zval imin
  push_cast
  ring

/-- `n = 0`, `s ≥ 4` margin form: the paper margin `96 * Z ≥ b`
(explicit hypothesis) with `b = 2^(s+11) ≥ 2^15` gives `Z ≥ 192`
(in fact `Z ≥ 341`). -/
theorem n0_large_s_margin (s : ℕ) (hs : 4 ≤ s) (Z : ℤ)
    (h : (2 ^ (s + 11) : ℕ) ≤ 96 * Z) : 192 ≤ Z := by
  have hb : (32768 : ℤ) ≤ (2 ^ (s + 11) : ℕ) := by
    have h1 : (2 : ℕ) ^ 15 ≤ 2 ^ (s + 11) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : ((2 : ℕ) ^ 15 : ℤ) ≤ ((2 ^ (s + 11) : ℕ) : ℤ) := by
      exact_mod_cast h1
    norm_num at h2 ⊢
    exact h2
  have h' : (32768 : ℤ) ≤ 96 * Z := le_trans hb (by exact_mod_cast h)
  omega

/-- Explicit finite exact-state list `(n, s, a)` (see module docstring;
completeness is an explicit hypothesis, not proved here). -/
def finiteStates : List (ℕ × ℕ × ℕ) :=
  [ (0, 0, 139), (0, 1, 278), (0, 1, 279), (0, 1, 281),
    (0, 2, 556), (0, 2, 557), (0, 2, 558), (0, 2, 561), (0, 2, 562),
    (0, 2, 563), (0, 3, 1112), (0, 3, 1114), (0, 3, 1116), (0, 3, 1117),
    (0, 3, 1122), (0, 3, 1123), (0, 3, 1124), (0, 3, 1125), (0, 3, 1126),
    (3, 0, 59), (4, 0, 89), (4, 1, 178), (4, 1, 179),
    (5, 0, 67), (5, 1, 134), (5, 2, 268), (5, 2, 269),
    (5, 3, 536), (5, 3, 538),
    (6, 0, 101), (6, 1, 202), (6, 2, 404), (6, 2, 405),
    (6, 3, 808), (6, 3, 810), (6, 4, 1616), (6, 4, 1620), (6, 4, 1621) ]

theorem finiteStates_length : finiteStates.length = 38 := by decide

/-- Finite table: every listed I-valid state has `Z ≥ 96`, and every
listed J-valid state has `Z ≥ 448` (stronger than the `192` margin;
the minimum is attained at `(0, 2, 557)`). -/
theorem finite_table :
    ∀ x ∈ finiteStates,
      (IValid x.1 x.2.2 → 96 ≤ Zval x.1 x.2.1 x.2.2) ∧
      (JValid x.1 x.2.1 x.2.2 → 448 ≤ Zval x.1 x.2.1 x.2.2) := by
  decide

/-- I minimum `96` is attained at `(n, s, a) = (3, 0, 59)`, I-valid. -/
theorem I_min_attained :
    (3, 0, 59) ∈ finiteStates ∧ IValid 3 59 ∧ Zval 3 0 59 = 96 := by
  refine ⟨by decide, by decide, by decide⟩

/-- J minimum `448` over the finite list is attained at `(0, 2, 557)`,
J-valid. -/
theorem J_min_attained :
    (0, 2, 557) ∈ finiteStates ∧ JValid 0 2 557 ∧ Zval 0 2 557 = 448 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Consumer form: a listed state that is I-valid or J-valid clears the
corresponding transition margin (`96` for I, `192` for J). -/
theorem finite_margins {n s a : ℕ} (h : (n, s, a) ∈ finiteStates) :
    (IValid n a → 96 ≤ Zval n s a) ∧ (JValid n s a → 192 ≤ Zval n s a) := by
  have htab := finite_table (n, s, a) h
  exact ⟨htab.1, fun hJ => le_trans (by norm_num) (htab.2 hJ)⟩

end IJMargin4534
