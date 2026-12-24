import Mathlib

namespace CollatzConjecture.TaoTriangles

/-- Standing hypotheses on the phase field `t j l = {ξ 3^{2j-2} 2^{-l+1} / 3^n}`:
it is a signed fractional part (`|t| ≤ 1/2`), moving right multiplies by `9`
and moving down multiplies by `2`, modulo integers. -/
structure Phase (t : ℤ → ℤ → ℝ) : Prop where
  bd : ∀ j l, |t j l| ≤ 1 / 2
  nine : ∀ j l, 1 ≤ j → ∃ k : ℤ, t (j + 1) l = 9 * t j l + k
  two : ∀ j l, ∃ k : ℤ, t j (l - 1) = 2 * t j l + k

lemma rep {x y : ℝ} {k : ℤ} (hy : |y| ≤ 1 / 2) (h : y = x + k) :
    |y| ≤ |x| ∧ (|x| < 1 / 2 → y = x) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp at h; subst h; exact ⟨le_rfl, fun _ => rfl⟩
  · have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have h2 : |(k:ℝ)| ≤ |y| + |x| := by
      have e : (k:ℝ) = y - x := by linarith
      rw [e]; exact (abs_sub_le y 0 x).trans (by simp)
    exact ⟨by linarith, fun hx => by linarith⟩

namespace Phase
variable {t : ℤ → ℤ → ℝ} (P : Phase t)
include P

lemma c9 {j l : ℤ} (hj : 1 ≤ j) : |t (j + 1) l| ≤ 9 * |t j l| := by
  obtain ⟨k, hk⟩ := P.nine j l hj
  have := (rep (P.bd _ _) hk).1
  rwa [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)] at this

lemma e9 {j l : ℤ} (hj : 1 ≤ j) (h : 9 * |t j l| < 1 / 2) : t (j + 1) l = 9 * t j l := by
  obtain ⟨k, hk⟩ := P.nine j l hj
  exact (rep (P.bd _ _) hk).2 (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)]; exact h)

lemma c2 {j l : ℤ} : |t j (l - 1)| ≤ 2 * |t j l| := by
  obtain ⟨k, hk⟩ := P.two j l
  have := (rep (P.bd _ _) hk).1
  rwa [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at this

lemma e2 {j l : ℤ} (h : 2 * |t j l| < 1 / 2) : t j (l - 1) = 2 * t j l := by
  obtain ⟨k, hk⟩ := P.two j l
  exact (rep (P.bd _ _) hk).2 (by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; exact h)

lemma crow {a y : ℤ} (ha : 1 ≤ a) (i : ℕ) : |t (a + i) y| ≤ 9 ^ i * |t a y| := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : a + ((i + 1 : ℕ) : ℤ) = (a + i) + 1 := by push_cast; ring
    rw [e]
    calc |t (a + i + 1) y| ≤ 9 * |t (a + i) y| := P.c9 (by omega)
      _ ≤ 9 * (9 ^ i * |t a y|) := by linarith
      _ = 9 ^ (i + 1) * |t a y| := by ring

lemma ccol {a y : ℤ} (k : ℕ) : |t a (y - k)| ≤ 2 ^ k * |t a y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y - ((k + 1 : ℕ) : ℤ) = (y - k) - 1 := by push_cast; ring
    rw [e]
    calc |t a (y - k - 1)| ≤ 2 * |t a (y - k)| := P.c2
      _ ≤ 2 * (2 ^ k * |t a y|) := by linarith
      _ = 2 ^ (k + 1) * |t a y| := by ring

lemma ecol {a y : ℤ} (k : ℕ) (h : 2 ^ k * |t a y| < 1 / 2) : t a (y - k) = 2 ^ k * t a y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : 0 ≤ |t a y| := abs_nonneg _
    have hk : 2 ^ k * |t a y| < 1 / 2 := by
      have : 2 ^ k * |t a y| ≤ 2 ^ (k + 1) * |t a y| := by
        apply mul_le_mul_of_nonneg_right _ h0; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : y - ((k + 1 : ℕ) : ℤ) = (y - k) - 1 := by push_cast; ring
    rw [e, P.e2, ih hk]
    · ring
    · rw [ih hk, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
      calc 2 * (2 ^ k * |t a y|) = 2 ^ (k + 1) * |t a y| := by ring
        _ < 1 / 2 := h

lemma erow {a y : ℤ} (ha : 1 ≤ a) (i : ℕ) (h : 9 ^ i * |t a y| < 1 / 2) :
    t (a + i) y = 9 ^ i * t a y := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 : 0 ≤ |t a y| := abs_nonneg _
    have hi : 9 ^ i * |t a y| < 1 / 2 := by
      have : 9 ^ i * |t a y| ≤ 9 ^ (i + 1) * |t a y| := by
        apply mul_le_mul_of_nonneg_right _ h0; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : a + ((i + 1 : ℕ) : ℤ) = (a + i) + 1 := by push_cast; ring
    rw [e, P.e9 (by omega), ih hi]
    · ring
    · rw [ih hi, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9 ^ i)]
      calc 9 * (9 ^ i * |t a y|) = 9 ^ (i + 1) * |t a y| := by ring
        _ < 1 / 2 := h

/-- Exact propagation inside the region where the phase stays below `1/2`. -/
lemma exact {a y : ℤ} (ha : 1 ≤ a) (i k : ℕ) (h : 9 ^ i * 2 ^ k * |t a y| < 1 / 2) :
    t (a + i) (y - k) = 9 ^ i * 2 ^ k * t a y := by
  have h0 : 0 ≤ |t a y| := abs_nonneg _
  have hk : 2 ^ k * |t a y| < 1 / 2 := by
    have : 2 ^ k * |t a y| ≤ 9 ^ i * 2 ^ k * |t a y| := by
      have : (1:ℝ) ≤ 9 ^ i := one_le_pow₀ (by norm_num)
      have : 0 ≤ 2 ^ k * |t a y| := by positivity
      nlinarith
    linarith
  have hc := P.ecol k hk
  rw [P.erow ha i (by rw [hc, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]; linarith), hc]
  ring

/-- Tao's claim (ii). -/
lemma wb_ii {a L : ℤ} (ha : 1 ≤ a) (h1 : |t (a + 1) (L + 1)| ≤ 1 / 100) (h2 : |t a L| ≤ 1 / 100) :
    |t a (L + 1)| ≤ 1 / 100 := by
  obtain ⟨k1, hk1⟩ := P.nine a (L + 1) ha
  obtain ⟨k2, hk2⟩ := P.two a (L + 1)
  rw [add_sub_cancel_right] at hk2
  have hx : t a (L + 1) = (t (a + 1) (L + 1) - 4 * t a L) + ((4 * k2 - k1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hu : |t (a + 1) (L + 1) - 4 * t a L| ≤ 5 / 100 := by
    have := abs_sub (t (a + 1) (L + 1)) (4 * t a L)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at this; linarith
  have hxe := (rep (P.bd a (L + 1)) hx).2 (by linarith)
  have hx5 : |t a (L + 1)| ≤ 5 / 100 := by rw [hxe]; exact hu
  have := P.e9 (l := L + 1) ha (by linarith)
  rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)] at h1
  linarith

/-- Tao's claim (iii). -/
lemma wb_iii {b L : ℤ} (hb : 1 ≤ b) (h1 : |t b (L + 1)| ≤ 1 / 100) (h2 : |t (b + 1) L| ≤ 1 / 100) :
    |t (b + 1) (L + 1)| ≤ 1 / 100 := by
  have e := P.e9 (l := L + 1) hb (by linarith)
  have h3 : |t (b + 1) (L + 1)| ≤ 9 / 100 := by
    rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)]; linarith
  have e2 := P.e2 (j := b + 1) (l := L + 1) (by linarith)
  rw [add_sub_cancel_right] at e2
  rw [e2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h2
  linarith

/-- Tao's claim (i), horizontal. -/
lemma wb_ia {ε : ℝ} {a y : ℤ} (ha : 1 ≤ a) (h1 : |t a y| ≤ 1 / 100) (h2 : |t (a + 1) y| ≤ ε) :
    |t a y| ≤ ε := by
  rw [P.e9 ha (by linarith), abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)] at h2
  linarith [abs_nonneg (t a y)]

/-- Tao's claim (i), vertical. -/
lemma wb_ib {ε : ℝ} {a L : ℤ} (h1 : |t a (L + 1)| ≤ 1 / 100) (h2 : |t a L| ≤ ε) :
    |t a (L + 1)| ≤ ε := by
  have e := P.e2 (j := a) (l := L + 1) (by linarith)
  rw [add_sub_cancel_right] at e
  rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h2
  linarith [abs_nonneg (t a (L + 1))]

lemma chainL {L : ℤ} (n : ℕ) : ∀ a : ℤ, 1 ≤ a → (∀ i : ℕ, i < n → |t (a + i) L| ≤ 1 / 100) →
    |t (a + n) (L + 1)| ≤ 1 / 100 → |t a (L + 1)| ≤ 1 / 100 := by
  induction n with
  | zero => intro a _ _ h; simpa using h
  | succ n ih =>
    intro a ha hrow hend
    have h1 : |t (a + 1) (L + 1)| ≤ 1 / 100 := by
      apply ih (a + 1) (by omega)
      · intro i hi; have := hrow (i + 1) (by omega); push_cast at this ⊢
        rwa [show a + 1 + (i:ℤ) = a + ((i:ℤ) + 1) by ring]
      · push_cast at hend ⊢; rwa [show a + 1 + (n:ℤ) = a + ((n:ℤ) + 1) by ring]
    exact P.wb_ii ha h1 (by simpa using hrow 0 (by omega))

lemma chainR {L : ℤ} (n : ℕ) : ∀ a : ℤ, 1 ≤ a → |t a (L + 1)| ≤ 1 / 100 →
    (∀ i : ℕ, 1 ≤ i → i ≤ n → |t (a + i) L| ≤ 1 / 100) → |t (a + n) (L + 1)| ≤ 1 / 100 := by
  induction n with
  | zero => intro a _ h _; simpa using h
  | succ n ih =>
    intro a ha h0 hrow
    have h1 := ih a ha h0 (fun i h1 h2 => hrow i h1 (by omega))
    have h2 := hrow (n + 1) (by omega) le_rfl
    have := P.wb_iii (b := a + n) (L := L) (by omega) h1 (by push_cast at h2 ⊢; rwa [← add_assoc] at h2)
    push_cast; rwa [← add_assoc]

lemma chainU {a : ℤ} (ha : 1 ≤ a) (n : ℕ) : ∀ c : ℤ, |t a c| ≤ 1 / 100 →
    (∀ i : ℕ, 1 ≤ i → i ≤ n → |t (a + 1) (c + i)| ≤ 1 / 100) → |t a (c + n)| ≤ 1 / 100 := by
  induction n with
  | zero => intro c h _; simpa using h
  | succ n ih =>
    intro c h0 hcol
    have h1 := ih c h0 (fun i h1 h2 => hcol i h1 (by omega))
    have h2 := hcol (n + 1) (by omega) le_rfl
    have := P.wb_ii (a := a) (L := c + n) ha (by push_cast at h2; rwa [← add_assoc] at h2) h1
    push_cast; rwa [← add_assoc]

end Phase

/-- The triangle with top-left corner `(j0, l0)`: the points `(j0 + a, l0 - b)` with
`9^a 2^b |t j0 l0| ≤ ε` (Tao's `(j-j0) log 9 + (l0-l) log 2 ≤ s` with `ε e^{-s} = |t j0 l0|`). -/
def tri (t : ℤ → ℤ → ℝ) (ε : ℝ) (j0 l0 x y : ℤ) : Prop :=
  ∃ a b : ℕ, x = j0 + a ∧ y = l0 - b ∧ 9 ^ a * 2 ^ b * |t j0 l0| ≤ ε

lemma pow_bound {a b a0 b0 R : ℕ} (ha : a ≤ a0 + R) (hb : b ≤ b0 + R) {u ε : ℝ} (hu : 0 ≤ u)
    (h : 9 ^ a0 * 2 ^ b0 * u ≤ ε) : 9 ^ a * 2 ^ b * u ≤ 18 ^ R * ε := by
  have h1 : (9:ℝ) ^ a ≤ 9 ^ (a0 + R) := pow_le_pow_right₀ (by norm_num) ha
  have h2 : (2:ℝ) ^ b ≤ 2 ^ (b0 + R) := pow_le_pow_right₀ (by norm_num) hb
  have h3 : (9:ℝ) ^ a * 2 ^ b ≤ 18 ^ R * (9 ^ a0 * 2 ^ b0) := by
    calc (9:ℝ) ^ a * 2 ^ b ≤ 9 ^ (a0 + R) * 2 ^ (b0 + R) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 18 ^ R * (9 ^ a0 * 2 ^ b0) := by rw [pow_add, pow_add, show (18:ℝ) = 9 * 2 by norm_num, mul_pow]; ring
  have h4 : 0 ≤ (18:ℝ) ^ R := by positivity
  calc 9 ^ a * 2 ^ b * u ≤ 18 ^ R * (9 ^ a0 * 2 ^ b0) * u := mul_le_mul_of_nonneg_right h3 hu
    _ = 18 ^ R * (9 ^ a0 * 2 ^ b0 * u) := by ring
    _ ≤ 18 ^ R * ε := mul_le_mul_of_nonneg_left h h4

open Classical in
/-- **Tao, Lemma 7.4 (structure of the black set).** Every black point `(j,l)`
(`1 ≤ j`, `|t j l| ≤ ε`) lies in a triangle of black points, and every point in the domain
within box distance `R` of that triangle but outside it is white, provided
`18^R ε ≤ 1/100`. In particular distinct triangles are more than `R` apart. -/
theorem black_triangle (P : Phase t) {ε : ℝ} (hε : ε ≤ 1 / 100) (R : ℕ)
    (hR : 18 ^ R * ε ≤ 1 / 100)
    {j l : ℤ} (hj : 1 ≤ j) (hb : |t j l| ≤ ε) (hup : ∃ k : ℕ, ε < |t j (l + k)|) :
    ∃ j0 l0 : ℤ, 1 ≤ j0 ∧ tri t ε j0 l0 j l ∧ (∀ x y, tri t ε j0 l0 x y → |t x y| ≤ ε) ∧
      ∀ x y x0 y0 : ℤ, 1 ≤ x → tri t ε j0 l0 x0 y0 → |x - x0| ≤ R → |y - y0| ≤ R →
        |t x y| ≤ ε → tri t ε j0 l0 x y := by
  have he0 : 0 ≤ ε := le_trans (abs_nonneg _) hb
  have h18 : (1:ℝ) ≤ 18 ^ R := one_le_pow₀ (by norm_num)
  have hεR : ε ≤ 18 ^ R * ε := by nlinarith
  -- the top: move up from (j,l)
  have hex := hup
  have hk0 : ε < |t j (l + Nat.find hex)| := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, |t j (l + i)| ≤ ε := fun i hi => not_lt.mp (Nat.find_min hex hi)
  have kpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h] at hk0; simp at hk0; linarith
    · exact h
  set k0 := Nat.find hex with hk0def
  set L : ℤ := l + ((k0 - 1 : ℕ) : ℤ) with hL
  have hLk : L + 1 = l + k0 := by rw [hL]; push_cast [Nat.cast_sub kpos]; ring
  have hwhite : ε < |t j (L + 1)| := by rw [hLk]; exact hk0
  have hcol : ∀ b : ℕ, b ≤ k0 - 1 → |t j (L - b)| ≤ ε := by
    intro b hb'
    have := hmin (k0 - 1 - b) (by omega)
    rwa [show l + (((k0 - 1 - b : ℕ)) : ℤ) = L - b by rw [hL]; push_cast [Nat.cast_sub hb']; ring] at this
  -- the corner: move left along row L
  have hexQ : ∃ i : ℕ, j - i = 1 ∨ ε < |t (j - i - 1) L| := ⟨(j - 1).toNat, Or.inl (by omega)⟩
  set i0 := Nat.find hexQ with hi0
  have hrow : ∀ i : ℕ, i ≤ i0 → 1 ≤ j - i ∧ |t (j - i) L| ≤ ε := by
    intro i
    induction i with
    | zero => intro _; refine ⟨by simpa using hj, ?_⟩; simpa using hcol 0 (by omega)
    | succ i ih =>
      intro hi
      obtain ⟨h1, _⟩ := ih (by omega)
      have hn := Nat.find_min hexQ (show i < Nat.find hexQ by omega)
      push_neg at hn
      refine ⟨by omega, ?_⟩
      rw [show j - ((i + 1 : ℕ) : ℤ) = j - i - 1 by push_cast; ring]; exact hn.2
  set J := j - (i0 : ℤ) with hJ
  have hJ1 : 1 ≤ J := (hrow i0 le_rfl).1
  have hleft : J = 1 ∨ ε < |t (J - 1) L| := Nat.find_spec hexQ
  have hstar : |t J L| ≤ ε := (hrow i0 le_rfl).2
  have hjJ : j = J + (i0 : ℤ) := by rw [hJ]; ring
  have absv : ∀ a b : ℕ, |9 ^ a * 2 ^ b * t J L| = 9 ^ a * 2 ^ b * |t J L| := by
    intro a b; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 9 ^ a * 2 ^ b)]
  have ex : ∀ a b : ℕ, 9 ^ a * 2 ^ b * |t J L| < 1 / 2 →
      |t (J + a) (L - b)| = 9 ^ a * 2 ^ b * |t J L| := by
    intro a b h; rw [P.exact hJ1 a b h, absv]
  refine ⟨J, L, hJ1, ?_, ?_, ?_⟩
  · -- (j, l) lies in the triangle
    have r1 : ∀ a : ℕ, a ≤ i0 → 9 ^ a * 2 ^ 0 * |t J L| ≤ ε := by
      intro a
      induction a with
      | zero => intro _; simpa using hstar
      | succ a ih =>
        intro ha
        have h1 := ih (by omega)
        have hbl := (hrow (i0 - (a + 1)) (by omega)).2
        rw [show j - ((i0 - (a + 1) : ℕ) : ℤ) = J + ((a + 1 : ℕ) : ℤ) by
          rw [hjJ]; push_cast [Nat.cast_sub ha]; ring] at hbl
        have hlt : 9 ^ (a + 1) * 2 ^ 0 * |t J L| < 1 / 2 := by
          rw [pow_succ]; simp at h1 ⊢; nlinarith
        rw [← ex (a + 1) 0 hlt]; simpa using hbl
    have r2 : ∀ b : ℕ, b ≤ k0 - 1 → 9 ^ i0 * 2 ^ b * |t J L| ≤ ε := by
      intro b
      induction b with
      | zero => intro _; exact r1 i0 le_rfl
      | succ b ih =>
        intro hb'
        have h1 := ih (by omega)
        have hbl := hcol (b + 1) hb'
        have hlt : 9 ^ i0 * 2 ^ (b + 1) * |t J L| < 1 / 2 := by
          rw [pow_succ]; nlinarith
        rw [← ex i0 (b + 1) hlt, ← hjJ]; exact hbl
    refine ⟨i0, k0 - 1, hjJ, ?_, r2 _ le_rfl⟩
    rw [hL]; push_cast [Nat.cast_sub kpos]; ring
  · -- the triangle is black
    rintro x y ⟨a, b, rfl, rfl, h⟩
    rw [ex a b (by linarith)]; exact h
  · -- Claim (*): the collar of the triangle is white
    rintro x y x0 y0 hx1 ⟨a0, b0, rfl, rfl, hab0⟩ hxR hyR hbl
    rw [abs_le] at hxR hyR
    have hG : ∀ a b : ℕ, a ≤ a0 + R → b ≤ b0 + R →
        |t (J + a) (L - b)| ≤ 18 ^ R * ε ∧ 9 ^ a * 2 ^ b * |t J L| ≤ 18 ^ R * ε := by
      intro a b ha hb'
      have h := pow_bound ha hb' (abs_nonneg _) hab0
      exact ⟨by rw [ex a b (by linarith)]; exact h, h⟩
    by_contra hnot
    rcases le_or_gt J x with hJx | hxJ
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, x = J + a := ⟨(x - J).toNat, by omega⟩
      rcases le_or_gt y L with hyL | hLy
      · -- Case 1
        obtain ⟨b, rfl⟩ : ∃ b : ℕ, y = L - b := ⟨(L - y).toNat, by omega⟩
        have := hG a b (by omega) (by omega)
        apply hnot; refine ⟨a, b, rfl, rfl, ?_⟩
        rw [← ex a b (by linarith)]; exact hbl
      · -- Case 2
        obtain ⟨d, hd⟩ : ∃ d : ℕ, y = L + 1 + d := ⟨(y - L - 1).toNat, by omega⟩
        have hdR : d ≤ R := by omega
        have hup1 : |t (J + a) (L + 1)| ≤ 1 / 100 := by
          have h1 := P.ccol (a := J + a) (y := y) d
          rw [show y - (d : ℤ) = L + 1 by omega] at h1
          have : (2:ℝ) ^ d ≤ 18 ^ R :=
            (pow_le_pow_left₀ (by norm_num) (by norm_num) d).trans (pow_le_pow_right₀ (by norm_num) hdR)
          have : (2:ℝ) ^ d * |t (J + a) y| ≤ 18 ^ R * ε :=
            mul_le_mul this hbl (abs_nonneg _) (by positivity)
          linarith
        have hrowb : ∀ c : ℕ, c ≤ a → |t (J + c) L| ≤ 1 / 100 := by
          intro c hc
          have := (hG c 0 (by omega) (by omega)).1; simp at this; linarith
        rcases le_or_gt (i0 : ℤ) a with hia | hai
        · obtain ⟨n, hn⟩ : ∃ n : ℕ, a = i0 + n := ⟨a - i0, by omega⟩
          have := P.chainL (L := L) n j hj (fun i hi => by
              have := hrowb (i0 + i) (by omega); rw [hjJ]; push_cast at this ⊢
              rwa [add_assoc]) (by rw [hjJ]; push_cast [hn] at hup1 ⊢; rwa [add_assoc])
          have := P.wb_ib this (by simpa using hcol 0 (by omega))
          linarith
        · obtain ⟨n, hn⟩ : ∃ n : ℕ, i0 = a + n := ⟨i0 - a, by omega⟩
          have := P.chainR (L := L) n (J + a) (by omega) hup1 (fun i h1 h2 => by
              have := (hrow (n - i) (by omega)).2
              rw [show j - ((n - i : ℕ) : ℤ) = J + a + i by
                rw [hjJ]; push_cast [Nat.cast_sub h2, hn]; ring] at this
              linarith)
          rw [show J + (a : ℤ) + n = j by rw [hjJ, hn]; push_cast; ring] at this
          have := P.wb_ib this (by simpa using hcol 0 (by omega))
          linarith
    · -- Case 3
      have hJ2 : J ≠ 1 := by omega
      have hw := hleft.resolve_left hJ2
      obtain ⟨e, he⟩ : ∃ e : ℕ, J - 1 = x + e := ⟨(J - 1 - x).toNat, by omega⟩
      have heR : e ≤ R := by omega
      have h9R : (9:ℝ) ^ e ≤ 18 ^ R :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) e).trans (pow_le_pow_right₀ (by norm_num) heR)
      have hJy : |t (J - 1) y| ≤ 18 ^ R * ε := by
        rw [he]
        calc |t (x + e) y| ≤ 9 ^ e * |t x y| := P.crow hx1 e
          _ ≤ 18 ^ R * ε := mul_le_mul h9R hbl (abs_nonneg _) (by positivity)
      have hJ1' : 1 ≤ J - 1 := by omega
      have hfin : |t (J - 1) L| ≤ 1 / 100 → False := by
        intro h
        have := P.wb_ia (ε := ε) hJ1' h (by rw [sub_add_cancel]; exact hstar)
        linarith
      rcases le_or_gt L y with hLy | hyL
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, y = L + d := ⟨(y - L).toNat, by omega⟩
        have hdR : d ≤ R := by omega
        apply hfin
        have h1 := P.ccol (a := J - 1) (y := y) d
        rw [show y - (d : ℤ) = L by omega] at h1
        -- refine the estimate: 2^d 9^e ≤ 18^R
        have h2 : |t (J - 1) y| ≤ 9 ^ e * ε := by
          rw [he]
          calc |t (x + e) y| ≤ 9 ^ e * |t x y| := P.crow hx1 e
            _ ≤ 9 ^ e * ε := mul_le_mul_of_nonneg_left hbl (by positivity)
        have h3 : (2:ℝ) ^ d * 9 ^ e ≤ 18 ^ R := by
          calc (2:ℝ) ^ d * 9 ^ e ≤ 2 ^ R * 9 ^ R :=
                mul_le_mul (pow_le_pow_right₀ (by norm_num) hdR) (pow_le_pow_right₀ (by norm_num) heR)
                  (by positivity) (by positivity)
            _ = 18 ^ R := by rw [← mul_pow]; norm_num
        calc |t (J - 1) L| ≤ 2 ^ d * |t (J - 1) y| := h1
          _ ≤ 2 ^ d * (9 ^ e * ε) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 ^ d * 9 ^ e) * ε := by ring
          _ ≤ 18 ^ R * ε := mul_le_mul_of_nonneg_right h3 he0
          _ ≤ 1 / 100 := hR
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, L = y + n := ⟨(L - y).toNat, by omega⟩
        apply hfin
        have := P.chainU (a := J - 1) hJ1' n y (by linarith) (fun i h1 h2 => by
          rw [sub_add_cancel]
          have := (hG 0 (n - i) (by omega) (by omega)).1
          rw [show J + ((0 : ℕ) : ℤ) = J by simp,
            show L - ((n - i : ℕ) : ℤ) = y + i by rw [hn]; push_cast [Nat.cast_sub h2]; ring] at this
          linarith)
        rwa [← hn] at this


/-- Signed fractional part of `z.val / M`, in `[-1/2, 1/2]`. -/
noncomputable def sfrac {M : ℕ} (z : ZMod M) : ℝ := (z.val : ℝ) / M - round ((z.val : ℝ) / M)

lemma sfrac_abs {M : ℕ} (z : ZMod M) : |sfrac z| ≤ 1 / 2 := abs_sub_round _

lemma sfrac_mul {M : ℕ} [NeZero M] (c : ℕ) (z : ZMod M) :
    ∃ k : ℤ, sfrac ((c : ZMod M) * z) = c * sfrac z + k := by
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hd : (M : ℤ) ∣ (((c : ZMod M) * z).val : ℤ) - c * z.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  obtain ⟨q, hq⟩ := hd
  refine ⟨q + c * round ((z.val : ℝ) / M) - round ((((c : ZMod M) * z).val : ℝ) / M), ?_⟩
  unfold sfrac
  have : ((((c : ZMod M) * z).val : ℕ) : ℝ) = c * z.val + M * q := by
    have := congrArg (fun x : ℤ => (x : ℝ)) hq; push_cast at this; linarith
  rw [this]; push_cast; field_simp; ring

lemma sfrac_eq_zero {M : ℕ} [NeZero M] {z : ZMod M} (h : sfrac z = 0) : z = 0 := by
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  unfold sfrac at h
  have hv : (z.val : ℝ) < M := by exact_mod_cast ZMod.val_lt z
  have h0 : (0:ℝ) ≤ z.val := by positivity
  have hr : (z.val : ℝ) / M = round ((z.val : ℝ) / M) := by linarith
  have h1 : (0:ℝ) ≤ (z.val : ℝ) / M := by positivity
  have h2 : (z.val : ℝ) / M < 1 := by rw [div_lt_one hM]; exact hv
  have hr0 : round ((z.val : ℝ) / M) = 0 := by
    have a : (0:ℝ) ≤ (round ((z.val : ℝ) / M) : ℝ) := by rw [← hr]; exact h1
    have b : (round ((z.val : ℝ) / M) : ℝ) < 1 := by rw [← hr]; exact h2
    have a' : 0 ≤ round ((z.val : ℝ) / M) := by exact_mod_cast a
    have b' : round ((z.val : ℝ) / M) < 1 := by exact_mod_cast b
    omega
  rw [hr0, Int.cast_zero] at hr
  have h3 : (z.val : ℝ) = 0 := (div_eq_zero_iff.mp hr).resolve_right hM.ne'
  exact (ZMod.val_eq_zero z).mp (by exact_mod_cast h3)


/-! ## The Collatz phase field -/

lemma two_coprime (n : ℕ) : Nat.Coprime 2 (3 ^ n) := (Nat.coprime_comm.mp
  ((Nat.Coprime.pow_left n (by norm_num : Nat.Coprime 3 2))))

/-- The unit `2` of `ZMod (3^n)`. -/
def u2 (n : ℕ) : (ZMod (3 ^ n))ˣ := ZMod.unitOfCoprime 2 (two_coprime n)

lemma u2_coe (n : ℕ) : ((u2 n : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) = 2 := by
  simp [u2, ZMod.coe_unitOfCoprime]

/-- `x j l = ξ 9^{j-1} 2^{-(l-1)}` in `ZMod (3^n)`, i.e. Tao's `ξ 3^{2j-2} 2^{-l+1}`. -/
def xph (n : ℕ) (ξ : ZMod (3 ^ n)) (j l : ℤ) : ZMod (3 ^ n) :=
  ξ * 9 ^ (j - 1).toNat * (((u2 n)⁻¹ ^ (l - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))

/-- Tao's `θ(j,l)` (7.8). -/
noncomputable def theta (n : ℕ) (ξ : ZMod (3 ^ n)) (j l : ℤ) : ℝ := sfrac (xph n ξ j l)

lemma xph_nine (n : ℕ) (ξ : ZMod (3 ^ n)) {j : ℤ} (l : ℤ) (hj : 1 ≤ j) :
    xph n ξ (j + 1) l = ((9 : ℕ) : ZMod (3 ^ n)) * xph n ξ j l := by
  unfold xph
  rw [show (j + 1 - 1).toNat = (j - 1).toNat + 1 by omega, pow_succ]; push_cast; ring

lemma xph_two (n : ℕ) (ξ : ZMod (3 ^ n)) (j l : ℤ) :
    xph n ξ j (l - 1) = ((2 : ℕ) : ZMod (3 ^ n)) * xph n ξ j l := by
  unfold xph
  have : ((u2 n)⁻¹ ^ (l - 1 - 1) : (ZMod (3 ^ n))ˣ) = (u2 n)⁻¹ ^ (l - 1) * u2 n := by
    rw [show l - 1 - 1 = (l - 1) + (-1) by ring, zpow_add, zpow_neg_one, inv_inv]
  rw [this, Units.val_mul, u2_coe]; push_cast; ring

theorem theta_phase (n : ℕ) (ξ : ZMod (3 ^ n)) : Phase (theta n ξ) where
  bd j l := sfrac_abs _
  nine j l hj := by unfold theta; rw [xph_nine n ξ l hj]; simpa using sfrac_mul 9 (xph n ξ j l)
  two j l := by unfold theta; rw [xph_two n ξ j l]; simpa using sfrac_mul 2 (xph n ξ j l)

lemma unit_val_mod (n : ℕ) (hn : 1 ≤ n) (w : ZMod (3 ^ n)) (hw : IsUnit w) : w.val % 3 ≠ 0 := by
  intro h
  have hd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have hu := hw.map (ZMod.castHom hd (ZMod 3))
  have : (ZMod.castHom hd (ZMod 3)) w = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h
  rw [this] at hu; exact not_isUnit_zero hu

/-- `|sfrac (w 3^{n-1})| = 1/3` for a unit `w`. -/
lemma sfrac_third (n : ℕ) (hn : 1 ≤ n) (w : ZMod (3 ^ n)) (hw : IsUnit w) :
    |sfrac (w * 3 ^ (n - 1))| = 1 / 3 := by
  set r := w.val % 3 with hr
  have hr0 := unit_val_mod n hn w hw
  have hr3 : r < 3 := Nat.mod_lt _ (by norm_num)
  have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have he : w * 3 ^ (n - 1) = ((r * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val w, ← Nat.div_add_mod w.val 3]
    push_cast
    have : ((3 : ℕ) : ZMod (3 ^ n)) * 3 ^ (n - 1) = 0 := by
      rw [show ((3 : ℕ) : ZMod (3 ^ n)) * 3 ^ (n - 1) = ((3 * 3 ^ (n - 1) : ℕ) : ZMod (3 ^ n)) by push_cast; ring,
        ← hpow, ZMod.natCast_self]
    rw [hr]
    linear_combination ((w.val / 3 : ℕ) : ZMod (3 ^ n)) * this
  have hlt : r * 3 ^ (n - 1) < 3 ^ n := by rw [hpow]; nlinarith [pow_pos (by norm_num : 0 < 3) (n - 1)]
  have hv : (w * 3 ^ (n - 1)).val = r * 3 ^ (n - 1) := by rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold sfrac; rw [hv]
  have hq : ((r * 3 ^ (n - 1) : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) = r / 3 := by
    rw [hpow]; push_cast; field_simp
  rw [hq]
  have : r = 1 ∨ r = 2 := by omega
  rcases this with h | h
  · rw [h]
    have hr : round ((1:ℝ) / 3) = 0 := by rw [round_eq, Int.floor_eq_iff]; norm_num
    push_cast; rw [hr]; norm_num
  · rw [h]
    have hr : round ((2:ℝ) / 3) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
    push_cast; rw [hr]; norm_num [abs_of_neg]

/-- **Tao (7.16).** For `1 ≤ j` with `2j ≤ n + 1`, `3^{n+1-2j} |θ(j,l)| ≥ 1/3`. -/
theorem theta_lower (n : ℕ) (hn : 1 ≤ n) (ξ : ZMod (3 ^ n)) (hξ : IsUnit ξ) {j : ℤ} (l : ℤ)
    (hj : 1 ≤ j) (hjn : 2 * j ≤ n + 1) :
    1 / 3 ≤ (3 : ℝ) ^ (n + 1 - 2 * j).toNat * |theta n ξ j l| := by
  set e := (n + 1 - 2 * j).toNat
  set u : ZMod (3 ^ n) := (((u2 n)⁻¹ ^ (l - 1) : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n))
  have hw : IsUnit (ξ * u) := hξ.mul (Units.isUnit _)
  have heq : ((3 ^ e : ℕ) : ZMod (3 ^ n)) * xph n ξ j l = (ξ * u) * 3 ^ (n - 1) := by
    unfold xph
    have h9 : (9 : ZMod (3 ^ n)) ^ (j - 1).toNat = 3 ^ (2 * (j - 1).toNat) := by
      rw [pow_mul]; norm_num
    rw [h9, show n - 1 = e + 2 * (j - 1).toNat by omega, pow_add]; push_cast; ring
  obtain ⟨k, hk⟩ := sfrac_mul (3 ^ e) (xph n ξ j l)
  rw [heq] at hk
  have hk' := sfrac_third n hn _ hw
  rw [hk] at hk'
  change |((3 ^ e : ℕ) : ℝ) * theta n ξ j l + k| = 1 / 3 at hk'
  push_cast at hk'
  by_contra hlt; push_neg at hlt
  have habs : |(3:ℝ) ^ e * theta n ξ j l| < 1 / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 ^ e)]; exact hlt
  have h1 : |(k:ℝ)| < 1 := by
    have h2 : (k:ℝ) = ((3:ℝ) ^ e * theta n ξ j l + k) + (-((3:ℝ) ^ e * theta n ξ j l)) := by ring
    rw [h2]
    calc _ ≤ |(3:ℝ) ^ e * theta n ξ j l + k| + |-((3:ℝ) ^ e * theta n ξ j l)| := abs_add_le _ _
      _ < 1 := by rw [abs_neg]; linarith
  rw [← Int.cast_abs] at h1
  have h3 : |k| < 1 := by exact_mod_cast h1
  have hk0 : k = 0 := by rw [abs_lt] at h3; omega
  rw [hk0] at hk'; simp at hk'; linarith

/-- A black column always ends going up (Tao, proof of Lemma 7.4). -/
theorem theta_up (n : ℕ) (hn : 1 ≤ n) (ξ : ZMod (3 ^ n)) (hξ : IsUnit ξ) {ε : ℝ} (hε : ε ≤ 1 / 8)
    {j : ℤ} (l : ℤ) (hj : 1 ≤ j) (hjn : 2 * j ≤ n + 1) :
    ∃ k : ℕ, ε < |theta n ξ j (l + k)| := by
  by_contra hall; push_neg at hall
  have P := theta_phase n ξ
  have hdbl : ∀ k : ℕ, |theta n ξ j l| = 2 ^ k * |theta n ξ j (l + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e := P.e2 (j := j) (l := l + (k + 1 : ℕ)) (by have := hall (k + 1); linarith)
      rw [show l + ((k + 1 : ℕ) : ℤ) - 1 = l + k by push_cast; ring] at e
      rw [ih, e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  set e := (n + 1 - 2 * j).toNat
  have hlow := theta_lower n hn ξ hξ (l + (2 * e + 2 : ℕ)) hj hjn
  have h1 := hdbl (2 * e + 2)
  have hb : |theta n ξ j l| ≤ 1 / 2 := P.bd _ _
  have hpos : (0:ℝ) < 2 ^ (2 * e + 2) := by positivity
  have h3 : (3:ℝ) ^ e * |theta n ξ j (l + (2 * e + 2 : ℕ))| ≤ 3 ^ e / 2 ^ (2 * e + 3) := by
    have : |theta n ξ j (l + (2 * e + 2 : ℕ))| ≤ 1 / 2 ^ (2 * e + 3) := by
      rw [pow_succ, le_div_iff₀ (by positivity)]; nlinarith
    calc _ ≤ 3 ^ e * (1 / 2 ^ (2 * e + 3)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h4 : (3:ℝ) ^ e / 2 ^ (2 * e + 3) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (3:ℝ) ^ e * 3 < 4 ^ e * 8 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 4) e
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) e]
    calc (3:ℝ) ^ e * 3 < 4 ^ e * 8 := this
      _ = 1 * 2 ^ (2 * e + 3) := by rw [pow_add, pow_mul]; norm_num
  linarith

/-- **Tao, Lemma 7.4 for the Collatz phase.** Every black point of `θ = θ_{n,ξ}` with
`1 ≤ j`, `2j ≤ n+1` lies in a black triangle with a white collar of box radius `R`. -/
theorem theta_black_triangle (n : ℕ) (hn : 1 ≤ n) (ξ : ZMod (3 ^ n)) (hξ : IsUnit ξ)
    {ε : ℝ} (hε : ε ≤ 1 / 100) (R : ℕ) (hR : 18 ^ R * ε ≤ 1 / 100) {j l : ℤ} (hj : 1 ≤ j)
    (hjn : 2 * j ≤ n + 1) (hb : |theta n ξ j l| ≤ ε) :
    ∃ j0 l0 : ℤ, 1 ≤ j0 ∧ tri (theta n ξ) ε j0 l0 j l ∧
      (∀ x y, tri (theta n ξ) ε j0 l0 x y → |theta n ξ x y| ≤ ε) ∧
      ∀ x y x0 y0 : ℤ, 1 ≤ x → tri (theta n ξ) ε j0 l0 x0 y0 → |x - x0| ≤ R → |y - y0| ≤ R →
        |theta n ξ x y| ≤ ε → tri (theta n ξ) ε j0 l0 x y :=
  black_triangle (theta_phase n ξ) hε R hR hj hb (theta_up n hn ξ hξ (by linarith) l hj hjn)

end CollatzConjecture.TaoTriangles
