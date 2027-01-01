import Mathlib

/-! # Geometry of black triangles near the top edge of a large triangle (Tao, Lemma 7.10)

Abstract setting. A *block* of a set `Bad ⊆ ℤ²` is a triangle
`Tri j₀ l₀ u = {(j₀+a, l₀-b) : 9^a 2^b u ≤ 1}` (`u > 0`) contained in `Bad`, such that every bad
point within box distance `R` of it lies in it (the white collar of Tao's Lemma 7.4, proved for
the Collatz phase in `TaoBlackTriangles`).

* `blk_sub` : two blocks that meet are equal as sets (so blocks are disjoint or equal);
* `big_corner` : a block of size `u ≤ 2^{-S}` meeting the strip of height `H` just above the top
  edge of a block `Δ`, at a column at least `H` inside `Δ`'s top row, has its corner column within
  `H` to the left of the meeting point and its corner row more than `S` above `Δ`'s top;
* `big_sep` : the corner columns of two such distinct big blocks are more than `(S-H)/4` apart.

These are the deterministic inputs to Tao's Lemma 7.10 ("large triangles are rarely encountered
shortly after a lengthy crossing"), here with explicit constants. -/

namespace CollatzConjecture.TaoGeom

/-- Tao's triangle with corner `(j₀,l₀)`, in multiplicative form. -/
def Tri (j0 l0 : ℤ) (u : ℝ) (x y : ℤ) : Prop :=
  ∃ a b : ℕ, x = j0 + a ∧ y = l0 - b ∧ (9 : ℝ) ^ a * 2 ^ b * u ≤ 1

/-- A block of `Bad`: a triangle inside `Bad` with a collar of radius `R`. -/
structure Blk (Bad : ℤ → ℤ → Prop) (R : ℕ) (j0 l0 : ℤ) (u : ℝ) : Prop where
  pos : 0 < u
  sub : ∀ x y, Tri j0 l0 u x y → Bad x y
  collar : ∀ x y x0 y0, Tri j0 l0 u x0 y0 → |x - x0| ≤ R → |y - y0| ≤ R → Bad x y →
    Tri j0 l0 u x y

lemma tri_iff {j0 l0 x y : ℤ} {u : ℝ} :
    Tri j0 l0 u x y ↔ j0 ≤ x ∧ y ≤ l0 ∧ (9 : ℝ) ^ (x - j0).toNat * 2 ^ (l0 - y).toNat * u ≤ 1 := by
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    refine ⟨by omega, by omega, ?_⟩
    rwa [show (j0 + a - j0).toNat = a by omega, show (l0 - (l0 - b)).toNat = b by omega]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x - j0).toNat, (l0 - y).toNat, by omega, by omega, h3⟩

lemma tri_mono {j0 l0 x y x' y' : ℤ} {u : ℝ} (hu : 0 ≤ u) (h : Tri j0 l0 u x y)
    (h1 : j0 ≤ x') (h2 : x' ≤ x) (h3 : y ≤ y') (h4 : y' ≤ l0) : Tri j0 l0 u x' y' := by
  rw [tri_iff] at h ⊢
  refine ⟨h1, h4, le_trans ?_ h.2.2⟩
  gcongr
  · norm_num
  · omega
  · norm_num
  · omega

section blocks
variable {Bad : ℤ → ℤ → Prop} {R : ℕ} {j0 l0 : ℤ} {u : ℝ}

/-- Walking through bad points in unit steps from a point of a block stays in the block. -/
lemma blk_path (B : Blk Bad R j0 l0 u) (hR : 1 ≤ R) (dx dy : ℤ) (hdx : |dx| ≤ 1) (hdy : |dy| ≤ 1)
    (x0 y0 : ℤ) (h0 : Tri j0 l0 u x0 y0) :
    ∀ n : ℕ, (∀ i : ℕ, i ≤ n → Bad (x0 + i * dx) (y0 + i * dy)) →
      Tri j0 l0 u (x0 + n * dx) (y0 + n * dy) := by
  intro n
  induction n with
  | zero => intro _; simpa using h0
  | succ n ih =>
    intro hb
    have hn := ih fun i hi => hb i (by omega)
    refine B.collar _ _ _ _ hn ?_ ?_ (hb (n + 1) le_rfl)
    · rw [show x0 + ((n + 1 : ℕ) : ℤ) * dx - (x0 + n * dx) = dx by push_cast; ring]
      exact hdx.trans (by exact_mod_cast hR)
    · rw [show y0 + ((n + 1 : ℕ) : ℤ) * dy - (y0 + n * dy) = dy by push_cast; ring]
      exact hdy.trans (by exact_mod_cast hR)

/-- **Blocks that meet are equal** (one inclusion; apply twice). -/
theorem blk_sub {j1 l1 : ℤ} {u1 : ℝ} (B0 : Blk Bad R j0 l0 u) (B1 : Blk Bad R j1 l1 u1)
    (hR : 1 ≤ R) {xp yp : ℤ} (hp0 : Tri j0 l0 u xp yp) (hp1 : Tri j1 l1 u1 xp yp) :
    ∀ x y, Tri j1 l1 u1 x y → Tri j0 l0 u x y := by
  intro xq yq hq
  have hu1 := B1.pos.le
  have hp1' := tri_iff.mp hp1
  have hq' := tri_iff.mp hq
  -- left along row yp to column j1
  have s1 := blk_path B0 hR (-1) 0 (by norm_num) (by norm_num) xp yp hp0 (xp - j1).toNat
    (fun i hi => B1.sub _ _ (tri_mono hu1 hp1 (by omega) (by omega) (by omega) (by omega)))
  rw [show xp + ((xp - j1).toNat : ℤ) * -1 = j1 by omega, mul_zero, add_zero] at s1
  -- up along column j1 to row l1
  have s2 := blk_path B0 hR 0 1 (by norm_num) (by norm_num) j1 yp s1 (l1 - yp).toNat
    (fun i hi => B1.sub _ _ (tri_mono hu1 hp1 (by omega) (by omega) (by omega) (by omega)))
  rw [show yp + ((l1 - yp).toNat : ℤ) * 1 = l1 by omega, mul_zero, add_zero] at s2
  -- right along row l1 to column xq
  have s3 := blk_path B0 hR 1 0 (by norm_num) (by norm_num) j1 l1 s2 (xq - j1).toNat
    (fun i hi => B1.sub _ _ (tri_mono hu1 hq (by omega) (by omega) (by omega) (by omega)))
  rw [show j1 + ((xq - j1).toNat : ℤ) * 1 = xq by omega, mul_zero, add_zero] at s3
  -- down along column xq to row yq
  have s4 := blk_path B0 hR 0 (-1) (by norm_num) (by norm_num) xq l1 s3 (l1 - yq).toNat
    (fun i hi => B1.sub _ _ (tri_mono hu1 hq (by omega) (by omega) (by omega) (by omega)))
  rwa [show l1 + ((l1 - yq).toNat : ℤ) * -1 = yq by omega, mul_zero, add_zero] at s4

/-- Blocks that meet have the same corner. -/
theorem blk_corner {j1 l1 : ℤ} {u1 : ℝ} (B0 : Blk Bad R j0 l0 u) (B1 : Blk Bad R j1 l1 u1)
    (hR : 1 ≤ R) {xp yp : ℤ} (hp0 : Tri j0 l0 u xp yp) (hp1 : Tri j1 l1 u1 xp yp) :
    j0 = j1 ∧ l0 = l1 := by
  have c0 : Tri j0 l0 u j0 l0 := tri_mono B0.pos.le hp0 le_rfl (tri_iff.mp hp0).1
    (tri_iff.mp hp0).2.1 le_rfl
  have c1 : Tri j1 l1 u1 j1 l1 := tri_mono B1.pos.le hp1 le_rfl (tri_iff.mp hp1).1
    (tri_iff.mp hp1).2.1 le_rfl
  have a := tri_iff.mp (blk_sub B0 B1 hR hp0 hp1 _ _ c1)
  have b := tri_iff.mp (blk_sub B1 B0 hR hp1 hp0 _ _ c0)
  exact ⟨by omega, by omega⟩

end blocks

/-! ### Big blocks just above the top edge of a block -/

section near
variable {Bad : ℤ → ℤ → Prop} {R : ℕ} {jD lD : ℤ} {uD : ℝ}

/-- `(x',y')` lies in the strip of height `H` above the top edge of `Δ = Tri jD lD uD`, at a
column at least `H` inside the top row of `Δ`. -/
def Near (jD lD : ℤ) (uD : ℝ) (H : ℕ) (x y : ℤ) : Prop :=
  lD < y ∧ y ≤ lD + H ∧ jD + H ≤ x ∧ (9 : ℝ) ^ (x - jD).toNat * uD ≤ 1

lemma pow_lt_of {H : ℕ} {m : ℕ} (h : (9 : ℝ) ^ m < 2 ^ H) : m < H := by
  by_contra hc; push_neg at hc
  have : (2 : ℝ) ^ H ≤ 9 ^ m :=
    (pow_le_pow_right₀ (by norm_num) hc).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  linarith

/-- **Position of a big block met just above `Δ`.** -/
theorem big_corner (BD : Blk Bad R jD lD uD) (hR : 1 ≤ R) {H S : ℕ} {j1 l1 : ℤ} {u1 : ℝ}
    (B1 : Blk Bad R j1 l1 u1) (hbig : u1 ≤ (1 / 2) ^ S) {x y : ℤ} (hz : Tri j1 l1 u1 x y)
    (hn : Near jD lD uD H x y) : jD ≤ j1 ∧ x < j1 + H ∧ lD + S < l1 := by
  obtain ⟨hy1, hy2, hx1, hx2⟩ := hn
  obtain ⟨hj1, hl1, hz3⟩ := tri_iff.mp hz
  have hu1 := B1.pos
  set c := max j1 jD with hc
  have hcx : c ≤ x := max_le hj1 (by omega)
  -- `(c, lD)` is in `Δ` but not in the big block
  have hcD : Tri jD lD uD c lD := by
    rw [tri_iff]; refine ⟨le_max_right _ _, le_rfl, ?_⟩
    rw [show (lD - lD).toNat = 0 by simp, pow_zero, mul_one]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
      BD.pos.le) hx2
    have : c ≤ x := hcx
    exact Int.toNat_le_toNat (by omega)
  have hnot : ¬ Tri j1 l1 u1 c lD := by
    intro h
    have := tri_iff.mp (blk_sub BD B1 hR hcD h x y hz)
    omega
  have hgt : 1 < (9 : ℝ) ^ (c - j1).toNat * 2 ^ (l1 - lD).toNat * u1 := by
    by_contra hle; push_neg at hle
    exact hnot (tri_iff.mpr ⟨le_max_left _ _, by omega, hle⟩)
  -- compare with the point `(x,y)` of the big block
  have e1 : (x - j1).toNat = (x - c).toNat + (c - j1).toNat := by omega
  have e2 : (l1 - lD).toNat = (l1 - y).toNat + (y - lD).toNat := by omega
  rw [e1, pow_add] at hz3
  rw [e2, pow_add] at hgt
  have hlt : (9 : ℝ) ^ (x - c).toNat < 2 ^ (y - lD).toNat := by
    by_contra hc'; push_neg at hc'
    have hP : 0 < (9 : ℝ) ^ (c - j1).toNat * 2 ^ (l1 - y).toNat * u1 := by positivity
    have : (9 : ℝ) ^ (c - j1).toNat * (2 ^ (l1 - y).toNat * 2 ^ (y - lD).toNat) * u1 ≤
        9 ^ (x - c).toNat * 9 ^ (c - j1).toNat * 2 ^ (l1 - y).toNat * u1 := by
      have := mul_le_mul_of_nonneg_left hc' hP.le
      nlinarith
    linarith
  have hlt' : (9 : ℝ) ^ (x - c).toNat < 2 ^ H :=
    hlt.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hxc := pow_lt_of hlt'
  have hjc : c = j1 := by
    by_contra hne
    have : c = jD := by rw [hc]; rcases max_choice j1 jD with h | h <;> [exact absurd h hne; exact h]
    omega
  refine ⟨by rw [← hjc]; exact le_max_right _ _, by omega, ?_⟩
  -- the corner row
  rw [hjc, show (j1 - j1).toNat = 0 by simp, pow_zero, one_mul, ← pow_add, ← e2] at hgt
  have h2 : (2 : ℝ) ^ S < 2 ^ (l1 - lD).toNat := by
    have hS : (2 : ℝ) ^ S * u1 ≤ 1 := by
      calc (2 : ℝ) ^ S * u1 ≤ 2 ^ S * (1 / 2) ^ S := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have : 0 < (2 : ℝ) ^ S := by positivity
    nlinarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  omega

/-- **Separation of big blocks met just above `Δ`.** -/
theorem big_sep (BD : Blk Bad R jD lD uD) (hR : 1 ≤ R) {H S q : ℕ} (hq : H + 4 * q ≤ S)
    {j1 l1 j2 l2 : ℤ} {u1 u2 : ℝ} (B1 : Blk Bad R j1 l1 u1) (B2 : Blk Bad R j2 l2 u2)
    (hb1 : u1 ≤ (1 / 2) ^ S) (hb2 : u2 ≤ (1 / 2) ^ S) {x1 y1 x2 y2 : ℤ}
    (hz1 : Tri j1 l1 u1 x1 y1) (hz2 : Tri j2 l2 u2 x2 y2)
    (hn1 : Near jD lD uD H x1 y1) (hn2 : Near jD lD uD H x2 y2) (h12 : j1 < j2) :
    j1 + q < j2 := by
  by_contra hc; push_neg at hc
  obtain ⟨-, -, hL1⟩ := big_corner BD hR B1 hb1 hz1 hn1
  obtain ⟨-, -, hL2⟩ := big_corner BD hR B2 hb2 hz2 hn2
  set ls := lD + H + 4 * q with hls
  -- row `ls` meets both blocks at column `j2`
  have row : ∀ {j l : ℤ} {u : ℝ} {x y : ℤ}, 0 < u → Tri j l u x y → y ≤ lD + H →
      lD + S < l → (2 : ℝ) ^ (l - ls).toNat * u ≤ (1 / 16) ^ q := by
    intro j l u x y hu hz hy hL
    obtain ⟨-, hyl, h3⟩ := tri_iff.mp hz
    have h9 : (1 : ℝ) ≤ 9 ^ (x - j).toNat := one_le_pow₀ (by norm_num)
    have hp : (0 : ℝ) ≤ 2 ^ (l - y).toNat * u := by positivity
    have h4 : (2 : ℝ) ^ (l - y).toNat * u ≤ 1 := by
      calc (2 : ℝ) ^ (l - y).toNat * u ≤ 9 ^ (x - j).toNat * (2 ^ (l - y).toNat * u) :=
            le_mul_of_one_le_left hp h9
        _ = _ := by ring
        _ ≤ 1 := h3
    have e : (l - y).toNat = (l - ls).toNat + (4 * q + (lD + H - y).toNat) := by omega
    rw [e, pow_add, pow_add, pow_mul] at h4
    have h1 : (1 : ℝ) ≤ 2 ^ (lD + H - y).toNat := one_le_pow₀ (by norm_num)
    have hA : (0 : ℝ) ≤ 2 ^ (l - ls).toNat * u := by positivity
    have h16 : ((2 : ℝ) ^ 4) ^ q = 16 ^ q := by norm_num
    rw [h16] at h4
    have h5 : (2 : ℝ) ^ (l - ls).toNat * u * 16 ^ q ≤ 1 := by
      calc (2 : ℝ) ^ (l - ls).toNat * u * 16 ^ q ≤
            2 ^ (l - ls).toNat * u * 16 ^ q * 2 ^ (lD + H - y).toNat :=
            le_mul_of_one_le_right (by positivity) h1
        _ = 2 ^ (l - ls).toNat * (16 ^ q * 2 ^ (lD + H - y).toNat) * u := by ring
        _ ≤ 1 := h4
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    exact h5
  have r1 := row B1.pos hz1 hn1.2.1 hL1
  have r2 := row B2.pos hz2 hn2.2.1 hL2
  have t1 : Tri j1 l1 u1 j2 ls := by
    rw [tri_iff]; refine ⟨h12.le, by omega, ?_⟩
    have h9 : (9 : ℝ) ^ (j2 - j1).toNat ≤ 9 ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (9 : ℝ) ^ (j2 - j1).toNat * 2 ^ (l1 - ls).toNat * u1
        = 9 ^ (j2 - j1).toNat * (2 ^ (l1 - ls).toNat * u1) := by ring
      _ ≤ 9 ^ q * (1 / 16) ^ q := mul_le_mul h9 r1 (by have := B1.pos; positivity) (by positivity)
      _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have t2 : Tri j2 l2 u2 j2 ls := by
    rw [tri_iff]; refine ⟨le_rfl, by omega, ?_⟩
    rw [show (j2 - j2).toNat = 0 by simp, pow_zero, one_mul]
    exact r2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have := (blk_corner B1 B2 hR t1 t2).1
  omega

end near

end CollatzConjecture.TaoGeom
