import Mathlib
import Collatz.Community.Ledger.TaoBlackTriangles
import Collatz.Community.Ledger.TaoTriangleGeom
import Collatz.Community.Ledger.RealPlaceThetaCore

/-! # Real-place black triangles lie in collared blocks (lean-a3e4b54dd842)

The real-place phase `th(j,l)` = signed fractional part of `3^(t+2j-2) / 2^l`, on integer
coordinates (`thZ`), is a `TaoTriangles.Phase` (`thZ_phase`), so Tao's Lemma 7.4
(`TaoTriangles.black_triangle`) applies once a black column is shown to end going up.

* `RBlack t j l`: `1 ≤ j`, `1 ≤ l`, `|th| ≤ eps` and `raw > 1/2` (equivalently
  `l < e·log₂3 + 1`, `e = t+2j-2`; see `half_lt_rawZ_iff_line`).
* `rblack_blk`: every `RBlack` point lies in a block `TaoGeom.Blk (RBlack t) 5`.
* `RBad` is the part's set (`l < e·log₂3 − 1`); `rbad_rblack : RBad ⊆ RBlack`, hence
  `rbad_blk`: every `RBad` point lies in a block of `RBlack t` with collar `5`.
* `not_blk_rbad_of_near_one`: the part's literal form "every `RBad` point lies in a
  `Blk RBad R`" FAILS at any column `j` whose row `L` has `1 - eps/18 ≤ 3^e/2^L < 1`; such
  `(e, L)` exist (e.g. `e = 397573379`, `L = 630138897`, a convergent of `log₂3`, paper/exact
  replay in the critique note). The two-row shift of the line in `RBlack` is what repairs it.

Proof of `rblack_blk` follows `TaoThetaBlocks.theta_blk` (ledger), with `theta_up` replaced by
the halving argument from `raw > 1/2`, and rows `≥ 1` kept because `th ≠ 0` there while
`th = 0` on rows `≤ 0`. Collatz is not proved; both open steps remain open. -/

namespace CollatzConjecture.RealPlaceBlocks
open CollatzConjecture.TaoTriangles CollatzConjecture.TaoGeom
open CollatzConjecture.RealPlaceThetaCore (signedFrac eps eps_pos eps_value)

/-- The exponent `e = t + 2j - 2` (as a natural; equals it for `j ≥ 1`). -/
def ex (t : ℕ) (j : ℤ) : ℕ := ((t : ℤ) + 2 * j - 2).toNat

lemma ex_succ (t : ℕ) {j : ℤ} (hj : 1 ≤ j) : ex t (j + 1) = ex t j + 2 := by
  unfold ex; omega

lemma ex_add (t : ℕ) {j : ℤ} (hj : 1 ≤ j) (a : ℕ) : ex t (j + a) = ex t j + 2 * a := by
  unfold ex; omega

/-- Raw value `3^(t+2j-2) / 2^l` on integer coordinates. -/
noncomputable def rawZ (t : ℕ) (j l : ℤ) : ℝ := (3 : ℝ) ^ ex t j / (2 : ℝ) ^ l

/-- The real-place phase on integer coordinates. -/
noncomputable def thZ (t : ℕ) (j l : ℤ) : ℝ := signedFrac (rawZ t j l)

lemma rawZ_pos (t : ℕ) (j l : ℤ) : 0 < rawZ t j l := by unfold rawZ; positivity

lemma rawZ_succ_j (t : ℕ) {j : ℤ} (hj : 1 ≤ j) (l : ℤ) :
    rawZ t (j + 1) l = 9 * rawZ t j l := by
  unfold rawZ; rw [ex_succ t hj, pow_add]; ring

lemma rawZ_pred_l (t : ℕ) (j l : ℤ) : rawZ t j (l - 1) = 2 * rawZ t j l := by
  unfold rawZ
  rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp

lemma rawZ_shift (t : ℕ) {j : ℤ} (hj : 1 ≤ j) (l : ℤ) (a b : ℕ) :
    rawZ t (j + a) (l - b) = 9 ^ a * 2 ^ b * rawZ t j l := by
  unfold rawZ
  rw [ex_add t hj a, pow_add, pow_mul, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  norm_num
  field_simp

lemma rawZ_add_l (t : ℕ) (j l : ℤ) (k : ℕ) : rawZ t j (l + k) * 2 ^ k = rawZ t j l := by
  unfold rawZ
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  field_simp

/-- Signed fractional part of an integer multiple, modulo an integer. -/
lemma signedFrac_mul (c : ℤ) (x : ℝ) :
    ∃ k : ℤ, signedFrac (c * x) = c * signedFrac x + k := by
  refine ⟨c * round x - round ((c : ℝ) * x), ?_⟩
  unfold signedFrac; push_cast; ring

/-- The real-place phase satisfies Tao's standing hypotheses. -/
theorem thZ_phase (t : ℕ) : Phase (thZ t) where
  bd j l := abs_sub_round _
  nine j l hj := by
    unfold thZ; rw [rawZ_succ_j t hj]
    simpa using signedFrac_mul 9 (rawZ t j l)
  two j l := by
    unfold thZ; rw [rawZ_pred_l]
    simpa using signedFrac_mul 2 (rawZ t j l)

/-- On rows `l ≤ 0` the raw value is an integer, so the phase vanishes. -/
lemma thZ_eq_zero_of_nonpos (t : ℕ) (j : ℤ) {l : ℤ} (hl : l ≤ 0) : thZ t j l = 0 := by
  unfold thZ signedFrac rawZ
  have h : (3 : ℝ) ^ ex t j / (2 : ℝ) ^ l = (((3 : ℤ) ^ ex t j * 2 ^ (-l).toNat : ℤ) : ℝ) := by
    have : l = -(((-l).toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [this, zpow_neg, zpow_natCast]
    push_cast; field_simp
  rw [h, round_intCast]; simp

/-- On rows `l ≥ 1` the phase never vanishes (`3^e` is odd). -/
lemma thZ_ne_zero_of_pos (t : ℕ) (j : ℤ) {l : ℤ} (hl : 1 ≤ l) : thZ t j l ≠ 0 := by
  unfold thZ signedFrac rawZ
  intro h
  set n := round ((3 : ℝ) ^ ex t j / (2 : ℝ) ^ l)
  have hl' : l = (((l.toNat : ℕ)) : ℤ) := by omega
  have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  have e1 : (3 : ℝ) ^ ex t j = n * (2 : ℝ) ^ l := by
    have : (3 : ℝ) ^ ex t j / (2 : ℝ) ^ l = n := by linarith
    field_simp at this; linarith
  rw [hl', zpow_natCast] at e1
  have e2 : (3 : ℤ) ^ ex t j = n * 2 ^ l.toNat := by exact_mod_cast e1
  have hd : (2 : ℤ) ∣ 3 ^ ex t j := by
    rw [e2]; exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
  have hodd : Odd ((3 : ℤ) ^ ex t j) := Odd.pow (by decide)
  exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)

/-- A small nonnegative raw value is its own phase. -/
lemma thZ_eq_rawZ {t : ℕ} {j l : ℤ} (h : rawZ t j l < 1 / 2) : thZ t j l = rawZ t j l := by
  unfold thZ signedFrac
  rw [round_eq_zero_iff.mpr ⟨by linarith [rawZ_pos t j l], h⟩]; simp

lemma eps_lt_quarter : eps < 1 / 4 := by rw [eps_value]; norm_num

/-- A black column started at `raw > 1/2` ends going up. -/
theorem thZ_up (t : ℕ) {j l : ℤ} (h : 1 / 2 < rawZ t j l) :
    ∃ k : ℕ, eps < |thZ t j (l + k)| := by
  have hex : ∃ k : ℕ, rawZ t j (l + k) < 1 / 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * rawZ t j l) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have := rawZ_add_l t j l n
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    by_contra hc; push Not at hc
    nlinarith
  classical
  set k := Nat.find hex
  have hk : rawZ t j (l + k) < 1 / 2 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    have := hk; rw [show k = 0 from h0] at this; simp at this; linarith
  have hprev : ¬ rawZ t j (l + (k - 1 : ℕ)) < 1 / 2 := Nat.find_min hex (by omega)
  push Not at hprev
  have hrel : rawZ t j (l + (k - 1 : ℕ)) = 2 * rawZ t j (l + k) := by
    rw [← rawZ_pred_l]; congr 1; push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0)]; ring
  refine ⟨k, ?_⟩
  rw [thZ_eq_rawZ hk, abs_of_pos (rawZ_pos _ _ _)]
  linarith [eps_lt_quarter]

/-- Black points with `j,l ≥ 1` below the shifted line `raw > 1/2`. -/
def RBlack (t : ℕ) (j l : ℤ) : Prop :=
  1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps ∧ 1 / 2 < rawZ t j l

lemma eps_R5 : (18 : ℝ) ^ 5 * eps ≤ 1 / 100 := by rw [eps_value]; norm_num

lemma eps_le : eps ≤ 1 / 100 := by rw [eps_value]; norm_num

/-- `TaoTriangles.tri` with `ε` versus `TaoGeom.Tri` with `u = |t j0 l0| / ε`. -/
lemma tri_shift0 (t : ℕ) {ε : ℝ} (hε : 0 < ε) {J0 L0 x y : ℤ} :
    tri (thZ t) ε J0 L0 x y ↔ Tri J0 L0 (|thZ t J0 L0| / ε) x y := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a, b, h1, h2, ?_⟩
    rw [mul_div_assoc', div_le_one hε]; exact h3
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨a, b, h1, h2, ?_⟩
    rw [mul_div_assoc', div_le_one hε] at h3; exact h3

/-- **Real-place Lemma 7.2'.** Every point of `RBlack t` lies in a block of `RBlack t`
with collar `5` (in `TaoGeom`'s coordinates). -/
theorem rblack_blk (t : ℕ) {j l : ℤ} (hb : RBlack t j l) :
    ∃ j0 l0 : ℤ, ∃ u : ℝ, Blk (RBlack t) 5 j0 l0 u ∧ Tri j0 l0 u j l := by
  obtain ⟨hj, hl, hbx, hraw⟩ := hb
  have P := thZ_phase t
  obtain ⟨J0, L0, hJ0, htri, hblack, hcol⟩ :=
    black_triangle P eps_le 5 eps_R5 hj hbx (thZ_up t hraw)
  have he0 := eps_pos
  -- the corner lies on a row `≥ 1`, so its phase is nonzero
  obtain ⟨a0, b0, hja, hlb, hab0⟩ := htri
  have hL0 : 1 ≤ L0 := by omega
  have hpos : 0 < |thZ t J0 L0| := abs_pos.mpr (thZ_ne_zero_of_pos t J0 hL0)
  -- the corner has `raw > 1/2`
  have hcraw : 1 / 2 < rawZ t J0 L0 := by
    by_contra hc; push Not at hc
    have h91 : (1 : ℝ) ≤ 9 ^ a0 * 2 ^ b0 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have hcb : |thZ t J0 L0| ≤ eps := hblack J0 L0 ⟨0, 0, by simp, by simp, by
      simp only [pow_zero, one_mul]; nlinarith [abs_nonneg (thZ t J0 L0)]⟩
    rcases lt_or_eq_of_le hc with hlt | heq
    · rw [thZ_eq_rawZ hlt, abs_of_pos (rawZ_pos _ _ _)] at hcb
      have hsh := rawZ_shift t hJ0 L0 a0 b0
      rw [← hja, ← hlb] at hsh
      have h2 : rawZ t j l ≤ eps := by
        rw [hsh]
        calc 9 ^ a0 * 2 ^ b0 * rawZ t J0 L0 = 9 ^ a0 * 2 ^ b0 * |thZ t J0 L0| := by
              rw [thZ_eq_rawZ hlt, abs_of_pos (rawZ_pos _ _ _)]
          _ ≤ eps := hab0
      linarith [eps_lt_quarter]
    · have : thZ t J0 L0 = -(1 / 2) := by
        unfold thZ signedFrac; rw [heq]
        have : round ((1:ℝ) / 2) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
        rw [this]; norm_num
      rw [this] at hcb; norm_num at hcb; linarith [eps_lt_quarter]
  have hsub : ∀ x y, tri (thZ t) eps J0 L0 x y → RBlack t x y := by
    rintro x y ⟨a, b, rfl, rfl, hab⟩
    have hblk := hblack _ _ ⟨a, b, rfl, rfl, hab⟩
    refine ⟨by omega, ?_, hblk, ?_⟩
    · -- row `≥ 1`: exact doubling down the column keeps the phase nonzero
      by_contra hrow; push Not at hrow
      have h9 : (9 : ℝ) ^ a * 2 ^ b * |thZ t J0 L0| < 1 / 2 := by
        linarith [eps_lt_quarter]
      have hex := P.exact hJ0 a b h9
      have hz := thZ_eq_zero_of_nonpos t (J0 + a) (show L0 - b ≤ 0 by omega)
      rw [hz] at hex
      have : (9 : ℝ) ^ a * 2 ^ b * thZ t J0 L0 ≠ 0 :=
        mul_ne_zero (by positivity) (thZ_ne_zero_of_pos t J0 hL0)
      exact this hex.symm
    · rw [rawZ_shift t hJ0 L0 a b]
      have h1 : (1 : ℝ) ≤ 9 ^ a * 2 ^ b :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
      nlinarith
  refine ⟨J0, L0, |thZ t J0 L0| / eps, ⟨div_pos hpos he0, ?_, ?_⟩, ?_⟩
  · intro x y h
    exact hsub x y ((tri_shift0 t he0).mpr h)
  · intro x y x0 y0 h0 hx hy hb'
    have := hcol x y x0 y0 hb'.1 ((tri_shift0 t he0).mpr h0) hx hy hb'.2.2.1
    exact (tri_shift0 t he0).mp this
  · exact (tri_shift0 t he0).mp ⟨a0, b0, hja, hlb, hab0⟩

/-- The part's bad set: `j,l ≥ 1`, `|th| ≤ eps`, below the line `l < e·log₂3 − 1`. -/
def RBad (t : ℕ) (j l : ℤ) : Prop :=
  1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps ∧ (l : ℝ) < (ex t j : ℝ) * Real.logb 2 3 - 1

/-- `raw > c·2^?`: the line in logarithmic form versus the raw value. -/
lemma rawZ_gt_iff (t : ℕ) (j l : ℤ) (s : ℤ) :
    (2 : ℝ) ^ s < rawZ t j l ↔ ((l + s : ℤ) : ℝ) < (ex t j : ℝ) * Real.logb 2 3 := by
  have h3 : (3 : ℝ) ^ ex t j = (2 : ℝ) ^ ((ex t j : ℝ) * Real.logb 2 3) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ l = (2 : ℝ) ^ (((l + s : ℤ) : ℝ)) := by
    rw [Real.rpow_intCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
  unfold rawZ
  rw [lt_div_iff₀ (by positivity), h2, h3]
  exact Real.rpow_lt_rpow_left_iff (by norm_num)

/-- `RBad ⊆ RBlack`: below the part's line, `raw > 2 > 1/2`. -/
theorem rbad_rblack (t : ℕ) {j l : ℤ} (h : RBad t j l) : RBlack t j l := by
  obtain ⟨hj, hl, hb, hline⟩ := h
  refine ⟨hj, hl, hb, ?_⟩
  have : (2 : ℝ) ^ (1 : ℤ) < rawZ t j l := by
    rw [rawZ_gt_iff]; push_cast; linarith
  norm_num at this; linarith

/-- The shifted line `raw > 1/2` in the part's logarithmic form: `l < e·log₂3 + 1`. -/
theorem half_lt_rawZ_iff_line (t : ℕ) (j l : ℤ) :
    1 / 2 < rawZ t j l ↔ (l : ℝ) < (ex t j : ℝ) * Real.logb 2 3 + 1 := by
  have h := rawZ_gt_iff t j l (-1)
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h
  rw [h]; push_cast; constructor <;> intro h <;> linarith

/-- **Every point of the part's `RBad` lies in a block of `RBlack t` with collar `5`.** -/
theorem rbad_blk (t : ℕ) {j l : ℤ} (h : RBad t j l) :
    ∃ j0 l0 : ℤ, ∃ u : ℝ, Blk (RBlack t) 5 j0 l0 u ∧ Tri j0 l0 u j l :=
  rblack_blk t (rbad_rblack t h)

/-- **The literal statement fails near the line.** If at column `j ≥ 1` some row `L` has
`1 - eps/18 ≤ 3^e/2^L < 1`, then the `RBad` point `(j, L-2)` lies in no block of `RBad`
with collar `R ≥ 1`: the `RBad` cell `(j+1, L-1)` is within distance `1` of it, but every
triangle inside `RBad` through `(j, L-2)` has its corner on row `L-2`. -/
theorem not_blk_rbad_of_near_one (t : ℕ) {j L : ℤ} (hj : 1 ≤ j) (hL : 3 ≤ L)
    (hlo : 1 - eps / 18 ≤ rawZ t j L) (hhi : rawZ t j L < 1) {R : ℕ} (hR : 1 ≤ R) :
    RBad t j (L - 2) ∧
      ¬ ∃ j0 l0 : ℤ, ∃ u : ℝ, Blk (RBad t) R j0 l0 u ∧ Tri j0 l0 u j (L - 2) := by
  have he0 := eps_pos
  have hq := eps_lt_quarter
  -- raw values at the three cells
  have r1 : rawZ t j (L - 2) = 4 * rawZ t j L := by
    rw [show L - 2 = L - 1 - 1 by ring, rawZ_pred_l, rawZ_pred_l]; ring
  have r2 : rawZ t (j + 1) (L - 1) = 18 * rawZ t j L := by
    rw [rawZ_succ_j t hj, rawZ_pred_l]; ring
  have r3 : rawZ t j (L - 1) = 2 * rawZ t j L := rawZ_pred_l t j L
  -- phases: signed fractional parts of `4 raw` and `18 raw`
  have th1 : thZ t j (L - 2) = 4 * rawZ t j L - 4 := by
    unfold thZ signedFrac; rw [r1]
    have : round (4 * rawZ t j L) = 4 := by
      rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith
    rw [this]; norm_num
  have th2 : thZ t (j + 1) (L - 1) = 18 * rawZ t j L - 18 := by
    unfold thZ signedFrac; rw [r2]
    have : round (18 * rawZ t j L) = 18 := by
      rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> nlinarith
    rw [this]; norm_num
  have line_of : ∀ x y : ℤ, 2 < rawZ t x y → (y : ℝ) < (ex t x : ℝ) * Real.logb 2 3 - 1 := by
    intro x y h
    have := (rawZ_gt_iff t x y 1).mp (by norm_num; exact h)
    push_cast at this; linarith
  have notline : ∀ x y : ℤ, rawZ t x y ≤ 2 → ¬ (y : ℝ) < (ex t x : ℝ) * Real.logb 2 3 - 1 := by
    intro x y h hl
    have := (rawZ_gt_iff t x y 1).mpr (by push_cast; linarith)
    norm_num at this; linarith
  have hbad1 : RBad t j (L - 2) := by
    refine ⟨hj, by omega, ?_, line_of _ _ (by rw [r1]; linarith)⟩
    rw [th1, abs_of_nonpos (by linarith)]; linarith
  have hbad2 : RBad t (j + 1) (L - 1) := by
    refine ⟨by omega, by omega, ?_, line_of _ _ (by rw [r2]; linarith)⟩
    rw [th2, abs_of_nonpos (by linarith)]; linarith
  refine ⟨hbad1, ?_⟩
  rintro ⟨j0, l0, u, B, a, b, hja, hlb, hab⟩
  have hu := B.pos
  -- `(j, l0)` lies in the triangle, so `raw(j, l0) > 2`, forcing `l0 = L - 2`
  have hjl0 : Tri j0 l0 u j l0 := ⟨a, 0, hja, by simp, by
    have : (9 : ℝ) ^ a * 2 ^ 0 * u ≤ 9 ^ a * 2 ^ b * u := by
      gcongr; norm_num; omega
    linarith⟩
  have hl0 : l0 = L - 2 := by
    have hbl := (B.sub _ _ hjl0).2.2.2
    by_contra hne
    have hge : L - 1 ≤ l0 := by omega
    have hr : rawZ t j l0 ≤ 2 := by
      have hsh := rawZ_shift t hj l0 0 ((l0 - (L - 1)).toNat)
      simp only [Nat.cast_zero, add_zero, pow_zero, one_mul] at hsh
      rw [show l0 - (((l0 - (L - 1)).toNat : ℕ) : ℤ) = L - 1 by omega, r3] at hsh
      have h1 : (1 : ℝ) ≤ 2 ^ (l0 - (L - 1)).toNat := one_le_pow₀ (by norm_num)
      nlinarith [rawZ_pos t j l0]
    exact notline _ _ hr hbl
  -- the corner is in the triangle and `RBad`; it is the cell `(j0, L-2)` with `j0 ≤ j`
  subst hl0
  -- the cell `(j+1, L-1)` is `RBad`, within distance 1 of `(j, L-2)`, but above row `l0`
  have hin := B.collar (j + 1) (L - 1) j (L - 2) ⟨a, b, hja, hlb, hab⟩
    (by simp; omega) (by norm_num; omega) hbad2
  obtain ⟨a', b', -, hb', -⟩ := hin
  omega

end CollatzConjecture.RealPlaceBlocks
