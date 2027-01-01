import Mathlib
import Collatz.Community.Ledger.LevelRangeDiscrepancy
import Collatz.Community.Ledger.GapEndCertificate

/-!
# Level-range lemma for cycle words (two-relation §2, bridge to TW / gap-end)

For a word `w` (`K = |w|`, `S = Σ w`, `gcd(S, K) = 1`) put `q = 2K − S` (`qstep`).
The **lifted residue-order level** `lvl w : ℤ → ℤ` is
`lvl x = P_i − 2i − (x − i q)/K` for the time index `i = tidx x ∈ [0, K)` with `i q ≡ x (mod K)`.
* `lvl_eq`: the same formula holds for *every* `i : ℕ` with `K ∣ x − i q`.
* `lvl_height`: at the Christoffel height `d_i = height S K i` of `TimeWindowCertificate`,
  `lvl d_i = P_i − t_i` (`t_i = ctime S K i`), i.e. the residue-order level of two-relation §2.
* `lvl_add_len`: `lvl (x + K) = lvl x − 1` (hypothesis `hL` of `LevelRangeDiscrepancy`).
* `lvl_add_q`: `lvl (x + q) − lvl x = e_{tidx x} − 2` (residue shift `+q` is time shift `+1`),
  so for `{1,2}`-words `hf` holds (`lvl_hf`).
* `level_range`: for {1,2}-words and all times `i, j`,
  `(P_i − t_i) − (P_j − t_j) ≤ T·D/n + k₀(k₀+1)/n + 1` for any `D ≥ disc K q k₀`, `n = 2k₀+1`,
  `T = totalVar K (lvl w)`: this replaces Lemma 2.4's `R ≤ ⌊(T+1)/2⌋`.
* Gap-end corollary (`Nrot_le`, `not_cycle_of_gapEnd_level`): with an integer `M` above the
  level bound, `N_b ≤ 2^M · Σ_k 2^{t_{b+k} − t_b} 3^{K−1−k}` (Christoffel rotation sum), and the
  gap-end certificate of `GapEndCertificate` follows from this level-penalised size bound.
Only lemmas of the imported files are used; no foreign definition is unfolded.
-/

namespace CollatzConjecture.LevelRangeWords

open Finset CollatzConjecture.TimeWindowCertificate CollatzConjecture.TimeWindowUnconditional
  CollatzConjecture.GapEndCertificate LevelRangeDiscrepancy

section Level

variable (w : List ℕ)

/-- The rotation step `q = 2K − S`. -/
def qstep : ℤ := 2 * (w.length : ℤ) - w.sum

/-- The time index `i ∈ [0, K)` of the residue `x`: `i ≡ −x·S⁻¹ (mod K)`. -/
def tidx (x : ℤ) : ℕ := ((-x * Nat.gcdA w.sum w.length) % (w.length : ℤ)).toNat

/-- The level formula at a time `i`. -/
def lvlAt (i : ℕ) (x : ℤ) : ℤ := (eP w i : ℤ) - 2 * i - (x - i * qstep w) / w.length

/-- The lifted residue-order level. -/
def lvl (x : ℤ) : ℤ := lvlAt w (tidx w x) x

variable {w}

theorem lvlAt_add_len (hK : 0 < w.length) (i : ℕ) (x : ℤ) :
    lvlAt w (i + w.length) x = lvlAt w i x := by
  delta lvlAt
  rw [eP_add_len]
  have hK' : (w.length : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  have : x - ((i + w.length : ℕ) : ℤ) * qstep w = (x - i * qstep w) + w.length * (-qstep w) := by
    push_cast; ring
  rw [this, Int.add_mul_ediv_left _ _ hK']
  delta qstep; push_cast; ring

theorem lvlAt_add_mul (hK : 0 < w.length) (i m : ℕ) (x : ℤ) :
    lvlAt w (i + m * w.length) x = lvlAt w i x := by
  induction m with
  | zero => simp
  | succ m ih => rw [show i + (m + 1) * w.length = (i + m * w.length) + w.length by ring,
      lvlAt_add_len hK, ih]

theorem lvlAt_mod (hK : 0 < w.length) (i : ℕ) (x : ℤ) :
    lvlAt w (i % w.length) x = lvlAt w i x := by
  conv_rhs => rw [← Nat.mod_add_div i w.length, mul_comm, lvlAt_add_mul hK]

theorem bezout (hcop : Nat.Coprime w.sum w.length) :
    (w.sum : ℤ) * Nat.gcdA w.sum w.length + w.length * Nat.gcdB w.sum w.length = 1 := by
  have := Nat.gcd_eq_gcd_ab w.sum w.length
  rw [hcop] at this; exact_mod_cast this.symm

theorem tidx_cast (hK : 0 < w.length) (x : ℤ) :
    (tidx w x : ℤ) = (-x * Nat.gcdA w.sum w.length) % (w.length : ℤ) := by
  delta tidx
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hK.ne'))

theorem tidx_lt (hK : 0 < w.length) (x : ℤ) : tidx w x < w.length := by
  have h := tidx_cast hK x
  have : (-x * Nat.gcdA w.sum w.length) % (w.length : ℤ) < w.length :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hK)
  omega

theorem tidx_dvd (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (x : ℤ) :
    (w.length : ℤ) ∣ x - tidx w x * qstep w := by
  rw [tidx_cast hK, Int.emod_def]
  have hb := bezout hcop
  set a : ℤ := Nat.gcdA w.sum w.length
  set b : ℤ := Nat.gcdB w.sum w.length
  refine ⟨x * b + 2 * x * a + (-x * a / w.length) * qstep w, ?_⟩
  delta qstep
  linear_combination (-x) * hb

theorem isCoprime_qstep (hcop : Nat.Coprime w.sum w.length) :
    IsCoprime (w.length : ℤ) (qstep w) := by
  have hb := bezout hcop
  refine ⟨Nat.gcdB w.sum w.length + 2 * Nat.gcdA w.sum w.length, -Nat.gcdA w.sum w.length, ?_⟩
  delta qstep
  linear_combination hb

/-- The level formula holds at every time index of the residue. -/
theorem lvl_eq (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (i : ℕ) (x : ℤ)
    (hi : (w.length : ℤ) ∣ x - i * qstep w) : lvl w x = lvlAt w i x := by
  have h1 := tidx_dvd hK hcop x
  have h2 : (w.length : ℤ) ∣ ((i : ℤ) - tidx w x) * qstep w := by
    have := dvd_sub h1 hi
    rw [show x - (tidx w x : ℤ) * qstep w - (x - i * qstep w) = ((i : ℤ) - tidx w x) * qstep w by
      ring] at this
    exact this
  have h3 := (isCoprime_qstep hcop).dvd_of_dvd_mul_right h2
  have h4 : i % w.length = tidx w x % w.length := by
    have := (Int.ModEq.eq ((Int.modEq_iff_dvd).mpr h3)).symm
    exact_mod_cast this
  delta lvl
  rw [← lvlAt_mod hK i, h4, lvlAt_mod hK]

/-- `hL`: the level drops by one over a full period. -/
theorem lvl_add_len (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (x : ℤ) :
    lvl w (x + w.length) = lvl w x - 1 := by
  have h := tidx_dvd hK hcop x
  rw [lvl_eq hK hcop (tidx w x) (x + w.length) (by
    rw [show x + w.length - tidx w x * qstep w = (x - tidx w x * qstep w) + w.length * 1 by ring]
    exact dvd_add h (dvd_mul_right _ _))]
  delta lvl lvlAt
  have hK' : (w.length : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [show x + w.length - tidx w x * qstep w = (x - tidx w x * qstep w) + w.length * 1 by ring,
    Int.add_mul_ediv_left _ _ hK']
  ring

/-- Residue shift `+q` is time shift `+1`: `lvl (x + q) = lvl x + e_{tidx x} − 2`. -/
theorem lvl_add_q (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (x : ℤ) :
    lvl w (x + qstep w) = lvl w x + letter w (tidx w x) - 2 := by
  have h := tidx_dvd hK hcop x
  have he : x + qstep w - ((tidx w x + 1 : ℕ) : ℤ) * qstep w = x - tidx w x * qstep w := by
    push_cast; ring
  rw [lvl_eq hK hcop (tidx w x + 1) (x + qstep w) (by rw [he]; exact h)]
  delta lvl lvlAt
  rw [he, eP_succ]
  push_cast; ring

theorem letter_mem (hK : 0 < w.length) (j : ℕ) : letter w j ∈ w := by
  have h := letter_add_mul w (j % w.length) (j / w.length)
  rw [Nat.mod_add_div' j w.length] at h
  rw [h, letter_of_lt w (Nat.mod_lt j hK)]
  exact List.getElem_mem _

/-- `hf` for `{1,2}`-words. -/
theorem lvl_hf (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length)
    (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (d : ℤ) :
    -1 ≤ lvl w (d + qstep w) - lvl w d ∧ lvl w (d + qstep w) - lvl w d ≤ 0 := by
  rw [lvl_add_q hK hcop]
  rcases h12 _ (letter_mem hK (tidx w d)) with h | h <;> rw [h] <;> constructor <;> push_cast <;>
    omega

/-- At the Christoffel height `d_i`, the level is `P_i − t_i`. -/
theorem lvl_height (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length) (i : ℕ) :
    lvl w (height w.sum w.length i) = (eP w i : ℤ) - ctime w.sum w.length i := by
  have hh := height_add (S := w.sum) hK i
  have hh' : (height w.sum w.length i : ℤ) = w.length * ctime w.sum w.length i - i * w.sum := by
    have : ((height w.sum w.length i + i * w.sum : ℕ) : ℤ) =
        ((w.length * ctime w.sum w.length i : ℕ) : ℤ) := by rw [hh]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at this; linarith
  have he : (height w.sum w.length i : ℤ) - i * qstep w =
      w.length * ((ctime w.sum w.length i : ℤ) - 2 * i) := by
    rw [hh']; delta qstep; ring
  rw [lvl_eq hK hcop i _ (by rw [he]; exact dvd_mul_right _ _)]
  delta lvlAt
  have hK' : (w.length : ℤ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [he, Int.mul_ediv_cancel_left _ hK']
  ring

end Level

section Range

variable {w : List ℕ}

/-- Rise side of the level-range lemma for {1,2}-words. -/
theorem word_rise_le (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length)
    (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (k₀ : ℕ) {D : ℚ} (hD : disc w.length (qstep w) k₀ ≤ D)
    (x y : ℤ) (hxy : x ≤ y) (hyx : y ≤ x + w.length) :
    ((lvl w y - lvl w x : ℤ) : ℚ) ≤
      totalVar w.length (lvl w) * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) :=
  rise_le_of_disc_le hK (lvl_add_len hK hcop) (lvl_hf hK hcop h12) k₀ hD x y hxy hyx

/-- Fall side of the level-range lemma for {1,2}-words. -/
theorem word_fall_le (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length)
    (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (k₀ : ℕ) {D : ℚ} (hD : disc w.length (qstep w) k₀ ≤ D)
    (x y : ℤ) (hxy : x ≤ y) (hyx : y ≤ x + w.length) :
    ((lvl w x - lvl w y : ℤ) : ℚ) ≤
      totalVar w.length (lvl w) * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) + 1 :=
  fall_le_of_disc_le hK (lvl_add_len hK hcop) (lvl_hf hK hcop h12) k₀ hD x y hxy hyx

/-- **Level range of a {1,2}-word** (replaces Lemma 2.4's `R ≤ ⌊(T+1)/2⌋`): for all times
`i, j`, `(P_i − t_i) − (P_j − t_j) ≤ T·D/n + k₀(k₀+1)/n + 1`, `n = 2k₀ + 1`, `D ≥ D(n)`. -/
theorem level_range (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length)
    (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (k₀ : ℕ) {D : ℚ} (hD : disc w.length (qstep w) k₀ ≤ D)
    (i j : ℕ) :
    ((((eP w i : ℤ) - ctime w.sum w.length i) - ((eP w j : ℤ) - ctime w.sum w.length j) : ℤ) : ℚ) ≤
      totalVar w.length (lvl w) * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) + 1 := by
  rw [← lvl_height hK hcop i, ← lvl_height hK hcop j]
  have hi := height_lt (S := w.sum) hK i
  have hj := height_lt (S := w.sum) hK j
  rcases le_total (height w.sum w.length j) (height w.sum w.length i) with h | h
  · have := word_rise_le hK hcop h12 k₀ hD (height w.sum w.length j) (height w.sum w.length i)
      (by exact_mod_cast h) (by omega)
    linarith
  · exact word_fall_le hK hcop h12 k₀ hD _ _ (by exact_mod_cast h) (by omega)

/-- Integer form: with `M : ℕ` above the bound, all level differences are `≤ M`. -/
theorem level_range_int (hK : 0 < w.length) (hcop : Nat.Coprime w.sum w.length)
    (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (k₀ : ℕ) {D : ℚ} (hD : disc w.length (qstep w) k₀ ≤ D)
    {M : ℕ}
    (hM : totalVar w.length (lvl w) * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) + 1 ≤ M)
    (i j : ℕ) :
    ((eP w i : ℤ) - ctime w.sum w.length i) - ((eP w j : ℤ) - ctime w.sum w.length j) ≤ M := by
  have := le_trans (level_range hK hcop h12 k₀ hD i j) hM
  exact_mod_cast this

end Range

section GapEnd

variable (w : List ℕ)

/-- The Christoffel rotation sum `Σ_{k<K} 2^{t_{b+k} − t_b} 3^{K−1−k}`. -/
def Nch (b : ℕ) : ℕ :=
  ∑ k ∈ range w.length, 2 ^ (ctime w.sum w.length (b + k) - ctime w.sum w.length b) *
    3 ^ (w.length - 1 - k)

variable {w}

theorem two_pow_le {M : ℕ} (hM : ∀ i j : ℕ,
      ((eP w i : ℤ) - ctime w.sum w.length i) - ((eP w j : ℤ) - ctime w.sum w.length j) ≤ M)
    (b k : ℕ) :
    2 ^ (eP w (b + k) - eP w b) ≤
      2 ^ M * 2 ^ (ctime w.sum w.length (b + k) - ctime w.sum w.length b) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 := hM (b + k) b
  have h2 := eP_mono w (show b ≤ b + k by omega)
  have h3 := ctime_mono (S := w.sum) (K := w.length) (show b ≤ b + k by omega)
  omega

/-- Level penalty: `N_b ≤ 2^M · Nch b` when all level differences are `≤ M`. -/
theorem Nrot_le {M : ℕ} (hM : ∀ i j : ℕ,
      ((eP w i : ℤ) - ctime w.sum w.length i) - ((eP w j : ℤ) - ctime w.sum w.length j) ≤ M)
    (b : ℕ) : Nrot w b ≤ 2 ^ M * Nch w b := by
  delta Nrot Nch; rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (two_pow_le hM b k)

/-- **Gap-end certificate with the level-range lemma** ({1,2}-words): if `M ≥ T·D/n +
k₀(k₀+1)/n + 1` and `2^M · Nch b < 3^{g−1}|D|` at `b = a` and `b = a + σ`, the word is not a
cycle. -/
theorem not_cycle_of_gapEnd_level (h12 : ∀ e ∈ w, e = 1 ∨ e = 2) (hK2 : 2 ≤ w.length)
    (hcop : Nat.Coprime w.sum w.length) (σ μ a g : ℕ) (hσ : σ * w.sum = μ * w.length + 1)
    (hΔ : gapDelta w σ μ a = 0)
    (hgap : ∀ k, w.length < k + g → k < w.length → gapDelta w σ μ (a + k) = 0)
    (k₀ : ℕ) {D : ℚ} (hD : disc w.length (qstep w) k₀ ≤ D) {M : ℕ}
    (hM : totalVar w.length (lvl w) * D / (2 * k₀ + 1) + k₀ * (k₀ + 1) / (2 * k₀ + 1) + 1 ≤ M)
    (h1 : ((2 ^ M * Nch w (a + σ) : ℕ) : ℤ) < (3 : ℤ) ^ (g - 1) * |cycleDenominator w|)
    (h2 : ((2 ^ M * Nch w a : ℕ) : ℤ) < (3 : ℤ) ^ (g - 1) * |cycleDenominator w|)
    (x : ℕ) : ¬ AffineWord w x x := by
  have hK : 0 < w.length := by omega
  have hpos : ∀ e ∈ w, 0 < e := fun e he => by rcases h12 e he with h | h <;> omega
  have hlev := level_range_int hK hcop h12 k₀ hD hM
  apply not_cycle_of_gapEnd w hpos hK2 hcop σ μ a g hσ hΔ hgap _ x
  have e1 : ((Nrot w (a + σ) : ℕ) : ℤ) ≤ ((2 ^ M * Nch w (a + σ) : ℕ) : ℤ) := by
    exact_mod_cast Nrot_le hlev (a + σ)
  have e2 : ((Nrot w a : ℕ) : ℤ) ≤ ((2 ^ M * Nch w a : ℕ) : ℤ) := by
    exact_mod_cast Nrot_le hlev a
  have p1 : (0 : ℤ) ≤ Nrot w (a + σ) := by positivity
  have p2 : (0 : ℤ) ≤ Nrot w a := by positivity
  rw [abs_lt]; constructor <;> linarith

end GapEnd

end CollatzConjecture.LevelRangeWords

#print axioms CollatzConjecture.LevelRangeWords.level_range
#print axioms CollatzConjecture.LevelRangeWords.not_cycle_of_gapEnd_level
