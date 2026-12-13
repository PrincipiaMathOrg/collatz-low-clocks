import Mathlib
import Collatz.Community.Ledger.AbcWhiteChain
import Collatz.Community.Ledger.BallotFreeBlockCount

set_option autoImplicit false

/-!
# The run lemma (§6.1) and the bridge from prefix-ballot words to `BlockPath`

**Role.** This connects the words of `V_L` (the prefix-ballot set of `uN1/PROOF.md` §0, written as
`p ++ w` with `p = 111011` and `w ∈ comp (L-6) 6 5`, as in `BallotFreeBlockCount`) to the abstract
block model `Collatz.AbcChain.BlockPath` of `AbcWhiteChain`. It is the depth input to the upper-arm
Decay Lemma (findings n-da854fcc76).

**Paper data (§4, §6.1).** Fix the odd frequency `s` and `μ`. For a word `v` and a block `j`:
* `t_j = 6 + 4j`, `B = ⌊(L-6)/4⌋`;
* `m_j = c_{t_j} + 5`, with `c_{t_j}` the number of `1`s in `v.take t_j` (`mExp`);
* `e_j = L + μ - 8 - 4j` (`eDepth`);
* `x_j = s · 3^{-m_j} ∈ ZMod 2^{e_j}` (`zres`), `θ_j = ⟨s·3^{-m_j}⟩_{e_j} = x_j.val / 2^{e_j}`
  (`theta`), and `r_j` the signed residue of `x_j` in `(-2^{e_j-1}, 2^{e_j-1}]` (`resid`,
  i.e. `ZMod.valMinAbs`; `resid_unique` characterizes it without reference to `ZMod`).
* Block `j` is **white** iff `‖θ_j‖ ≥ 1/128`, i.e. `2^{e_j} ≤ 128 |r_j|` (`whiteP`;
  `whiteP_iff_min` gives the form `2^{e_j} ≤ 128 · min(val, 2^{e_j} - val)`), and **black**
  otherwise. White blocks have factor `|cos πθ_j| ≤ 1 - η`, `η = 1 - cos(π/128)`
  (`white_factor_le`).

**Results.**
* `run_lemma` (§6.1): along blocks `j₀..j₀+k` of a word of `V_L` whose factors are all
  `> 1 - η` (hence black, ε = 1/128 < 1/97), `2^{e_{j₀}} ∣ 3^J r - s` with `J = m_{j₀+k} ≤ L + 5`,
  `r = r_{j₀+k}` odd and `128 |r| < 2^{e_{j₀+k}}`.
* `pathOf`: each word of `V_L` gives a `BlockPath s` with `AtLevel 9 L` (`pathOf_atLevel`) whose
  `whiteCount` is the number of `j < B` with `whiteP L μ s j (v.take (6 + 4j))`
  (`pathOf_whiteCount`).
* `white_tendsto_VL`: under `DBPrime`, there is `W L → ∞` bounding the white count of every word of
  `V_L` from below, in exactly the `hW` shape of `sum_prod_free_white_le_prefix`
  (`p = 111011`, `(t, c) = (6, 5)`, `r = L - 6`, `B = (L-6)/4`, `white = whiteP L μ s`).
  `white_tendsto_VL_of_abc` takes the released abc statement instead.
-/

namespace Collatz.DropRunLemma

open Filter Finset CollatzConjecture.BallotFreeBlockCount Collatz.AbcChain

/-- The prefix `111011` (the parity vector of `39 mod 64`). -/
def pre : List Bool := [true, true, true, false, true, true]

/-- The prefix-ballot set `V_L`: words `pre ++ w` with `w` a ballot completion of `(6, 5)`. -/
def VL (L : ℕ) : Finset (List Bool) := (comp (L - 6) 6 5).image (pre ++ ·)

/-- Number of blocks `B = ⌊(L - 6)/4⌋`. -/
def nBlocks (L : ℕ) : ℕ := (L - 6) / 4

/-- Depth `e_j = L + μ - 8 - 4j`. -/
def eDepth (L μ j : ℕ) : ℕ := L + μ - 8 - 4 * j

/-- Exponent `m_j = c_{t_j} + 5`, read on the word `v` (or on its prefix of length `t_j`). -/
def mExp (v : List Bool) (j : ℕ) : ℕ := (v.take (6 + 4 * j)).count true + 5

/-- `s · 3^{-m}` in `ZMod 2^e`. -/
def zres (s : ℤ) (m e : ℕ) : ZMod (2 ^ e) := (s : ZMod (2 ^ e)) * ((3 ^ m : ℕ) : ZMod (2 ^ e))⁻¹

/-- The signed residue `r` of `s · 3^{-m}` mod `2^e`, in `(-2^{e-1}, 2^{e-1}]`. -/
def resid (s : ℤ) (m e : ℕ) : ℤ := (zres s m e).valMinAbs

/-- `θ = ⟨s·3^{-m}⟩_e ∈ [0, 1)`. -/
noncomputable def theta (s : ℤ) (m e : ℕ) : ℝ := ((zres s m e).val : ℝ) / 2 ^ e

/-- `η = 1 - cos(π/128)`. -/
noncomputable def eta : ℝ := 1 - Real.cos (Real.pi / 128)

/-- White block `j` at level `L`, read on the prefix `q = v.take t_j`: `2^{e_j} ≤ 128 |r_j|`,
i.e. `‖θ_j‖ ≥ 1/128`. -/
def whiteP (L μ : ℕ) (s : ℤ) (j : ℕ) (q : List Bool) : Prop :=
  (2 : ℤ) ^ (eDepth L μ j) ≤ 128 * |resid s (q.count true + 5) (eDepth L μ j)|

instance (L μ : ℕ) (s : ℤ) (j : ℕ) (q : List Bool) : Decidable (whiteP L μ s j q) := by
  unfold whiteP; infer_instance

lemma whiteP_take (L μ : ℕ) (s : ℤ) (v : List Bool) (j : ℕ) :
    whiteP L μ s j (v.take (6 + 4 * j)) ↔
      (2 : ℤ) ^ (eDepth L μ j) ≤ 128 * |resid s (mExp v j) (eDepth L μ j)| := Iff.rfl

/-! ### The residue -/

lemma cong_resid (s : ℤ) (m e : ℕ) : (2 : ℤ) ^ e ∣ 3 ^ m * resid s m e - s := by
  have hc : Nat.Coprime (3 ^ m) (2 ^ e) := Nat.Coprime.pow m e (by norm_num)
  have h1 := ZMod.coe_mul_inv_eq_one (n := 2 ^ e) (3 ^ m) hc
  have h : (((3 ^ m * resid s m e - s : ℤ)) : ZMod (2 ^ e)) = 0 := by
    push_cast
    rw [resid, ZMod.coe_valMinAbs, zres]
    have : ((3 : ZMod (2 ^ e)) ^ m) = ((3 ^ m : ℕ) : ZMod (2 ^ e)) := by push_cast; rfl
    rw [this, ← mul_assoc, mul_comm _ (s : ZMod (2 ^ e)), mul_assoc, h1, mul_one, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  exact_mod_cast this

lemma resid_odd (s : ℤ) (hs : Odd s) (m e : ℕ) (he : 1 ≤ e) : Odd (resid s m e) := by
  have h := cong_resid s m e
  have h2 : (2 : ℤ) ∣ 3 ^ m * resid s m e - s :=
    dvd_trans (dvd_pow_self 2 (by omega)) h
  have hs' := Int.odd_iff.mp hs
  have hodd : Odd (3 ^ m * resid s m e) := by
    rw [Int.odd_iff]; omega
  exact (Int.odd_mul.mp hodd).2

lemma resid_mem (s : ℤ) (m e : ℕ) :
    -(2 : ℤ) ^ e < resid s m e * 2 ∧ resid s m e * 2 ≤ 2 ^ e := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  have := ZMod.valMinAbs_mem_Ioc (zres s m e)
  simp only [Set.mem_Ioc] at this
  exact_mod_cast this

/-- The signed residue is characterized by the congruence and the range. -/
lemma resid_unique (s : ℤ) (m e : ℕ) (r' : ℤ) (hc : (2 : ℤ) ^ e ∣ 3 ^ m * r' - s)
    (h1 : -(2 : ℤ) ^ e < r' * 2) (h2 : r' * 2 ≤ 2 ^ e) : r' = resid s m e := by
  have hc0 := cong_resid s m e
  obtain ⟨a1, a2⟩ := resid_mem s m e
  have hd : (2 : ℤ) ^ e ∣ 3 ^ m * (r' - resid s m e) := by
    have := dvd_sub hc hc0
    have e2 : 3 ^ m * r' - s - (3 ^ m * resid s m e - s) = 3 ^ m * (r' - resid s m e) := by ring
    rwa [e2] at this
  have hcop : IsCoprime ((2 : ℤ) ^ e) (3 ^ m) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  obtain ⟨c, hc'⟩ := hcop.dvd_of_dvd_mul_left hd
  have hpos : (0 : ℤ) < 2 ^ e := by positivity
  have hlt : -(2 : ℤ) ^ e < r' - resid s m e ∧ r' - resid s m e < 2 ^ e := by
    constructor <;> nlinarith
  rw [hc'] at hlt
  have hc1 : -1 < c := by
    by_contra h; push_neg at h; nlinarith
  have hc2 : c < 1 := by
    by_contra h; push_neg at h; nlinarith
  have : c = 0 := by omega
  rw [this, mul_zero] at hc'
  linarith

lemma abs_resid_eq_min (s : ℤ) (m e : ℕ) :
    |resid s m e| = ((min (zres s m e).val (2 ^ e - (zres s m e).val) : ℕ) : ℤ) := by
  have : NeZero (2 ^ e) := ⟨by positivity⟩
  rw [Int.abs_eq_natAbs, resid, ZMod.valMinAbs_natAbs_eq_min]

/-- White, in natural numbers: `2^e ≤ 128 · min(val, 2^e - val)`, i.e. `‖θ‖ ≥ 1/128`. -/
lemma white_iff_min (s : ℤ) (m e : ℕ) :
    (2 : ℤ) ^ e ≤ 128 * |resid s m e| ↔
      2 ^ e ≤ 128 * min (zres s m e).val (2 ^ e - (zres s m e).val) := by
  rw [abs_resid_eq_min]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma whiteP_iff_min (L μ : ℕ) (s : ℤ) (j : ℕ) (q : List Bool) :
    whiteP L μ s j q ↔
      2 ^ (eDepth L μ j) ≤ 128 * min (zres s (q.count true + 5) (eDepth L μ j)).val
        (2 ^ (eDepth L μ j) - (zres s (q.count true + 5) (eDepth L μ j)).val) :=
  white_iff_min _ _ _

/-- **White blocks have factor `≤ 1 - η`:** if `2^e ≤ 128 |r|` then `|cos(π θ)| ≤ cos(π/128)`. -/
lemma white_factor_le (s : ℤ) (m e : ℕ) (hw : (2 : ℤ) ^ e ≤ 128 * |resid s m e|) :
    |Real.cos (Real.pi * theta s m e)| ≤ 1 - eta := by
  rw [white_iff_min] at hw
  have hv : (zres s m e).val < 2 ^ e := by
    have : NeZero (2 ^ e) := ⟨by positivity⟩
    exact ZMod.val_lt _
  set x := (zres s m e).val
  have h1 : 2 ^ e ≤ 128 * x := le_trans hw (Nat.mul_le_mul_left _ (min_le_left _ _))
  have h2 : 2 ^ e ≤ 128 * (2 ^ e - x) := le_trans hw (Nat.mul_le_mul_left _ (min_le_right _ _))
  have h2' : 2 ^ e + 128 * x ≤ 128 * 2 ^ e := by omega
  have hP : (0 : ℝ) < 2 ^ e := by positivity
  have r1 : (2 : ℝ) ^ e ≤ 128 * x := by exact_mod_cast h1
  have r2 : (2 : ℝ) ^ e + 128 * x ≤ 128 * 2 ^ e := by exact_mod_cast h2'
  have t1 : 1 / 128 ≤ theta s m e := by
    unfold theta; rw [le_div_iff₀ hP]; linarith
  have t2 : theta s m e ≤ 1 - 1 / 128 := by
    unfold theta; rw [div_le_iff₀ hP]; linarith
  have hpi := Real.pi_pos
  unfold eta
  rw [sub_sub_cancel, abs_le]
  constructor
  · have : Real.cos (Real.pi - Real.pi * theta s m e) ≤ Real.cos (Real.pi / 128) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    rw [Real.cos_pi_sub] at this
    linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Contrapositive: a factor `> 1 - η` forces a black block, `128 |r| < 2^e`. -/
lemma black_of_factor (s : ℤ) (m e : ℕ)
    (hf : ¬ |Real.cos (Real.pi * theta s m e)| ≤ 1 - eta) : 128 * |resid s m e| < 2 ^ e := by
  by_contra h
  exact hf (white_factor_le s m e (not_lt.mp h))

/-! ### Words of `V_L` -/

lemma mem_VL {L : ℕ} {v : List Bool} (hv : v ∈ VL L) :
    ∃ w, w.length = L - 6 ∧ (∀ j ≤ L - 6, 2 ^ (6 + j) < 3 ^ (5 + (w.take j).count true)) ∧
      v = pre ++ w := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨h1, h2⟩ := mem_comp_iff.mp hw
  exact ⟨w, h1, h2, rfl⟩

lemma mExp_eq (w : List Bool) (j : ℕ) : mExp (pre ++ w) j = (w.take (4 * j)).count true + 10 := by
  unfold mExp
  rw [List.take_append, List.take_of_length_le (by simp [pre] <;> omega)]
  simp only [List.count_append]
  have : 6 + 4 * j - pre.length = 4 * j := by simp [pre]
  rw [this]
  simp [pre] <;> omega

lemma count_take_add (w : List Bool) (n k : ℕ) :
    (w.take n).count true ≤ (w.take (n + k)).count true ∧
      (w.take (n + k)).count true ≤ (w.take n).count true + k := by
  rw [List.take_add, List.count_append]
  have : ((w.drop n).take k).count true ≤ k :=
    le_trans (List.count_le_length) (by simp)
  omega

/-- **The block path of a word of `V_L`.** -/
def pathOf (L μ : ℕ) (s : ℤ) (hs : Odd s) (v : List Bool) (hv : v ∈ VL L) : BlockPath s where
  B := nBlocks L
  e := eDepth L μ
  m := mExp v
  r := fun j => resid s (mExp v j) (eDepth L μ j)
  black := fun j => 128 * |resid s (mExp v j) (eDepth L μ j)| < 2 ^ (eDepth L μ j)
  e_step := fun j hj => by unfold nBlocks at hj; unfold eDepth; omega
  m_step := fun j _ => by
    obtain ⟨w, -, -, rfl⟩ := mem_VL hv
    rw [mExp_eq, mExp_eq, show 4 * (j + 1) = 4 * j + 4 by ring]
    have := count_take_add w (4 * j) 4
    omega
  r_odd := fun j hj => resid_odd s hs _ _ (by unfold nBlocks at hj; unfold eDepth; omega)
  cong := fun j _ => cong_resid s _ _
  black_small := fun _ _ h => h
  ballot := fun j hj => by
    obtain ⟨w, -, hb, rfl⟩ := mem_VL hv
    unfold nBlocks at hj
    have h := hb (4 * j) (by omega)
    rw [mExp_eq]
    have e1 : (2 : ℕ) ^ (4 * j + 6) = 2 ^ (6 + 4 * j) := by ring_nf
    rw [e1]
    calc 2 ^ (6 + 4 * j) < 3 ^ (5 + (w.take (4 * j)).count true) := h
      _ ≤ 3 ^ ((w.take (4 * j)).count true + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma pathOf_atLevel (L μ : ℕ) (hμ : μ ≤ 2) (s : ℤ) (hs : Odd s) (v : List Bool)
    (hv : v ∈ VL L) : (pathOf L μ s hs v hv).AtLevel 9 L := by
  refine ⟨?_, ?_, ?_⟩
  · show eDepth L μ 0 ≤ L + 9
    unfold eDepth; omega
  · show L ≤ 4 * nBlocks L + 9
    unfold nBlocks; omega
  · intro j hj
    change j < nBlocks L at hj
    show mExp v j ≤ L + 9
    obtain ⟨w, hl, -, rfl⟩ := mem_VL hv
    rw [mExp_eq]
    unfold nBlocks at hj
    have : (w.take (4 * j)).count true ≤ 4 * j :=
      le_trans List.count_le_length (by simp)
    omega

/-- **White count of a word.** The white blocks of `pathOf` are exactly the `j < B` with
`whiteP L μ s j (v.take (6 + 4j))`. -/
lemma pathOf_whiteCount (L μ : ℕ) (s : ℤ) (hs : Odd s) (v : List Bool) (hv : v ∈ VL L) :
    (pathOf L μ s hs v hv).whiteCount =
      ((range (nBlocks L)).filter (fun j => whiteP L μ s j (v.take (6 + 4 * j)))).card := by
  classical
  unfold BlockPath.whiteCount
  congr 1
  apply Finset.filter_congr
  intro j _
  show ¬ (128 * |resid s (mExp v j) (eDepth L μ j)| < 2 ^ (eDepth L μ j)) ↔ _
  rw [not_lt, whiteP_take]

/-! ### (a) The run lemma, §6.1 -/

/-- **Run lemma (black form).** Along black blocks `j₀..j₀+k` of a word of `V_L`,
`2^{e_{j₀}} ∣ 3^J r - s` with `J = m_{j₀+k} ≤ L + 5`, `r = r_{j₀+k}` odd, `128 |r| < 2^{e_{j₀+k}}`. -/
theorem run_lemma_black (L μ : ℕ) (s : ℤ) (hs : Odd s) (v : List Bool) (hv : v ∈ VL L)
    (j₀ k : ℕ) (hk : j₀ + k < nBlocks L)
    (hblk : ∀ j, j₀ ≤ j → j ≤ j₀ + k →
      128 * |resid s (mExp v j) (eDepth L μ j)| < 2 ^ (eDepth L μ j)) :
    (2 : ℤ) ^ (eDepth L μ j₀) ∣
        3 ^ (mExp v (j₀ + k)) * resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k)) - s ∧
      mExp v (j₀ + k) ≤ L + 5 ∧
      Odd (resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k))) ∧
      128 * |resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k))| < 2 ^ (eDepth L μ (j₀ + k)) := by
  let p := pathOf L μ s hs v hv
  have hP := p.run_const j₀ k hk hblk
  have hc := p.cong j₀ (show j₀ < nBlocks L by omega)
  refine ⟨?_, ?_, p.r_odd _ hk, hblk _ (by omega) le_rfl⟩
  · change (2 : ℤ) ^ (p.e j₀) ∣ 3 ^ (p.m (j₀ + k)) * p.r (j₀ + k) - s
    rw [← hP]; exact hc
  · obtain ⟨w, hl, -, rfl⟩ := mem_VL hv
    rw [mExp_eq]
    unfold nBlocks at hk
    have : (w.take (4 * (j₀ + k))).count true ≤ 4 * (j₀ + k) :=
      le_trans List.count_le_length (by simp)
    omega

/-- **Run lemma (§6.1), factor form.** If every block `j₀..j₀+k` of a word of `V_L` has factor
`|cos πθ_j|` not `≤ 1 - η` (so it is black, `‖θ_j‖ < 1/128 < 1/97`), then
`2^{e_{j₀}} ∣ 3^J r - s` with `J = m_{j₀+k} ≤ L + 5` and `r = r_{j₀+k}` odd,
`128 |r| < 2^{e_{j₀+k}}`. -/
theorem run_lemma (L μ : ℕ) (s : ℤ) (hs : Odd s) (v : List Bool) (hv : v ∈ VL L)
    (j₀ k : ℕ) (hk : j₀ + k < nBlocks L)
    (hfac : ∀ j, j₀ ≤ j → j ≤ j₀ + k →
      ¬ |Real.cos (Real.pi * theta s (mExp v j) (eDepth L μ j))| ≤ 1 - eta) :
    (2 : ℤ) ^ (eDepth L μ j₀) ∣
        3 ^ (mExp v (j₀ + k)) * resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k)) - s ∧
      mExp v (j₀ + k) ≤ L + 5 ∧
      Odd (resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k))) ∧
      128 * |resid s (mExp v (j₀ + k)) (eDepth L μ (j₀ + k))| < 2 ^ (eDepth L μ (j₀ + k)) :=
  run_lemma_black L μ s hs v hv j₀ k hk
    (fun j h1 h2 => black_of_factor _ _ _ (hfac j h1 h2))

/-! ### (b) White counts of `V_L` tend to infinity under DB′ -/

/-- **Bridge.** Under `DBPrime`, there is `W L → ∞` such that every word of `V_L` has at least
`W L` white blocks, in the `hW` shape of `sum_prod_free_white_le_prefix` (`p = pre`). -/
theorem white_tendsto_VL (hDB : DBPrime) (s : ℤ) (hs : Odd s) (μ : ℕ) (hμ : μ ≤ 2) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      ∀ L, ∀ v ∈ (comp (L - 6) 6 5).image (pre ++ ·),
        W L ≤ ((range ((L - 6) / 4)).filter
          (fun j => whiteP L μ s j (v.take (pre.length + 4 * j)))).card := by
  obtain ⟨W, hW, hle⟩ := white_tendsto hDB s hs 9
  refine ⟨W, hW, fun L v hv => ?_⟩
  have h := hle L (pathOf L μ s hs v hv) (pathOf_atLevel L μ hμ s hs v hv)
  exact h.trans_eq (pathOf_whiteCount L μ s hs v hv)

/-- The same with the released abc statement as hypothesis. -/
theorem white_tendsto_VL_of_abc (habc : Released.Statement) (s : ℤ) (hs : Odd s) (μ : ℕ)
    (hμ : μ ≤ 2) :
    ∃ W : ℕ → ℕ, Tendsto W atTop atTop ∧
      ∀ L, ∀ v ∈ (comp (L - 6) 6 5).image (pre ++ ·),
        W L ≤ ((range ((L - 6) / 4)).filter
          (fun j => whiteP L μ s j (v.take (pre.length + 4 * j)))).card :=
  white_tendsto_VL (dbPrime_of_abc habc) s hs μ hμ

end Collatz.DropRunLemma
