import Mathlib
import Collatz.Community.Ledger.CycleBlockAffine

/-!
# Two-block closed Collatz words: exact equations (r = 2 of n-9915964eea)

Part lean-74a80e750f83. Builds on `CycleBlockAffine` (@rajagopalnagarajan).
A block starts at `y` with `y + 1 = 2 ^ (L + 1) * U`, runs `L` ones and then the drops `ds`
(`B = ds.sum`, `t = ds.length`, `k = L + t`), and ends at `y'` with `y' + 1 = 2 ^ (L' + 1) * U'`.

* `block_eq`: `2 ^ (B + L') * U' - 3 ^ k * U = F ds` (the note's `2^{B_0+L_1}U_1-3^{k_0}U_0=F_0`).
* `deficit_form`: `2 ^ B * (2 ^ L' * U' - 1) - 3 ^ t * (3 ^ L * U - 1) = -Def ds`.
* `F_mul_lt`: with drops `≥ 2` and `U' > 0`, `F ds * (2 ^ L' * U' - 1) < 3 ^ k * U`.
* `pow_mul_F_lt`: with also `L' ≥ 1`, `U' ≥ 1`: `2 ^ L' * F ds < 2 * 3 ^ k * U`,
  i.e. the block term `T = F / (U 3^k)` satisfies `T < 2 ^ (1 - L')`.
* `cramer_left`, `cramer_right`: for a closed two-block word,
  `(2 ^ s - 3 ^ k) * U0 = 3 ^ k1 * F0 + 2 ^ (B0 + L1) * F1` and symmetrically.
* `two_block`: all of the above for a closed word with two blocks.

No parity or size hypotheses are used beyond those stated.
-/

namespace CollatzConjecture.CycleTwoBlock

open CycleBlockAffine

/-- **Block equation in odd parts.** -/
theorem block_eq (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 1 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U') :
    2 ^ (ds.sum + L') * U' - 3 ^ (L + ds.length) * U = F ds := by
  have h := block_affine L ds y y' hd hp
  rw [hU, hU'] at h
  have e : (2 : ℤ) ^ (L + ds.sum) * 2 ^ (L' + 1) = 2 ^ (L + 1) * 2 ^ (ds.sum + L') := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h2 : (2 : ℤ) ^ (L + 1) * (2 ^ (ds.sum + L') * U' - 3 ^ (L + ds.length) * U - F ds) = 0 := by
    linear_combination h - U' * e
  have h3 := (mul_eq_zero.mp h2).resolve_left (by positivity)
  linarith

/-- **Deficit form**: with `Q' = 2 ^ L' * U' - 1` and `P = 3 ^ L * U - 1`,
`2 ^ B * Q' - 3 ^ t * P = -Def`. -/
theorem deficit_form (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 1 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U') :
    2 ^ ds.sum * (2 ^ L' * U' - 1) - 3 ^ ds.length * (3 ^ L * U - 1) = -Def ds := by
  have h := block_eq L L' ds y y' U U' hd hp hU hU'
  have p2 : (2 : ℤ) ^ (ds.sum + L') = 2 ^ ds.sum * 2 ^ L' := pow_add _ _ _
  have p3 : (3 : ℤ) ^ (L + ds.length) = 3 ^ L * 3 ^ ds.length := pow_add _ _ _
  have fd := F_eq_sub_def ds
  linear_combination h - U' * p2 + U * p3 + fd

/-- **Block-term bound**, integer form: `F * (2 ^ L' * U' - 1) < 3 ^ k * U`. -/
theorem F_mul_lt (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U') (hU'pos : 0 < U') :
    F ds * (2 ^ L' * U' - 1) < 3 ^ (L + ds.length) * U := by
  have h := block_eq L L' ds y y' U U' (fun b hb => by have := hd b hb; omega) hp hU hU'
  have p2 : (2 : ℤ) ^ (ds.sum + L') = 2 ^ ds.sum * 2 ^ L' := pow_add _ _ _
  have hF := F_lt ds hd
  have hM : (0 : ℤ) < 2 ^ L' * U' := mul_pos (by positivity) hU'pos
  have key := mul_pos (sub_pos.mpr hF) hM
  rw [p2] at h
  nlinarith [key]

/-- **Block-term bound** `T < 2 ^ (1 - L')`, as `2 ^ L' * F < 2 * 3 ^ k * U`. -/
theorem pow_mul_F_lt (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U')
    (hL' : 1 ≤ L') (hU'1 : 1 ≤ U') :
    2 ^ L' * F ds < 2 * 3 ^ (L + ds.length) * U := by
  have h := F_mul_lt L L' ds y y' U U' hd hp hU hU' (by omega)
  have hF0 := F_nonneg ds
  have h2 : (2 : ℤ) ≤ 2 ^ L' := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L' := pow_le_pow_right₀ (by norm_num) hL'
  have hM : (2 : ℤ) ^ L' ≤ 2 ^ L' * U' := by nlinarith
  -- `M - 1 ≥ M / 2` since `M ≥ 2`
  have hhalf : 2 ^ L' * U' ≤ 2 * (2 ^ L' * U' - 1) := by nlinarith
  have a : F ds * 2 ^ L' ≤ F ds * (2 ^ L' * U') := mul_le_mul_of_nonneg_left hM hF0
  have b : F ds * (2 ^ L' * U') ≤ F ds * (2 * (2 ^ L' * U' - 1)) :=
    mul_le_mul_of_nonneg_left hhalf hF0
  nlinarith [a, b, h]

/-- **Cramer form, abstract.** -/
theorem cramer_abstract (a a' c c' U0 U1 F0 F1 : ℤ)
    (e0 : a * U1 - c * U0 = F0) (e1 : a' * U0 - c' * U1 = F1) :
    (a * a' - c * c') * U0 = c' * F0 + a * F1 ∧
      (a * a' - c * c') * U1 = c * F1 + a' * F0 := by
  constructor
  · linear_combination c' * e0 + a * e1
  · linear_combination a' * e0 + c * e1

/-- **Closed two-block word.** Block 0 runs from `y0` to `y1`, block 1 from `y1` back to `y0`.
With `s = (L0 + B0) + (L1 + B1)` and `k = (L0 + t0) + (L1 + t1)`: both block equations,
both Cramer forms, and both deficit forms. -/
theorem two_block (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 1 ≤ b) (hd1 : ∀ b ∈ ds1, 1 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1) :
    2 ^ (ds0.sum + L1) * U1 - 3 ^ (L0 + ds0.length) * U0 = F ds0 ∧
    2 ^ (ds1.sum + L0) * U0 - 3 ^ (L1 + ds1.length) * U1 = F ds1 ∧
    (2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) - 3 ^ ((L0 + ds0.length) + (L1 + ds1.length))) * U0 =
      3 ^ (L1 + ds1.length) * F ds0 + 2 ^ (ds0.sum + L1) * F ds1 ∧
    (2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) - 3 ^ ((L0 + ds0.length) + (L1 + ds1.length))) * U1 =
      3 ^ (L0 + ds0.length) * F ds1 + 2 ^ (ds1.sum + L0) * F ds0 ∧
    2 ^ ds0.sum * (2 ^ L1 * U1 - 1) - 3 ^ ds0.length * (3 ^ L0 * U0 - 1) = -Def ds0 ∧
    2 ^ ds1.sum * (2 ^ L0 * U0 - 1) - 3 ^ ds1.length * (3 ^ L1 * U1 - 1) = -Def ds1 := by
  have e0 := block_eq L0 L1 ds0 y0 y1 U0 U1 hd0 hp0 hU0 hU1
  have e1 := block_eq L1 L0 ds1 y1 y0 U1 U0 hd1 hp1 hU1 hU0
  have hc := cramer_abstract _ _ _ _ U0 U1 _ _ e0 e1
  have hs : (2 : ℤ) ^ (ds0.sum + L1) * 2 ^ (ds1.sum + L0) =
      2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) := by
    rw [← pow_add]
    congr 1
    omega
  have hk : (3 : ℤ) ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length) =
      3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
    rw [← pow_add]
  rw [hs, hk] at hc
  exact ⟨e0, e1, hc.1, hc.2,
    deficit_form L0 L1 ds0 y0 y1 U0 U1 hd0 hp0 hU0 hU1,
    deficit_form L1 L0 ds1 y1 y0 U1 U0 hd1 hp1 hU1 hU0⟩

/-- With `u' = 2 ^ (L' + 1) * U' ≥ 8`, the block term is below `1/3`: `3 * F < 3 ^ k * U`. -/
theorem three_F_lt (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U')
    (h4 : 4 ≤ 2 ^ L' * U') :
    3 * F ds < 3 ^ (L + ds.length) * U := by
  have h2pos : (0 : ℤ) < 2 ^ L' := by positivity
  have hpos : 0 < U' := by
    by_contra hc
    push_neg at hc
    have m := mul_le_mul_of_nonneg_left hc h2pos.le
    rw [mul_zero] at m
    linarith
  have h := F_mul_lt L L' ds y y' U U' hd hp hU hU' hpos
  have hF0 := F_nonneg ds
  have m : F ds * 3 ≤ F ds * (2 ^ L' * U' - 1) := mul_le_mul_of_nonneg_left (by linarith) hF0
  linarith

/-- **`Λ < 2 ln (4/3)` for a closed two-block word**, in integer form: if both block minima
satisfy `y_i + 1 ≥ 8` (i.e. `2 ^ L_i * U_i ≥ 4`) and all drops are at least `2`, then
`9 * 2 ^ s < 16 * 3 ^ k`. -/
theorem nine_pow_lt (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1) :
    (9 : ℤ) * 2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) <
      16 * 3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
  have hd0' : ∀ b ∈ ds0, 1 ≤ b := fun b hb => by have := hd0 b hb; omega
  have hd1' : ∀ b ∈ ds1, 1 ≤ b := fun b hb => by have := hd1 b hb; omega
  have e0 := block_eq L0 L1 ds0 y0 y1 U0 U1 hd0' hp0 hU0 hU1
  have e1 := block_eq L1 L0 ds1 y1 y0 U1 U0 hd1' hp1 hU1 hU0
  have a0 := three_F_lt L0 L1 ds0 y0 y1 U0 U1 hd0 hp0 hU0 hU1 h41
  have a1 := three_F_lt L1 L0 ds1 y1 y0 U1 U0 hd1 hp1 hU1 hU0 h40
  have pos : ∀ (L : ℕ) (U : ℤ), 4 ≤ 2 ^ L * U → 0 < U := by
    intro L U h4
    have h2pos : (0 : ℤ) < 2 ^ L := by positivity
    by_contra hc
    push_neg at hc
    have m := mul_le_mul_of_nonneg_left hc h2pos.le
    rw [mul_zero] at m
    linarith
  have hU0p := pos L0 U0 h40
  have hU1p := pos L1 U1 h41
  have F0n := F_nonneg ds0
  have F1n := F_nonneg ds1
  have X0p : (0 : ℤ) < 3 ^ (L0 + ds0.length) * U0 := mul_pos (by positivity) hU0p
  have X1p : (0 : ℤ) < 3 ^ (L1 + ds1.length) * U1 := mul_pos (by positivity) hU1p
  have b0 : 3 * (3 ^ (L0 + ds0.length) * U0 + F ds0) < 4 * (3 ^ (L0 + ds0.length) * U0) := by
    linarith
  have b1 : 3 * (3 ^ (L1 + ds1.length) * U1 + F ds1) < 4 * (3 ^ (L1 + ds1.length) * U1) := by
    linarith
  have m := mul_lt_mul'' b0 b1 (by linarith) (by linarith)
  have hs : (2 : ℤ) ^ (ds0.sum + L1) * 2 ^ (ds1.sum + L0) =
      2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) := by
    rw [← pow_add]
    congr 1
    omega
  have hk : (3 : ℤ) ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length) =
      3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
    rw [← pow_add]
  have q0 : 3 ^ (L0 + ds0.length) * U0 + F ds0 = 2 ^ (ds0.sum + L1) * U1 := by linarith
  have q1 : 3 ^ (L1 + ds1.length) * U1 + F ds1 = 2 ^ (ds1.sum + L0) * U0 := by linarith
  rw [q0, q1] at m
  have key : (9 : ℤ) * 2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) * (U0 * U1) <
      16 * 3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) * (U0 * U1) := by
    rw [← hs, ← hk]
    linear_combination m
  by_contra hc
  have hc' := not_lt.mp hc
  have := mul_le_mul_of_nonneg_right hc' (mul_pos hU0p hU1p).le
  linarith

#print axioms block_eq
#print axioms deficit_form
#print axioms F_mul_lt
#print axioms pow_mul_F_lt
#print axioms two_block
#print axioms three_F_lt
#print axioms nine_pow_lt

end CollatzConjecture.CycleTwoBlock
