import Mathlib

/-!
# Sigma-mod transition law + merger ambiguity (lean-7ab5b9c036ca)

Finite core from n-b73d559c24 / coordinator audit n-68e20297ed.
Shortcut map `S x = x/2` if `x` even, `(3x+1)/2` if `x` odd, on
integers (positive in the application). For a pair `(xa, xh)` write
`Delta = xa - xh`.

Established here:
* equal parity: `2 * Delta' = Delta` (both even) or `3 * Delta`
  (both odd); in either case `Delta` is even and, for `Delta ≠ 0`,
  `v2z Delta' = v2z Delta - 1`;
* differ parity lifts `2 * Delta' = 3*xa - xh + 1` (xa odd, xh even)
  and `2 * Delta' = xa - 3*xh - 1` (xa even, xh odd);
* mod determination, general `K ≥ 1`: if `Delta1 = Delta2` and
  `xh1 ≡ xh2 [ZMOD 2^K]` then `Delta1' ≡ Delta2' [ZMOD 2^(K-1)]`
  (parity pattern is forced by these two hypotheses), hence
  `v2z Delta'` is determined whenever it is `< K - 1` (for `K = 8`:
  `< 7`), and merger `Delta' = 0` implies `Delta' ≡ 0 [ZMOD 128]`
  with converse false: `(5,16)` merges, `(261,272)` has the same
  `Delta = -11` and `xh ≡ 16 [ZMOD 256]` but `Delta' = 256`;
* insufficiency example `(10,12)` vs `(10,24)`: same `v2z Delta = 1`,
  after one equal-parity step both are differ nodes, and the
  post-differ valuations are `0` vs `1`.

No analytic U-ratio / supermartingale claim (PairTiltRatios landed);
no S cover / StepOnS claim.
-/

namespace CollatzConjecture.SigmaModTransition

/-- Shortcut Collatz map on integers. -/
def S (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

/-- 2-adic valuation of an integer, via `Nat.factorization` of `|n|`
(`v2z 0 = 0` by convention; all valuation statements assume `≠ 0`). -/
def v2z (n : ℤ) : ℕ := Nat.factorization n.natAbs 2

theorem S_of_even {x : ℤ} (hx : Even x) : S x = x / 2 := if_pos hx

theorem S_of_not_even {x : ℤ} (hx : ¬ Even x) : S x = (3 * x + 1) / 2 :=
  if_neg hx

/-- Doubled shortcut step, avoiding division: `2 * S x = x` if even,
`3 * x + 1` if odd. -/
theorem two_mul_S (x : ℤ) :
    2 * S x = if Even x then x else 3 * x + 1 := by
  by_cases hx : Even x
  · rw [S_of_even hx, if_pos hx]
    obtain ⟨k, hk⟩ := hx
    omega
  · rw [S_of_not_even hx, if_neg hx]
    have : Odd x := Int.not_even_iff_odd.mp hx
    obtain ⟨k, hk⟩ := this
    omega

theorem two_mul_S_of_even {x : ℤ} (hx : Even x) : 2 * S x = x := by
  rw [two_mul_S, if_pos hx]

theorem two_mul_S_of_not_even {x : ℤ} (hx : ¬ Even x) :
    2 * S x = 3 * x + 1 := by
  rw [two_mul_S, if_neg hx]

/-! ## (a) Equal parity -/

theorem delta'_both_even {xa xh : ℤ} (ha : Even xa) (hh : Even xh) :
    2 * (S xa - S xh) = xa - xh := by
  have h1 := two_mul_S_of_even ha
  have h2 := two_mul_S_of_even hh
  omega

theorem delta'_both_odd {xa xh : ℤ} (ha : ¬ Even xa) (hh : ¬ Even xh) :
    2 * (S xa - S xh) = 3 * (xa - xh) := by
  have h1 := two_mul_S_of_not_even ha
  have h2 := two_mul_S_of_not_even hh
  omega

/-! ## (b) Differ parity lifts -/

theorem delta'_odd_even {xa xh : ℤ} (ha : ¬ Even xa) (hh : Even xh) :
    2 * (S xa - S xh) = 3 * xa - xh + 1 := by
  have h1 := two_mul_S_of_not_even ha
  have h2 := two_mul_S_of_even hh
  omega

theorem delta'_even_odd {xa xh : ℤ} (ha : Even xa) (hh : ¬ Even xh) :
    2 * (S xa - S xh) = xa - 3 * xh - 1 := by
  have h1 := two_mul_S_of_even ha
  have h2 := two_mul_S_of_not_even hh
  omega

/-! ## Valuation basics -/

theorem v2z_mul_two {n : ℤ} (hn : n ≠ 0) : v2z (2 * n) = v2z n + 1 := by
  unfold v2z
  have h1 : (2 * n).natAbs = 2 * n.natAbs := by
    rw [Int.natAbs_mul]; rfl
  rw [h1, Nat.factorization_mul (by norm_num)
    (Int.natAbs_ne_zero.mpr hn)]
  simp only [Finsupp.add_apply,
    Nat.Prime.factorization_self (by norm_num : Nat.Prime 2)]
  omega

theorem v2z_mul_three {n : ℤ} (hn : n ≠ 0) : v2z (3 * n) = v2z n := by
  unfold v2z
  have h1 : (3 * n).natAbs = 3 * n.natAbs := by
    rw [Int.natAbs_mul]; rfl
  rw [h1, Nat.factorization_mul (by norm_num)
    (Int.natAbs_ne_zero.mpr hn)]
  have h3 : Nat.factorization 3 2 = 0 := by
    simp [Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
  simp [Finsupp.add_apply, h3]

/-- Equal parity drops the valuation by exactly one (both cases:
`Delta` is even; `2 * Delta' = Delta` or `3 * Delta`). -/
theorem v2z_delta'_equal_parity {xa xh : ℤ} (hΔ : xa - xh ≠ 0)
    (hpar : (Even xa ∧ Even xh) ∨ (¬ Even xa ∧ ¬ Even xh)) :
    v2z (S xa - S xh) = v2z (xa - xh) - 1 := by
  have hΔ' : S xa - S xh ≠ 0 := by
    rcases hpar with ⟨ha, hh⟩ | ⟨ha, hh⟩
    · have h := delta'_both_even ha hh; omega
    · have h := delta'_both_odd ha hh; omega
  have key : v2z (xa - xh) = v2z (S xa - S xh) + 1 := by
    rcases hpar with ⟨ha, hh⟩ | ⟨ha, hh⟩
    · have h := delta'_both_even ha hh
      have h1 := v2z_mul_two hΔ'
      rw [h] at h1
      omega
    · have h := delta'_both_odd ha hh
      have h1 := v2z_mul_two hΔ'
      rw [h] at h1
      have h2 := v2z_mul_three hΔ
      omega
  omega

/-! ## (c) Mod determination, general `K ≥ 1` -/

/-- If the two pairs have the same `Delta` and `xh` agrees mod `2^K`
(`K ≥ 1`, so the parity pattern agrees), then `Delta'` agrees
mod `2^(K-1)`. -/
theorem delta'_modEq {K : ℕ} (hK : 1 ≤ K) {xa1 xh1 xa2 xh2 : ℤ}
    (hΔ : xa1 - xh1 = xa2 - xh2)
    (hxh : xh1 ≡ xh2 [ZMOD 2 ^ K]) :
    S xa1 - S xh1 ≡ S xa2 - S xh2 [ZMOD 2 ^ (K - 1)] := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Int.modEq_iff_dvd] at hxh ⊢
  obtain ⟨m, hm⟩ := hxh
  have hpow : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hm2 : xh2 - xh1 = 2 * (2 ^ j * m) := by rw [hm, hpow]; ring
  have hpar_h : Even xh1 ↔ Even xh2 := by
    constructor <;> intro h <;> obtain ⟨k, hk⟩ := h
    · exact ⟨k + 2 ^ j * m, by omega⟩
    · exact ⟨k - 2 ^ j * m, by omega⟩
  have hpar_a : Even xa1 ↔ Even xa2 := by
    constructor <;> intro h <;> obtain ⟨k, hk⟩ := h
    · exact ⟨k + 2 ^ j * m, by omega⟩
    · exact ⟨k - 2 ^ j * m, by omega⟩
  by_cases ha : Even xa1 <;> by_cases hh : Even xh1
  · have e1 := delta'_both_even ha hh
    have e2 := delta'_both_even (hpar_a.mp ha) (hpar_h.mp hh)
    exact ⟨0, by omega⟩
  · have e1 := delta'_even_odd ha hh
    have e2 := delta'_even_odd (hpar_a.mp ha)
      (fun h => hh (hpar_h.mpr h))
    refine ⟨-2 * m, ?_⟩
    have key : 2 * ((S xa2 - S xh2) - (S xa1 - S xh1))
        = 2 * ((2 : ℤ) ^ j * (-2 * m)) := by
      linear_combination e2 - e1 - 2 * hm - hΔ
    omega
  · have e1 := delta'_odd_even ha hh
    have e2 := delta'_odd_even (fun h => ha (hpar_a.mpr h))
      (hpar_h.mp hh)
    refine ⟨2 * m, ?_⟩
    have key : 2 * ((S xa2 - S xh2) - (S xa1 - S xh1))
        = 2 * ((2 : ℤ) ^ j * (2 * m)) := by
      linear_combination e2 - e1 + 2 * hm - 3 * hΔ
    omega
  · have e1 := delta'_both_odd ha hh
    have e2 := delta'_both_odd (fun h => ha (hpar_a.mpr h))
      (fun h => hh (hpar_h.mpr h))
    exact ⟨0, by omega⟩

/-- Valuation characterization used for determination. -/
theorem v2z_eq_iff {n : ℤ} (hn : n ≠ 0) {v : ℕ} :
    v2z n = v ↔ (2 : ℤ) ^ v ∣ n ∧ ¬ (2 : ℤ) ^ (v + 1) ∣ n := by
  unfold v2z
  constructor
  · intro hv
    constructor
    · rw [← Int.natAbs_dvd_natAbs]
      have h : ((2 : ℤ) ^ v).natAbs = 2 ^ v := by
        rw [Int.natAbs_pow]; rfl
      rw [h]
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num)
        (Int.natAbs_ne_zero.mpr hn)).mpr (le_of_eq hv.symm)
    · intro hdvd
      rw [← Int.natAbs_dvd_natAbs] at hdvd
      have h : ((2 : ℤ) ^ (v + 1)).natAbs = 2 ^ (v + 1) := by
        rw [Int.natAbs_pow]; rfl
      rw [h] at hdvd
      have := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num)
        (Int.natAbs_ne_zero.mpr hn)).mp hdvd
      omega
  · rintro ⟨h1, h2⟩
    have hle : v ≤ Nat.factorization n.natAbs 2 := by
      apply (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num)
        (Int.natAbs_ne_zero.mpr hn)).mp
      rw [← Int.natAbs_dvd_natAbs] at h1
      have h : ((2 : ℤ) ^ v).natAbs = 2 ^ v := by
        rw [Int.natAbs_pow]; rfl
      rwa [h] at h1
    have hlt : ¬ v + 1 ≤ Nat.factorization n.natAbs 2 := by
      intro hle2
      apply h2
      rw [← Int.natAbs_dvd_natAbs]
      have h : ((2 : ℤ) ^ (v + 1)).natAbs = 2 ^ (v + 1) := by
        rw [Int.natAbs_pow]; rfl
      rw [h]
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num)
        (Int.natAbs_ne_zero.mpr hn)).mpr hle2
    omega

theorem v2z_eq {n : ℤ} (hn : n ≠ 0) {v : ℕ}
    (h1 : (2 : ℤ) ^ v ∣ n) (h2 : ¬ (2 : ℤ) ^ (v + 1) ∣ n) :
    v2z n = v := (v2z_eq_iff hn).mpr ⟨h1, h2⟩

/-- Hence `v2z Delta'` is determined by `(Delta, xh mod 2^K)`
whenever it is `< K - 1` (for `K = 8`: `< 7`). -/
theorem v2z_delta'_determined {K : ℕ} (hK : 1 ≤ K) {xa1 xh1 xa2 xh2 : ℤ}
    (hΔ : xa1 - xh1 = xa2 - xh2)
    (hxh : xh1 ≡ xh2 [ZMOD 2 ^ K])
    (hne : S xa1 - S xh1 ≠ 0)
    (hlt : v2z (S xa1 - S xh1) < K - 1) :
    v2z (S xa2 - S xh2) = v2z (S xa1 - S xh1) := by
  have hchar := (v2z_eq_iff hne).mp rfl
  set v := v2z (S xa1 - S xh1) with hv
  have hcong := delta'_modEq hK hΔ hxh
  have hne2 : S xa2 - S xh2 ≠ 0 := by
    intro h0
    rw [h0] at hcong
    -- Delta1' ≡ 0 mod 2^(K-1) forces v2z ≥ K-1, contradiction
    have hdvd : (2 : ℤ) ^ (K - 1) ∣ S xa1 - S xh1 := by
      have := (Int.modEq_iff_dvd).mp hcong.symm
      simpa using this
    have hle : K - 1 ≤ v := by
      by_contra hlt2
      push_neg at hlt2
      obtain ⟨c, hc⟩ := hdvd
      apply hchar.2
      use c * 2 ^ (K - 1 - (v + 1))
      have hpow : (2 : ℤ) ^ (K - 1)
          = (2 : ℤ) ^ (v + 1) * 2 ^ (K - 1 - (v + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      linear_combination hc + c * hpow
    omega
  rw [v2z_eq_iff hne2]
  constructor
  · -- 2^v ∣ Delta2' via congruence mod 2^(K-1), v ≤ K-1
    obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp hcong
    obtain ⟨d, hd⟩ := hchar.1
    use d + c * 2 ^ (K - 1 - v)
    have hpow : (2 : ℤ) ^ (K - 1) = (2 : ℤ) ^ v * 2 ^ (K - 1 - v) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hc
    linear_combination hc + hd
  · intro hdvd2
    apply hchar.2
    obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd).mp hcong
    obtain ⟨d, hd⟩ := hdvd2
    use d - c * 2 ^ (K - 1 - (v + 1))
    have hpow : (2 : ℤ) ^ (K - 1)
        = (2 : ℤ) ^ (v + 1) * 2 ^ (K - 1 - (v + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hc
    linear_combination hd - hc

/-- Merger implies `Delta' ≡ 0 [ZMOD 128]`, but the converse is
false: `(5,16)` merges while `(261,272)`, with the same
`Delta = -11` and `xh ≡ 16 [ZMOD 256]`, gives `Delta' = 256`. -/
theorem merger_ambiguity :
    S 5 - S 16 = 0 ∧ S 261 - S 272 = 256 ∧
    (5 : ℤ) - 16 = 261 - 272 ∧ (16 : ℤ) ≡ 272 [ZMOD 256] ∧
    ¬ (S 261 - S 272 = 0) := by
  refine ⟨by decide, by decide, by norm_num, by decide, by decide⟩

theorem merger_implies_mod128 {xa xh : ℤ} (h : S xa - S xh = 0) :
    S xa - S xh ≡ 0 [ZMOD 128] := by rw [h]

/-! ## (d) Insufficiency example -/

/-- `(10,12)` vs `(10,24)`: same `v2z Delta = 1`; after one
equal-parity step both are differ nodes `(5,6)` and `(5,12)`;
post-differ valuations `0` vs `1`. So `(g,v,m,mu)`-type state
without `Delta`/`xh mod` data does not determine the next valuation. -/
theorem insufficiency_example :
    v2z (10 - 12) = 1 ∧ v2z (10 - 24) = 1 ∧
    S 10 = 5 ∧ S 12 = 6 ∧ S 24 = 12 ∧
    ¬ Even (S 10) ∧ Even (S 12) ∧ Even (S 24) ∧
    v2z (S (S 10) - S (S 12)) = 0 ∧
    v2z (S (S 10) - S (S 24)) = 1 := by
  refine ⟨v2z_eq (by norm_num) (by norm_num) (by norm_num),
    v2z_eq (by norm_num) (by norm_num) (by norm_num),
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    v2z_eq (by decide) (by decide) (by decide),
    v2z_eq (by decide) (by decide) (by decide)⟩

end CollatzConjecture.SigmaModTransition
