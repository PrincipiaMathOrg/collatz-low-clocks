import Collatz.Community.Ledger.ValuationGapBands
import Collatz.Community.Ledger.RatPlacesHeights

/-!
# Lemma T: integer relations among vectors with large 2-adic valuation gaps

Lemma T of `notes/swarm/effsub.md` (confirmed by critic-390).

Let `x ∈ ℤⁿ` have all coordinates nonzero and `ν₂(x_{i+1}) − ν₂(x_i) > g`. If `y ∈ ℤⁿ∖{0}` and
`y ⬝ x = 0`, then some coordinate `y_i ≠ 0` is divisible by `2^{g+1}`, so `‖y‖∞ ≥ 2^{g+1} > 2^g`.

* `gap_of_consecutive`: consecutive gaps `> g` give `ν₂(x_i) + g < ν₂(x_j)` for all `i < j`.
* `lemmaT_of_gap`, **`lemmaT`**: the integer statement (general `i < j` and consecutive forms).
* `lemmaT_supNorm`: the sup-norm form `2^g < ‖y‖∞`.
* **`lemmaT_logHeight`**: for `y ∈ ℚⁿ∖{0}` with `y ⬝ x = 0` and `logHeight y ≤ B`,
  `2^{g+1} ≤ exp B`; `lemmaT_logHeight_false`: hence `exp B < 2^{g+1}` (in particular
  `exp B ≤ 2^g`) is contradictory. This is the form used after `schmidt_rat_two_three`.

Proof: by `ValuationGapBands.exists_gap_eq`, there are `l < l'` in the support of `y` with
`ν₂(x_{l'}) − ν₂(x_l) = ν₂(y_l) − ν₂(y_{l'})`, so `ν₂(y_l) > g`.
-/

namespace CollatzConjecture.Ledger.ValuationGapKernel

open Finset Height CollatzConjecture.Ledger.ValuationGapBands
  CollatzConjecture.Ledger.RatPlacesHeights

/-- Consecutive gaps `> g` give gaps `> g` between any two indices `i < j`. -/
theorem gap_of_consecutive {n g : ℕ} (x : Fin n → ℤ)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j)) :
    ∀ i j : Fin n, i < j → padicValInt 2 (x i) + g < padicValInt 2 (x j) := by
  have key : ∀ k : ℕ, ∀ i j : Fin n, (j : ℕ) = i + k + 1 →
      padicValInt 2 (x i) + g < padicValInt 2 (x j) := by
    intro k
    induction k with
    | zero => intro i j h; exact hcons i j (by omega)
    | succ k ih =>
      intro i j h
      have hm : (i : ℕ) + k + 1 < n := by omega
      have h1 := ih i ⟨i + k + 1, hm⟩ rfl
      have h2 := hcons ⟨i + k + 1, hm⟩ j (by simp; omega)
      omega
  intro i j hij
  exact key ((j : ℕ) - i - 1) i j (by have : (i : ℕ) < j := hij; omega)

/-- **Lemma T (general gap form).** If all `x_i ≠ 0` and `ν₂(x_i) + g < ν₂(x_j)` for `i < j`,
every nonzero integer relation `y ⬝ x = 0` has a nonzero coordinate divisible by `2^{g+1}`. -/
theorem lemmaT_of_gap {n g : ℕ} (x y : Fin n → ℤ) (hx : ∀ i, x i ≠ 0)
    (hgap : ∀ i j : Fin n, i < j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hy : y ≠ 0) (hrel : y ⬝ᵥ x = 0) :
    ∃ i, y i ≠ 0 ∧ (2 : ℤ) ^ (g + 1) ∣ y i ∧ (2 : ℤ) ^ (g + 1) ≤ |y i| := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum : ∑ l ∈ (univ : Finset (Fin n)), y l * x l = 0 := hrel
  have hc : ∃ l ∈ (univ : Finset (Fin n)), y l ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext fun l => h l (mem_univ l))
  obtain ⟨l, -, l', -, hll', hyl, -, heq⟩ :=
    exists_gap_eq 2 univ y x hsum hc (fun l _ => hx l)
  have hg := hgap l l' hll'
  have hv : g + 1 ≤ padicValInt 2 (y l) := by omega
  have hdvd : (2 : ℤ) ^ (g + 1) ∣ y l := by
    have := (padicValInt_dvd_iff (p := 2) (g + 1) (y l)).2 (Or.inr hv)
    exact_mod_cast this
  refine ⟨l, hyl, hdvd, ?_⟩
  exact Int.le_of_dvd (abs_pos.mpr hyl) ((dvd_abs _ _).mpr hdvd)

/-- **Lemma T** (`effsub.md`): consecutive 2-adic valuation gaps `> g` and all `x_i ≠ 0`
force every nonzero integer relation `y ⬝ x = 0` to have a nonzero coordinate divisible by
`2^{g+1}` (so of absolute value `≥ 2^{g+1}`). -/
theorem lemmaT {n g : ℕ} (x y : Fin n → ℤ) (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hy : y ≠ 0) (hrel : y ⬝ᵥ x = 0) :
    ∃ i, y i ≠ 0 ∧ (2 : ℤ) ^ (g + 1) ∣ y i ∧ (2 : ℤ) ^ (g + 1) ≤ |y i| :=
  lemmaT_of_gap x y hx (gap_of_consecutive x hcons) hy hrel

/-- Sup-norm form of Lemma T: `2^g < max_i |y_i|`. -/
theorem lemmaT_supNorm {n g : ℕ} [NeZero n] (x y : Fin n → ℤ) (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    (hy : y ≠ 0) (hrel : y ⬝ᵥ x = 0) :
    (2 : ℤ) ^ g < ⨆ i, |y i| := by
  obtain ⟨i, -, -, hi⟩ := lemmaT x y hx hcons hy hrel
  have hle : |y i| ≤ ⨆ j, |y j| := le_ciSup (f := fun j => |y j|) (Finite.bddAbove_range _) i
  have : (2 : ℤ) ^ g < 2 ^ (g + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  omega

/-- **Lemma T, height form.** If `y ∈ ℚⁿ∖{0}` satisfies `y ⬝ x = 0` and `logHeight y ≤ B`
(e.g. the conclusion of `schmidt_rat_two_three`), then `2^{g+1} ≤ exp B`. -/
theorem lemmaT_logHeight {n g : ℕ} (x : Fin n → ℤ) (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    {y : Fin n → ℚ} (hy : y ≠ 0) (hrel : y ⬝ᵥ (fun i => (x i : ℚ)) = 0) {B : ℝ}
    (hB : logHeight y ≤ B) :
    (2 : ℝ) ^ (g + 1) ≤ Real.exp B := by
  classical
  obtain ⟨z, hz, c, hc, hzc⟩ := exists_primitive hy
  have := nonempty_of_gcd hz
  have hz0 : z ≠ 0 := by
    intro h0
    have : ∀ j ∈ (univ : Finset (Fin n)), z j = 0 := fun j _ => by rw [h0]; rfl
    rw [Finset.gcd_eq_zero_iff.mpr this] at hz
    exact zero_ne_one hz
  have hzrel : z ⬝ᵥ x = 0 := by
    have hq : ((z ⬝ᵥ x : ℤ) : ℚ) = c * (y ⬝ᵥ (fun i => (x i : ℚ))) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrFun hzc i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    rw [hrel, mul_zero] at hq
    exact_mod_cast hq
  obtain ⟨j, -, -, hj⟩ := lemmaT x z hx hcons hz0 hzrel
  have hlog : logHeight y = Real.log (((⨆ i, |z i|) : ℤ) : ℝ) := by
    rw [← Height.logHeight_smul_eq_logHeight _ hc, ← hzc,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one hz]
  have hjs : |z j| ≤ ⨆ i, |z i| := le_ciSup (f := fun i => |z i|) (Finite.bddAbove_range _) j
  have hpos : (0 : ℝ) < (((⨆ i, |z i|) : ℤ) : ℝ) := by
    have : (0 : ℤ) < 2 ^ (g + 1) := by positivity
    exact_mod_cast (by omega : (0 : ℤ) < ⨆ i, |z i|)
  have hsup : (((⨆ i, |z i|) : ℤ) : ℝ) ≤ Real.exp B := by
    rw [← Real.exp_log hpos, ← hlog]; exact Real.exp_le_exp.mpr hB
  have : ((2 : ℤ) ^ (g + 1) : ℤ) ≤ ⨆ i, |z i| := hj.trans hjs
  calc (2 : ℝ) ^ (g + 1) = (((2 : ℤ) ^ (g + 1) : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ (((⨆ i, |z i|) : ℤ) : ℝ) := by exact_mod_cast this
    _ ≤ Real.exp B := hsup

/-- **Contradiction form** (effsub): a nonzero rational relation of `logHeight ≤ B` cannot exist
once `exp B < 2^{g+1}`; in particular once `exp B ≤ 2^g`. -/
theorem lemmaT_logHeight_false {n g : ℕ} (x : Fin n → ℤ) (hx : ∀ i, x i ≠ 0)
    (hcons : ∀ i j : Fin n, (i : ℕ) + 1 = j → padicValInt 2 (x i) + g < padicValInt 2 (x j))
    {y : Fin n → ℚ} (hy : y ≠ 0) (hrel : y ⬝ᵥ (fun i => (x i : ℚ)) = 0) {B : ℝ}
    (hB : logHeight y ≤ B) (hsmall : Real.exp B ≤ (2 : ℝ) ^ g) : False := by
  have h := lemmaT_logHeight x hx hcons hy hrel hB
  have : (2 : ℝ) ^ g < 2 ^ (g + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

end CollatzConjecture.Ledger.ValuationGapKernel

#print axioms CollatzConjecture.Ledger.ValuationGapKernel.lemmaT
#print axioms CollatzConjecture.Ledger.ValuationGapKernel.lemmaT_supNorm
#print axioms CollatzConjecture.Ledger.ValuationGapKernel.lemmaT_logHeight
#print axioms CollatzConjecture.Ledger.ValuationGapKernel.lemmaT_logHeight_false
