import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Collatz.Community.Ledger.DelayMergePairWalk
import Collatz.Community.Ledger.BulkDelayMergeFinite

/-!
# Height-drop repair lemmas for the bulk delay-merge ratio (items (1)-(2))

From the audit note n-fda8acf957, which repairs the `m = 0`
agreement-run step of n-6940420991: the unconditional
`|e| <= t/2` suffix-survival argument there is not valid as
stated (see also the counterexample in
`BulkDelayMergeFinite.m_zero_abs_le_false`); the repair bounds
the suffix normalized constant using a height-drop allowance
instead of suffix survival.

* **(1)** `alpha_le_rat` / `alpha_le_real` / `alpha_le_exp`: for a suffix orbit
  word, the normalized constant
  `alpha = sum over odd steps j of 2^j / 3^{ones_{j+1}}`
  (the i-th odd step contributes `2^{j_i} / 3^i`) satisfies
  `alpha <= (k/2) * exp(Drop)` whenever every odd-step height
  increment `i*log 3 - (j_i+1)*log 2` is at least `-Drop`.
  The rational form `alpha_le_rat` has the equivalent integer
  hypothesis `2^{j+1} <= 3^{ones} * D` with abstract `D`,
  instantiated at `D = exp(Drop)` in `alpha_le_exp`.

* **(2)** `agreement_dvd` / `agreement_pow_le`: an agreement
  run of length `L` (identical bits for `L` steps, grade gap
  `m = 0` throughout) forces `(2^L : ℤ) ∣ (y - x)` for the
  intercept `e = y - x`, hence `2^L <= |e|` when `e ≠ 0`
  (i.e. `L <= log2 |e|`).

The probabilistic good-event step that supplies the height
drop bound in the application (Azuma/tilt assembly of
n-fda8acf957) is not formalized here and not claimed. Item
(3), the entropy concavity bound, is in the companion file
`HeightDropEntropy.lean`. BAL citation, S cover/StepOnS,
both row-314 callbacks, and ChartAsk remain open.

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.HeightDropFinite

open CollatzConjecture.DelayMergePairWalk (step)
open CollatzConjecture.BulkDelayMergeFinite (onesUpTo affC affine_eq)

/-- The odd-count of a length-`t` prefix is the number of odd
iterates in it. -/
lemma onesUpTo_eq_card_filter (x t : ℕ) :
    onesUpTo x t
      = ((Finset.range t).filter (fun j => step^[j] x % 2 = 1)).card := by
  have hsum : onesUpTo x t = ∑ j ∈ Finset.range t, (step^[j] x % 2) := by
    induction t with
    | zero => simp [onesUpTo]
    | succ t ih => rw [Finset.sum_range_succ]; simp [onesUpTo, ih]
  rw [hsum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : step^[j] x % 2 = 1
  · rw [if_pos h]; exact h
  · have h0 : step^[j] x % 2 = 0 := by omega
    rw [if_neg h]; exact h0

/-- Normalized affine constant of the length-`t` suffix word of
`x`, over any field: sum over odd steps `j < t` of
`2^j / 3^{ones_{j+1}}`, where `ones_{j+1}` is the index of that
odd step. -/
def alpha {F : Type*} [Field F] (x t : ℕ) : F :=
  ∑ j ∈ (Finset.range t).filter (fun j => step^[j] x % 2 = 1),
    (2 : F) ^ j / (3 : F) ^ (onesUpTo x (j + 1))

/-- Item (1), rational/integer form: if every odd step satisfies
`2^{j+1} <= 3^{ones_{j+1}} * D` (the integer form of
`2^{j_i} <= 3^i * exp(Drop) / 2`), then
`2 * alpha <= k * D` for the odd count `k`. -/
lemma alpha_le_rat {D : ℚ} {x t : ℕ}
    (hD : ∀ j < t, step^[j] x % 2 = 1 →
      (2 : ℚ) ^ (j + 1) ≤ (3 : ℚ) ^ (onesUpTo x (j + 1)) * D) :
    2 * alpha x t ≤ (onesUpTo x t : ℚ) * D := by
  have hcard : ((Finset.range t).filter
      (fun j => step^[j] x % 2 = 1)).card = onesUpTo x t :=
    (onesUpTo_eq_card_filter x t).symm
  calc 2 * alpha x t
      = ∑ j ∈ (Finset.range t).filter (fun j => step^[j] x % 2 = 1),
          (2 : ℚ) ^ (j + 1) / (3 : ℚ) ^ (onesUpTo x (j + 1)) := by
        unfold alpha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]; ring
    _ ≤ ∑ _j ∈ (Finset.range t).filter
          (fun j => step^[j] x % 2 = 1), D := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_filter.mp hj
        have h := hD j (Finset.mem_range.mp hj'.1) hj'.2
        rw [div_le_iff₀ (pow_pos (show (0 : ℚ) < 3 by norm_num) _)]
        linarith
    _ = (onesUpTo x t : ℚ) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Item (1), real form with abstract bound `D`: same proof
over `ℝ`. -/
lemma alpha_le_real {D : ℝ} {x t : ℕ}
    (hD : ∀ j < t, step^[j] x % 2 = 1 →
      (2 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ (onesUpTo x (j + 1)) * D) :
    2 * alpha x t ≤ (onesUpTo x t : ℝ) * D := by
  have hcard : ((Finset.range t).filter
      (fun j => step^[j] x % 2 = 1)).card = onesUpTo x t :=
    (onesUpTo_eq_card_filter x t).symm
  calc 2 * alpha x t
      = ∑ j ∈ (Finset.range t).filter (fun j => step^[j] x % 2 = 1),
          (2 : ℝ) ^ (j + 1) / (3 : ℝ) ^ (onesUpTo x (j + 1)) := by
        unfold alpha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]; ring
    _ ≤ ∑ _j ∈ (Finset.range t).filter
          (fun j => step^[j] x % 2 = 1), D := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_filter.mp hj
        have h := hD j (Finset.mem_range.mp hj'.1) hj'.2
        rw [div_le_iff₀ (pow_pos (show (0 : ℝ) < 3 by norm_num) _)]
        linarith
    _ = (onesUpTo x t : ℝ) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Item (1), real form: if every suffix height increment
`ones_{j+1} * log 3 - (j+1) * log 2` is at least `-Drop` at odd
steps `j`, then `alpha <= (k/2) * exp(Drop)`. -/
theorem alpha_le_exp (x t : ℕ) (Drop : ℝ)
    (h : ∀ j < t, step^[j] x % 2 = 1 →
      -Drop ≤ (onesUpTo x (j + 1) : ℝ) * Real.log 3
        - ((j + 1 : ℕ) : ℝ) * Real.log 2) :
    alpha x t ≤ ((onesUpTo x t : ℝ) / 2) * Real.exp Drop := by
  have hD : ∀ j < t, step^[j] x % 2 = 1 →
      (2 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ (onesUpTo x (j + 1)) * Real.exp Drop := by
    intro j hj hjodd
    have hj' := h j hj hjodd
    have e1 : (2 : ℝ) ^ (j + 1)
        = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.log_pow,
        Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity)]
    have e2 : (3 : ℝ) ^ (onesUpTo x (j + 1)) * Real.exp Drop
        = Real.exp ((onesUpTo x (j + 1) : ℝ) * Real.log 3 + Drop) := by
      rw [← Real.exp_log
        (show (0 : ℝ) < (3 : ℝ) ^ (onesUpTo x (j + 1)) by positivity),
        ← Real.log_pow, ← Real.exp_add]
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    linarith
  have hle := alpha_le_real (D := Real.exp Drop) hD
  linarith

/-- Agreement of the first `L` bits forces equal odd counts. -/
lemma onesUpTo_eq_of_agree {x y : ℕ} : ∀ (L : ℕ),
    (∀ j < L, step^[j] x % 2 = step^[j] y % 2) →
    onesUpTo x L = onesUpTo y L := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hL := h L (by omega)
    simp [onesUpTo, ih', hL]

/-- Agreement of the first `L` bits forces equal affine
constants (the normalized constant depends only on the word). -/
lemma affC_eq_of_agree {x y : ℕ} : ∀ (L : ℕ),
    (∀ j < L, step^[j] x % 2 = step^[j] y % 2) →
    affC x L = affC y L := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hL := h L (by omega)
    by_cases hb : step^[L] x % 2 = 0
    · have hby : step^[L] y % 2 = 0 := by rw [← hL]; exact hb
      simp [affC, hb, hby, ih']
    · have hby : step^[L] y % 2 ≠ 0 := by rw [← hL]; exact hb
      simp [affC, hb, hby, ih']

/-- Item (2): an agreement run of length `L` at grade gap
`m = 0` forces `2^L ∣ e` for the intercept `e = y - x`. From
the affine identities at time `L`,
`2^L * (Y_L - X_L) = 3^{o_L} * (y - x)`, and `gcd(2^L, 3^{o_L}) = 1`. -/
theorem agreement_dvd {x y L : ℕ}
    (h : ∀ j < L, step^[j] x % 2 = step^[j] y % 2) :
    ((2 ^ L : ℕ) : ℤ) ∣ ((y : ℤ) - (x : ℤ)) := by
  by_cases hL : L = 0
  · subst hL; exact one_dvd _
  · have h1 := affine_eq x L
    have h2 := affine_eq y L
    have ho := onesUpTo_eq_of_agree L h
    have hc := affC_eq_of_agree L h
    rw [← ho, ← hc] at h2
    have e1 : (2 : ℤ) ^ L * ((step^[L] x : ℕ) : ℤ)
        = (3 : ℤ) ^ (onesUpTo x L) * (x : ℤ) + (affC x L : ℤ) := by
      exact_mod_cast h1
    have e2 : (2 : ℤ) ^ L * ((step^[L] y : ℕ) : ℤ)
        = (3 : ℤ) ^ (onesUpTo x L) * (y : ℤ) + (affC x L : ℤ) := by
      exact_mod_cast h2
    have heq : (3 : ℤ) ^ (onesUpTo x L) * ((y : ℤ) - (x : ℤ))
        = (2 : ℤ) ^ L
          * (((step^[L] y : ℕ) : ℤ) - ((step^[L] x : ℕ) : ℤ)) := by
      linear_combination e1 - e2
    have hdvd3 : ((2 ^ L : ℕ) : ℤ)
        ∣ (3 : ℤ) ^ (onesUpTo x L) * ((y : ℤ) - (x : ℤ)) :=
      ⟨_, by push_cast; exact heq⟩
    have h3abs : ((3 : ℤ)).natAbs = 3 := rfl
    have hNat : 2 ^ L ∣ (3 ^ (onesUpTo x L)) * ((y : ℤ) - (x : ℤ)).natAbs := by
      have hh := (Int.natAbs_dvd_natAbs).mpr hdvd3
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, h3abs] at hh
      exact hh
    have hmod2 : (3 : ℕ) ^ (onesUpTo x L) % 2 = 1 := by
      have hh := Nat.ModEq.pow (onesUpTo x L) (show (3 : ℕ) ≡ 1 [MOD 2] by decide)
      have hh' : (3 : ℕ) ^ (onesUpTo x L) % 2 = 1 ^ (onesUpTo x L) % 2 := hh
      rw [one_pow] at hh'
      exact hh'.trans (by decide)
    have hcop2 : Nat.Coprime 2 (3 ^ (onesUpTo x L)) :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr (by
        rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have hcop : Nat.Coprime (2 ^ L) (3 ^ (onesUpTo x L)) :=
      (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hL) 2 _).mpr hcop2
    have hNat' : 2 ^ L ∣ ((y : ℤ) - (x : ℤ)).natAbs * 3 ^ (onesUpTo x L) := by
      rw [mul_comm ((y : ℤ) - (x : ℤ)).natAbs (3 ^ (onesUpTo x L))]
      exact hNat
    have hNat2 : 2 ^ L ∣ ((y : ℤ) - (x : ℤ)).natAbs :=
      hcop.dvd_of_dvd_mul_right hNat'
    exact (Int.natAbs_dvd_natAbs).mp (by
      rw [Int.natAbs_natCast]; exact hNat2)

/-- Item (2), size form: if `e ≠ 0` then `2^L <= |e|`, i.e.
`L <= log2 |e|`. -/
theorem agreement_pow_le {x y L : ℕ}
    (h : ∀ j < L, step^[j] x % 2 = step^[j] y % 2)
    (he : (y : ℤ) - (x : ℤ) ≠ 0) :
    2 ^ L ≤ ((y : ℤ) - (x : ℤ)).natAbs := by
  have hd := (Int.natAbs_dvd_natAbs).mpr (agreement_dvd h)
  simp only [Int.natAbs_natCast] at hd
  have hpos : 0 < ((y : ℤ) - (x : ℤ)).natAbs :=
    Nat.pos_of_ne_zero (by simp only [ne_eq, Int.natAbs_eq_zero]; exact he)
  exact Nat.le_of_dvd hpos hd

end CollatzConjecture.HeightDropFinite
