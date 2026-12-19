import Mathlib

/-!
# Floor pivot residue core (Ember 8, muse-ember-1.1)

Finite arithmetic cores for the guarded Floor-pivot last-helper obstruction
(notes n-c92ee9b3c6, n-f016b88de6, n-19b6735f51), part `lean-04b00f63a34e`.

Scope, plainly: this file lands the pivot arithmetic, the phase-table
identities, the predecessor lemma (analytic case plus the 330-case finite
check), and the excursion-orbit check. It does NOT formalize: the
word-congruence setup of n-13ed11e63b, the valuation invariant, the
backward-induction glue, or the 279-initial terminal enumeration. Those
remain unproved links; see the part write-up. No callback is discharged.
-/
namespace CollatzConjecture.FloorPivotResidueCore

/-- Buyer value at the pivot `v* = -223/243`: `B* = -442/27`. -/
theorem buyer_at_pivot : (2098 : ℚ) + 2304 * (-223 / 243) = -442 / 27 := by
  norm_num

/-- Upper merge at the pivot: `H* = -46`. -/
theorem merge_at_pivot : (5975 : ℚ) + 6561 * (-223 / 243) = -46 := by
  norm_num

/-- Upper merge identity: `H(v) = 9·(664 + 729v) - 1`. -/
theorem merge_eq (v : ℚ) : 5975 + 6561 * v = 9 * (664 + 729 * v) - 1 := by
  ring

/-- The three scalings of the base helper `664 + 729v`. -/
theorem scaled_helpers (v : ℚ) :
    2 * (664 + 729 * v) = 1328 + 1458 * v ∧ 3 * (664 + 729 * v) = 1992 + 2187 * v := by
  constructor <;> ring

/-- Residues mod 9 of the three helpers are `7, 5, 3`, never `1`;
the excluded fourth scaling would have residue `1`. -/
theorem helper_residues :
    (664 : ℕ) % 9 = 7 ∧ (1328 : ℕ) % 9 = 5 ∧ (1992 : ℕ) % 9 = 3 ∧ (4 * 664 : ℕ) % 9 = 1 := by
  decide

/-- The three helper slopes are `< 2304`; the fourth scaling exceeds it. -/
theorem helper_slopes : 729 < 2304 ∧ 1458 < 2304 ∧ 2187 < 2304 ∧ 2304 < 4 * 729 := by
  norm_num

/-- Slope bounds: `2^rho · 3^s < 2304` forces `rho ≤ 11` and `s ≤ 7`. -/
theorem slope_bounds {rho s : ℕ} (h : 2 ^ rho * 3 ^ s < 2304) : rho ≤ 11 ∧ s ≤ 7 := by
  constructor
  · by_contra hc
    push_neg at hc
    have h1 : 2 ^ 12 ≤ 2 ^ rho := pow_le_pow_right₀ (by norm_num) hc
    have h2 : 0 < 3 ^ s := by positivity
    have h3 : (2 : ℕ) ^ 12 * 1 ≤ 2 ^ rho * 3 ^ s :=
      mul_le_mul h1 h2 (by norm_num) (by norm_num)
    norm_num at h3
    omega
  · by_contra hc
    push_neg at hc
    have h1 : 3 ^ 8 ≤ 3 ^ s := pow_le_pow_right₀ (by norm_num) hc
    have h2 : 0 < 2 ^ rho := by positivity
    have h3 : (1 : ℕ) * 3 ^ 8 ≤ 2 ^ rho * 3 ^ s :=
      mul_le_mul h2 h1 (by norm_num) (by norm_num)
    norm_num at h3
    omega

/-- Buyer gaps `gap_q` at phases `1..8` (0-based index). -/
def gammaOf : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 4
  | _ => 0

/-- Buyer tail values `tail_u` at phases `1..8` (0-based index). -/
def tauOf : ℕ → ℕ
  | 0 => 23
  | 1 => 17
  | 2 => 25
  | 3 => 37
  | 4 => 55
  | 5 => 41
  | 6 => 61
  | 7 => 91
  | _ => 0

/-- Eight times the phase tolerances `epsilon = (0,0,0,0,3/8,1/2,1,1)`. -/
def eps8Of : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 3
  | 5 => 4
  | 6 => 8
  | 7 => 8
  | _ => 0

/-- Phase tolerance `epsilon` as a rational. -/
def epsOf (i : ℕ) : ℚ := (eps8Of i : ℚ) / 8

/-- Threshold exponents `d0` per phase. -/
def d0Of : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -2
  | 4 => -3
  | 5 => -1
  | 6 => 1
  | 7 => 2
  | _ => 0

/-- Next phase: `8 → 2`, otherwise successor (0-based indices). -/
def nextOf (i : ℕ) : ℕ := if i = 7 then 1 else i + 1

/-- Analytic threshold constant `C = 3ε + 1 - 2^γ ε'`. -/
def cOf (i : ℕ) : ℚ := 3 * epsOf i + 1 - (2 : ℚ) ^ (gammaOf i) * epsOf (nextOf i)

/-- Tabulated values of `C` per phase: `(1,1,1,1/4,1/8,1/2,2,4)`. -/
def cTabOf : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1 / 4
  | 4 => 1 / 8
  | 5 => 1 / 2
  | 6 => 2
  | 7 => 4
  | _ => 0

/-- Tail transitions: `3·tail - 1 = 2^γ · tail'` at every phase. -/
theorem tail_trans :
    ∀ i ∈ List.range 8, 3 * (tauOf i : ℤ) - 1 = (2 : ℤ) ^ (gammaOf i) * (tauOf (nextOf i) : ℤ) := by
  decide

/-- Every tail value is odd. -/
theorem tail_odd : ∀ i ∈ List.range 8, tauOf i % 2 = 1 := by
  decide

/-- The constant `C` takes its tabulated values. -/
theorem c_eq : ∀ i ∈ List.range 8, cOf i = cTabOf i := by
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  interval_cases i <;> norm_num [cOf, cTabOf, epsOf, eps8Of, gammaOf, nextOf]

/-- `2^{d0} ≤ C < 2^{d0+1}` at every phase. -/
theorem d0_bounds :
    ∀ i ∈ List.range 8, (2 : ℚ) ^ (d0Of i) ≤ cOf i ∧ cOf i < (2 : ℚ) ^ (d0Of i + 1) := by
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  interval_cases i <;> norm_num [cOf, epsOf, eps8Of, gammaOf, nextOf, d0Of]

/-- Bounds feeding the finite-case ranges of the predecessor lemma. -/
theorem table_bounds :
    ∀ i ∈ List.range 8,
      (-3 : ℤ) ≤ d0Of i ∧ d0Of i ≤ 2 ∧ (1 - d0Of i + (gammaOf i : ℤ)) ≤ 6
        ∧ (-3 : ℤ) ≤ d0Of i + 2 - (gammaOf i : ℤ) := by
  decide

/-- Next-phase caps: `tau' + epsilon' ≤ 92` at every phase. -/
theorem tau'_bound : ∀ i ∈ List.range 8, (tauOf (nextOf i) : ℚ) + epsOf (nextOf i) ≤ 92 := by
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  interval_cases i <;> norm_num [tauOf, nextOf, epsOf, eps8Of]

/-- Analytic case of the predecessor step: if `E = (2^γ·E' - 1 + p)/3`,
`E' ≤ ε'`, and `p ≤ 3ε + 1 - 2^γ·ε'`, then `E ≤ ε`. -/
theorem pred_analytic {γ : ℕ} {ε ε' E' E p : ℚ}
    (hE : E = ((2 : ℚ) ^ γ * E' - 1 + p) / 3) (hE' : E' ≤ ε')
    (hp : p ≤ 3 * ε + 1 - (2 : ℚ) ^ γ * ε') : E ≤ ε := by
  have h2γ : (0 : ℚ) ≤ (2 : ℚ) ^ γ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hE' h2γ
  linarith

/-- One tuple of the finite predecessor check, as a Bool: hypotheses
imply the ℤ-form conclusion or one of the two exceptional tuples. -/
def predHead (i k gj j : ℕ) : Bool :=
  (!decide ((2 * j + 1) % 3 ≠ 0))
    || (!decide ((2 ^ (gj + 1) * (2 * j + 1) + 1) % 3 = 0))
    || (!decide ((((2 * j + 1 : ℕ) : ℤ)) * (2 : ℤ) ^ k
        ≤ 8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i)))
    || (!decide (d0Of i < ((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ)))
    || (decide ((8 * (((2 ^ (gj + 1) * (2 * j + 1) + 1) / 3 : ℕ) : ℤ)
        * (2 : ℤ) ^ ((((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ)) + 2).toNat
        ≤ (8 * (tauOf i : ℤ) + eps8Of i) * 4)))
    || (decide (i = 4 ∧ 2 * j + 1 = 83 ∧ ((k : ℤ) - 3) = -1 ∧ gj + 1 = 2))
    || (decide (i = 5 ∧ 2 * j + 1 = 31 ∧ ((k : ℤ) - 3) = 1 ∧ gj + 1 = 1))

/-- The full finite predecessor check over all coded tuples. -/
def predFiniteCheck : Bool :=
  (List.range 8).all fun i => (List.range 6).all fun k =>
    (List.range 6).all fun gj => (List.range 369).all fun j => predHead i k gj j

set_option maxRecDepth 16384 in
/-- The finite predecessor check passes (`decide` certificate). -/
theorem pred_finite_check : predFiniteCheck = true := by
  decide

/-- Finite case of the predecessor lemma (`decide` certificate).

Encoding: phase index `i ∈ range 8`; `k ∈ range 6` codes displacement
`d' = k - 3`; `gj ∈ range 6` codes gap `g = gj + 1`; `j ∈ range 369` codes
odd `u' = 2j + 1`. Hypotheses are the ℤ-forms of `u'·2^{d'} ≤ tau' + epsilon'`
and `d > d0`. The conclusion is the ℤ-form of `E ≤ epsilon`
(`8·u·2^{d+2} ≤ (8·tau + 8·epsilon)·4`), or one of the two exceptional
tuples of n-f016b88de6 (phase 5: `u'=83, d'=-1, g=2`; phase 6:
`u'=31, d'=1, g=1`, 0-based indices `4, 5`). Exactly 330 tuples satisfy
the hypotheses. -/
theorem pred_finite :
    ∀ i ∈ List.range 8, ∀ k ∈ List.range 6, ∀ gj ∈ List.range 6, ∀ j ∈ List.range 369,
      (2 * j + 1) % 3 ≠ 0 →
      (2 ^ (gj + 1) * (2 * j + 1) + 1) % 3 = 0 →
      (((2 * j + 1 : ℕ) : ℤ)) * (2 : ℤ) ^ k ≤ 8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i) →
      d0Of i < ((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ) →
      (8 * (((2 ^ (gj + 1) * (2 * j + 1) + 1) / 3 : ℕ) : ℤ)
          * (2 : ℤ) ^ ((((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ)) + 2).toNat
        ≤ (8 * (tauOf i : ℤ) + eps8Of i) * 4)
      ∨ ((i = 4 ∧ 2 * j + 1 = 83 ∧ ((k : ℤ) - 3) = -1 ∧ gj + 1 = 2)
        ∨ (i = 5 ∧ 2 * j + 1 = 31 ∧ ((k : ℤ) - 3) = 1 ∧ gj + 1 = 1)) := by
  intro i hi k hk gj hgj j hj h1 h2 h3 h4
  have hall := pred_finite_check
  unfold predFiniteCheck at hall
  have s1 := List.all_eq_true.mp hall i hi
  have s2 := List.all_eq_true.mp s1 k hk
  have s3 := List.all_eq_true.mp s2 gj hgj
  have s4 := List.all_eq_true.mp s3 j hj
  by_cases hC : (8 * (((2 ^ (gj + 1) * (2 * j + 1) + 1) / 3 : ℕ) : ℤ)
        * (2 : ℤ) ^ ((((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ)) + 2).toNat
      ≤ (8 * (tauOf i : ℤ) + eps8Of i) * 4)
  · exact Or.inl hC
  · by_cases hE5 : (i = 4 ∧ 2 * j + 1 = 83 ∧ ((k : ℤ) - 3) = -1 ∧ gj + 1 = 2)
    · exact Or.inr (Or.inl hE5)
    · by_cases hE6 : (i = 5 ∧ 2 * j + 1 = 31 ∧ ((k : ℤ) - 3) = 1 ∧ gj + 1 = 1)
      · exact Or.inr (Or.inr hE6)
      · exfalso
        have e1 : (!decide ((2 * j + 1) % 3 ≠ 0)) = false := by simp [decide_eq_true h1]
        have e2 : (!decide ((2 ^ (gj + 1) * (2 * j + 1) + 1) % 3 = 0)) = false := by
          simp [decide_eq_true h2]
        have e3 : (!decide ((((2 * j + 1 : ℕ) : ℤ)) * (2 : ℤ) ^ k
            ≤ 8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i))) = false := by
          simp only [decide_eq_true h3, Bool.not_true]
        have e4 : (!decide (d0Of i < ((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ))
            + (gammaOf i : ℤ))) = false := by
          simp only [decide_eq_true h4, Bool.not_true]
        have eC : (decide ((8 * (((2 ^ (gj + 1) * (2 * j + 1) + 1) / 3 : ℕ) : ℤ)
            * (2 : ℤ) ^ ((((k : ℤ) - 3) - (((gj + 1 : ℕ) : ℤ)) + (gammaOf i : ℤ)) + 2).toNat
            ≤ (8 * (tauOf i : ℤ) + eps8Of i) * 4))) = false := by rw [decide_eq_false_iff_not]; exact hC
        have eE5 : (decide (i = 4 ∧ 2 * j + 1 = 83 ∧ ((k : ℤ) - 3) = -1 ∧ gj + 1 = 2)) = false := by
          rw [decide_eq_false_iff_not]; exact hE5
        have eE6 : (decide (i = 5 ∧ 2 * j + 1 = 31 ∧ ((k : ℤ) - 3) = 1 ∧ gj + 1 = 1)) = false := by
          rw [decide_eq_false_iff_not]; exact hE6
        unfold predHead at s4
        rw [e1, e2, e3, e4, eC, eE5, eE6] at s4
        simp at s4

/-- Predecessor identity: with `u = (2^g·u' + 1)/3` and
`d = d' - g + γ`, one has `3·(u·2^d - tau) = 2^γ·(u'·2^{d'} - tau') - 1 + 2^d`. -/
theorem pred_identity (i : ℕ) (hi : i < 8) (u' : ℕ) (d' : ℤ) (g : ℕ)
    (hu'g : (2 ^ g * u' + 1) % 3 = 0) :
    3 * ((((2 ^ g * u' + 1) / 3 : ℕ) : ℚ)
        * (2 : ℚ) ^ (d' - (g : ℤ) + (gammaOf i : ℤ)) - (tauOf i : ℚ))
      = (2 : ℚ) ^ (gammaOf i)
          * ((u' : ℚ) * (2 : ℚ) ^ d' - (tauOf (nextOf i) : ℚ))
        - 1 + (2 : ℚ) ^ (d' - (g : ℤ) + (gammaOf i : ℤ)) := by
  set U : ℚ := (((2 ^ g * u' + 1) / 3 : ℕ) : ℚ) with hU
  set P : ℚ := (2 : ℚ) ^ (d' - (g : ℤ) + (gammaOf i : ℤ)) with hP
  have hu3 : (3 : ℚ) * U = (2 : ℚ) ^ g * (u' : ℚ) + 1 := by
    have h1 : ((2 ^ g * u' + 1) / 3 : ℕ) * 3 = 2 ^ g * u' + 1 :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hu'g)
    calc (3 : ℚ) * U = U * 3 := by ring
      _ = (((2 ^ g * u' + 1) / 3 : ℕ) : ℚ) * 3 := by rw [hU]
      _ = ((2 ^ g * u' + 1 : ℕ) : ℚ) := by exact_mod_cast h1
      _ = (2 : ℚ) ^ g * (u' : ℚ) + 1 := by push_cast; ring
  have hγτ : (2 : ℚ) ^ (gammaOf i) * (tauOf (nextOf i) : ℚ) = 3 * (tauOf i : ℚ) - 1 := by
    have h := tail_trans i (List.mem_range.mpr (by omega))
    exact_mod_cast h.symm
  have h2gd : (2 : ℚ) ^ g * P = (2 : ℚ) ^ d' * (2 : ℚ) ^ (gammaOf i) := by
    have hexp : (g : ℤ) + (d' - (g : ℤ) + (gammaOf i : ℤ)) = d' + (gammaOf i : ℤ) := by ring
    rw [hP, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hexp,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
  calc 3 * (U * P - (tauOf i : ℚ))
      = ((2 : ℚ) ^ g * (u' : ℚ) + 1) * P - 3 * (tauOf i : ℚ) := by
        have hrw : (3 : ℚ) * (U * P - (tauOf i : ℚ)) = ((3 : ℚ) * U) * P - 3 * (tauOf i : ℚ) := by
          ring
        rw [hrw, hu3]
    _ = (u' : ℚ) * ((2 : ℚ) ^ g * P) + P - 3 * (tauOf i : ℚ) := by ring
    _ = (u' : ℚ) * ((2 : ℚ) ^ d' * (2 : ℚ) ^ (gammaOf i)) + P - 3 * (tauOf i : ℚ) := by
        rw [h2gd]
    _ = (2 : ℚ) ^ (gammaOf i) * ((u' : ℚ) * (2 : ℚ) ^ d' - (tauOf (nextOf i) : ℚ))
          - 1 + P := by
        linear_combination hγτ

/-- Predecessor lemma (n-f016b88de6): from a next state `(u', d')` with
`u'` odd, not divisible by 3, `d' ≤ 2`, and error bound `E' ≤ epsilon'`,
the predecessor error satisfies `E ≤ epsilon`, except the two tuples
`(83, -1, 2)` at phase 5 and `(31, 1, 1)` at phase 6 (0-based `i = 4, 5`),
where the predecessor `u` is divisible by 3. -/
theorem pred_lemma (i : ℕ) (hi : i < 8) (u' : ℕ) (d' : ℤ) (g : ℕ)
    (hu'odd : u' % 2 = 1) (hu'3 : u' % 3 ≠ 0) (hg : 1 ≤ g)
    (hu'g : (2 ^ g * u' + 1) % 3 = 0) (hd'2 : d' ≤ 2)
    (hE' : (u' : ℚ) * (2 : ℚ) ^ d' - (tauOf (nextOf i) : ℚ) ≤ epsOf (nextOf i)) :
    (((2 ^ g * u' + 1) / 3 : ℕ) : ℚ)
        * (2 : ℚ) ^ (d' - (g : ℤ) + (gammaOf i : ℤ)) - (tauOf i : ℚ) ≤ epsOf i
    ∨ ((i = 4 ∧ u' = 83 ∧ d' = -1 ∧ g = 2) ∨ (i = 5 ∧ u' = 31 ∧ d' = 1 ∧ g = 1)) := by
  set u : ℕ := (2 ^ g * u' + 1) / 3 with hu_def
  set d : ℤ := d' - (g : ℤ) + (gammaOf i : ℤ) with hd_def
  have hid := pred_identity i hi u' d' g hu'g
  rw [← hu_def, ← hd_def] at hid
  by_cases hcase : (2 : ℚ) ^ d ≤ cOf i
  · left
    have hE : (u : ℚ) * (2 : ℚ) ^ d - (tauOf i : ℚ)
        = ((2 : ℚ) ^ (gammaOf i)
            * ((u' : ℚ) * (2 : ℚ) ^ d' - (tauOf (nextOf i) : ℚ)) - 1 + (2 : ℚ) ^ d) / 3 := by
      linarith [hid]
    exact pred_analytic hE hE' hcase
  · push_neg at hcase
    have himem : i ∈ List.range 8 := List.mem_range.mpr hi
    obtain ⟨hd0ge, hd0le, hgmax, hdmin⟩ := table_bounds i himem
    have hd0bd := d0_bounds i himem
    have hd0lt : d0Of i < d := by
      by_contra hle
      push_neg at hle
      have hle2 : (2 : ℚ) ^ d ≤ (2 : ℚ) ^ (d0Of i) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith [hd0bd.1, hcase, hle2]
    have hg6 : g ≤ 6 := by
      have h6 : (g : ℤ) ≤ 6 := by omega
      exact_mod_cast h6
    have hd'ge : -3 ≤ d' := by omega
    have hdge : -2 ≤ d := by omega
    have htau92 : (tauOf (nextOf i) : ℚ) + epsOf (nextOf i) ≤ 92 := tau'_bound i himem
    have h1 : (u' : ℚ) * (2 : ℚ) ^ d' ≤ 92 := by linarith [hE', htau92]
    have h2 : (2 : ℚ) ^ (-d') ≤ 8 := by
      have hle : -d' ≤ 3 := by omega
      calc (2 : ℚ) ^ (-d') ≤ (2 : ℚ) ^ (3 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) hle
        _ = 8 := by norm_num
    have h3 : ((u' : ℚ) * (2 : ℚ) ^ d') * (2 : ℚ) ^ (-d') = (u' : ℚ) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      simp
    have hu'le : u' ≤ 736 := by
      have h4 : (u' : ℚ) ≤ 736 := by
        rw [← h3]
        calc ((u' : ℚ) * (2 : ℚ) ^ d') * (2 : ℚ) ^ (-d') ≤ 92 * 8 :=
              mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ = 736 := by norm_num
      exact_mod_cast h4
    obtain ⟨j, hj⟩ : ∃ j : ℕ, u' = 2 * j + 1 := ⟨u' / 2, by omega⟩
    have hkcast : (((d' + 3).toNat : ℤ)) = d' + 3 := Int.toNat_of_nonneg (by omega)
    have hg1 : g - 1 + 1 = g := by omega
    have hQ : (u' : ℚ) * (2 : ℚ) ^ (d' + 3)
        ≤ 8 * (tauOf (nextOf i) : ℚ) + (eps8Of (nextOf i) : ℚ) := by
      have h1' : (u' : ℚ) * (2 : ℚ) ^ d'
          ≤ (tauOf (nextOf i) : ℚ) + epsOf (nextOf i) := by linarith [hE']
      have hpow : (2 : ℚ) ^ (d' + 3) = (2 : ℚ) ^ d' * 8 := by
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
      have heps : epsOf (nextOf i) = (eps8Of (nextOf i) : ℚ) / 8 := rfl
      rw [hpow]
      linarith [h1', heps]
    have hZ3 : (((2 * j + 1 : ℕ) : ℤ)) * (2 : ℤ) ^ (d' + 3).toNat
        ≤ 8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i) := by
      have hQz : (((u' : ℤ) * (2 : ℤ) ^ (d' + 3).toNat : ℤ) : ℚ)
          ≤ ((8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i) : ℤ) : ℚ) := by
        push_cast
        rw [← zpow_natCast, hkcast]
        exact hQ
      have hZi : (u' : ℤ) * (2 : ℤ) ^ (d' + 3).toNat
          ≤ 8 * (tauOf (nextOf i) : ℤ) + eps8Of (nextOf i) := by exact_mod_cast hQz
      rw [hj] at hZi
      exact hZi
    have hfin := pred_finite i himem (d' + 3).toNat (List.mem_range.mpr (by omega))
      (g - 1) (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega))
      (by rw [← hj]; exact hu'3)
      (by rw [← hj, hg1]; exact hu'g)
      hZ3
      (by rw [hkcast, hg1]; omega)
    rw [hkcast, hg1, ← hj, ← hu_def] at hfin
    have hexp : (((d' + 3) - 3) - (g : ℤ) + (gammaOf i : ℤ)) + 2 = d + 2 := by
      rw [hd_def]; ring
    rw [hexp] at hfin
    rcases hfin with hZ | hexc
    · left
      have hd2 : (((d + 2).toNat : ℤ)) = d + 2 := Int.toNat_of_nonneg (by omega)
      have hQ : (8 : ℚ) * (u : ℚ) * (2 : ℚ) ^ (d + 2)
          ≤ (8 * (tauOf i : ℚ) + (eps8Of i : ℚ)) * 4 := by
        have hcast : ((8 * (u : ℤ) * (2 : ℤ) ^ (d + 2).toNat : ℤ) : ℚ)
            ≤ (((8 * (tauOf i : ℤ) + eps8Of i) * 4 : ℤ) : ℚ) := by exact_mod_cast hZ
        push_cast at hcast
        rw [← zpow_natCast, hd2] at hcast
        exact hcast
      have hpow4 : (2 : ℚ) ^ (d + 2) = (2 : ℚ) ^ d * 4 := by
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
      have heps : epsOf i = (eps8Of i : ℚ) / 8 := rfl
      rw [heps]
      rw [hpow4] at hQ
      linarith [hQ]
    · right
      rcases hexc with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨h1, h2, by omega, h4⟩
      · exact Or.inr ⟨h1, h2, by omega, h4⟩

/-- 2-adic valuation with fuel (structural recursion for `decide`). -/
def v2aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else if n % 2 = 0 then 1 + v2aux fuel (n / 2) else 0

/-- Odd-step map `u ↦ (3u - 1) / 2^{v_2(3u-1)}` with fuelled valuation. -/
def stepN (u : ℕ) : ℕ := (3 * u - 1) / 2 ^ (v2aux 20 (3 * u - 1))

/-- Excursion-orbit check: odd `u ≤ 11` enter `{1, 5, 7}` within 8 steps
and never hit a tail value `{23, 17, 25, 37, 55, 41, 61, 91}`. -/
theorem excursion_orbits :
    ∀ u ∈ [1, 3, 5, 7, 9, 11],
      (∀ j ∈ List.range 9, stepN^[j] u ∉ [23, 17, 25, 37, 55, 41, 61, 91])
        ∧ stepN^[8] u ∈ [1, 5, 7] := by
  decide

/-- The entered set `{1, 5, 7}` is forward-closed under `stepN`. -/
theorem stepN_fixed : stepN 1 = 1 ∧ stepN 5 = 7 ∧ stepN 7 = 5 := by
  decide

end CollatzConjecture.FloorPivotResidueCore
