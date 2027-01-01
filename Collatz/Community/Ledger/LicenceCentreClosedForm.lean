import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Dist

/-!
Licence centres in closed form; `F` is a 3-adic isometry; the (RC)
representative criterion (jackrichardson, note `n-2349d468e3`, building on
Kelvin `n-fb4bec309d` and `n-c4bfabc671`).

Abstract core, as the part allows.  Three statements:

1. Closed form: with `D(v) = D0 + 3^156 * u * v`, the centre equation
   `D(F j) = -2^(1 - a_j)`, `a_j = a0 + P * j`, is solved by
   `F j = alpha + beta * gamma^j` with `alpha = -D0 / (3^156 * u)`,
   `beta = -2^(1 - a0) / (3^156 * u)`, `gamma = 2^(-P)`.  For
   `P = 2 * 3^155` this `gamma` is `((4^(3^155) : ℕ) : ℚ)⁻¹`, and
   `v3(beta) = -156` when `v3(u) = 0` (in the note `u = 2^-199`).
2. Isometry: generalising `156` to `e ≥ 1`, for
   `gamma e = ((4^(3^(e-1)) : ℕ) : ℚ)⁻¹` and any `alpha beta` with
   `v3(beta) = -e`, the map `F j = alpha + beta * gamma e ^ j` satisfies
   `v3(F j - F k) = v3(j - k)` for `j ≠ k` (LTE:
   `v3(4^(3^(e-1) * d) - 1) = e + v3(d)`).  Hence `F` is injective on
   residues mod `3^K`: `j k < 3^K` and `v3(F j - F k) ≥ K` force `j = k`,
   and `F j = F k` with `j k < 3^K` forces `j = k`.  Surjectivity onto
   `Z_3` / existence of the discrete logs `sigma tau` is the
   completeness/pigeonhole step and is *not* formalised here.
3. (RC) representative criterion, integer-ball form: balls
   `U j = {h | h ≡ r j [ZMOD 3^(l j)]}`, `l j = L + 2 * P * j`, canonical
   pair `b = tau_rep`, `s = sigma_rep` in `[0, 3^L)`, `b ≥ 1`, `s ≠ b`,
   `r b ≡ r 0 + 2 [ZMOD 3^L]`, every ball `U j` (`j ≥ 1`) meeting
   `B = {h | h ≡ r b - 1 [ZMOD 3^(l b)]}` has `j ≡ s [MOD 3^L]`.
   Given the measure step as an explicit hypothesis (some `h ∈ B`
   avoiding every strictly deeper ball and, when `s < b`, the dangerous
   ball `U s`), there is an integer `h` with `h - 1 ∈ U 0`, `h + 1 ∈ U b`
   and `h ∉ U j` for all `j`: adjacent licences do not force `h`.

Connection: this supports the row-314 callback route
(`Row314Ray40ThreeGates.open_steps_iff` at `Row314ResidualBuyerRank.rank`,
toward `noDivergentOrbit` and `noNontrivialCycle`) by making the licence
centres explicit and reducing adjacent-licence coupling (RC) to the
`sigma_rep`/`tau_rep` comparison plus one dangerous-ball congruence.
It proves no link in that chain and discharges neither callback.
Explicit remaining links: identification of `alpha beta gamma r l` with
the actual Kelvin licence centres (including the centre correction
`r j = F j + 3^(l j - 23) * unit`), surjectivity of `F` on `Z_3` and
existence of `sigma tau`, the Haar-measure step supplied here as
`hmeasure`, the actual comparison `s` vs `b` / dangerous-ball
non-covering, (RC) itself, any licence/edge/rank transfer from
neighbours to `B = 82 + 288h`, both row-314 callbacks, ChartAsk.
-/

namespace LicenceCentreClosedForm

/-- `gamma e = 4^(-3^(e-1))`; for `e = 156` this is `2^(-2 * 3^155)`. -/
def gamma (e : ℕ) : ℚ := ((4 ^ (3 ^ (e - 1)) : ℕ) : ℚ)⁻¹

/-- The centre map `F j = alpha + beta * gamma^j`. -/
def centreF (α β : ℚ) (e j : ℕ) : ℚ := α + β * gamma e ^ j

theorem gamma_ne_zero (e : ℕ) : gamma e ≠ 0 := by
  simp [gamma]

theorem padicValRat_gamma (e : ℕ) : padicValRat 3 (gamma e) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simp only [gamma, padicValRat.inv, padicValRat.of_nat, Nat.multiplicity_pow,
    multiplicity_eq_zero_of_not_dvd (a := 3) (b := 4) (by norm_num : ¬ 3 ∣ 4),
    mul_zero, Nat.cast_zero, neg_zero]

/-- LTE input: `v3(4^(3^(e-1) * d) - 1) = e + v3(d)` for `e ≥ 1`, `d ≠ 0`. -/
theorem multiplicity_four_pow_sub_one {e d : ℕ} (he : 1 ≤ e) (hd : d ≠ 0) :
    multiplicity 3 (4 ^ (3 ^ (e - 1) * d) - 1) = e + multiplicity 3 d := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hbase : multiplicity 3 (4 ^ (3 ^ (e - 1)) - 1) = e := by
    have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
      (n := 3 ^ (e - 1)) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by positivity)
    have h2 : multiplicity 3 (3 ^ (e - 1)) = e - 1 :=
      Nat.multiplicity_prime_pow (e - 1)
    rw [one_pow, show (4 : ℕ) - 1 = 3 from rfl, Nat.Prime.multiplicity_self (p := 3), h2] at h
    omega
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4 ^ (3 ^ (e - 1)))
    (y := 1) (n := d) (by decide) (by
      have : 1 ≤ 3 ^ (e - 1) := Nat.one_le_pow _ _ (by norm_num)
      calc (1 : ℕ) < 4 := by norm_num
        _ ≤ 4 ^ (3 ^ (e - 1)) := Nat.le_self_pow (by omega) 4)
    (by
      have h1 : 4 ^ (3 ^ (e - 1)) ≡ 1 [MOD 3] := by
        have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
        simpa using this.pow (3 ^ (e - 1))
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num))).mp h1.symm)
    (by
      intro hdvd
      have : Nat.Coprime 3 (4 ^ (3 ^ (e - 1))) :=
        Nat.Coprime.pow_right _ (by decide)
      exact absurd (Nat.Coprime.eq_one_of_dvd this hdvd) (by norm_num))
    hd
  rwa [← pow_mul, one_pow, hbase] at h

/-- `v3(gamma e ^ d - 1) = e + v3(d)` for `e ≥ 1`, `d ≠ 0`. -/
theorem padicValRat_gamma_pow_sub_one {e d : ℕ} (he : 1 ≤ e) (hd : d ≠ 0) :
    padicValRat 3 (gamma e ^ d - 1) = e + multiplicity 3 d := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  set M := 3 ^ (e - 1) * d with hM
  have hγ : gamma e ^ d = ((4 ^ M : ℕ) : ℚ)⁻¹ := by
    simp [gamma, ← Nat.cast_pow, ← pow_mul, hM, mul_comm]
  have hx : (1 : ℚ) ≤ (4 ^ M : ℕ) := by
    exact_mod_cast Nat.one_le_pow M 4 (by norm_num)
  have hsub : gamma e ^ d - 1 = -(((4 ^ M - 1 : ℕ) : ℚ) / (4 ^ M : ℕ)) := by
    rw [hγ]
    field_simp
    rw [Nat.cast_sub (Nat.one_le_pow M 4 (by norm_num))]
    push_cast
    ring
  rw [hsub, padicValRat.neg,
    padicValRat.div (by
      exact_mod_cast Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by positivity) (by norm_num)))
      (by positivity),
    padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_four_pow_sub_one he hd]
  simp [Nat.multiplicity_pow, multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]

theorem beta_ne_zero {β : ℚ} {e : ℕ} (he : 1 ≤ e)
    (hβ : padicValRat 3 β = -e) : β ≠ 0 := by
  rintro rfl
  simp at hβ
  omega

/-- `F j ≠ F k` for `j ≠ k`: the difference is
`beta * gamma^k * (gamma^(j-k) - 1)` up to sign, of finite valuation. -/
theorem centreF_sub_ne_zero {α β : ℚ} {e j k : ℕ} (he : 1 ≤ e)
    (hβ : padicValRat 3 β = -e) (hjk : j ≠ k) :
    centreF α β e j - centreF α β e k ≠ 0 := by
  wlog hlt : k < j generalizing j k with H
  · have h := H (j := k) (k := j) (Ne.symm hjk) (by omega)
    intro hzero
    apply h
    linarith [hzero]
  obtain ⟨d, hdj, hd⟩ : ∃ d, j = k + d ∧ d ≠ 0 := ⟨j - k, by omega, by omega⟩
  subst hdj
  have hdiff : centreF α β e (k + d) - centreF α β e k
      = β * gamma e ^ k * (gamma e ^ d - 1) := by
    simp [centreF, pow_add]
    ring
  rw [hdiff]
  refine mul_ne_zero (mul_ne_zero (beta_ne_zero he hβ) (pow_ne_zero _ (gamma_ne_zero e))) ?_
  intro hzero
  have hval := padicValRat_gamma_pow_sub_one he (show d ≠ 0 from by omega)
  rw [hzero] at hval
  simp at hval
  omega

/-- The isometry: `v3(F j - F k) = v3(j - k)` for `j ≠ k`. -/
theorem padicValRat_centreF_sub {α β : ℚ} {e j k : ℕ} (he : 1 ≤ e)
    (hβ : padicValRat 3 β = -e) (hjk : j ≠ k) :
    padicValRat 3 (centreF α β e j - centreF α β e k)
      = padicValRat 3 ((j : ℚ) - k) := by
  wlog hlt : k < j generalizing j k with H
  · have h := H (j := k) (k := j) (Ne.symm hjk) (by omega)
    rw [show centreF α β e j - centreF α β e k
        = -(centreF α β e k - centreF α β e j) by ring,
      show ((j : ℚ) - k) = -((k : ℚ) - j) by ring,
      padicValRat.neg, padicValRat.neg]
    exact h
  obtain ⟨d, hd, rfl⟩ : ∃ d, d ≠ 0 ∧ j = k + d := ⟨j - k, by omega, by omega⟩
  have hdiff : centreF α β e (k + d) - centreF α β e k
      = β * gamma e ^ k * (gamma e ^ d - 1) := by
    simp [centreF, pow_add]
    ring
  have hγd : gamma e ^ d - 1 ≠ 0 := by
    intro hzero
    have hval := padicValRat_gamma_pow_sub_one he hd
    rw [hzero] at hval
    simp at hval
    omega
  rw [hdiff,
    padicValRat.mul (mul_ne_zero (beta_ne_zero he hβ) (pow_ne_zero _ (gamma_ne_zero e))) hγd,
    padicValRat.mul (beta_ne_zero he hβ) (pow_ne_zero _ (gamma_ne_zero e)),
    padicValRat.pow, padicValRat_gamma, hβ,
    padicValRat_gamma_pow_sub_one he hd]
  have hrhs : padicValRat 3 (((k + d : ℕ) : ℚ) - k) = multiplicity 3 d := by
    have : (((k + d : ℕ) : ℚ) - k) = (d : ℚ) := by push_cast; ring
    rw [this, padicValRat.of_nat]
  rw [hrhs]
  simp

/-- Injectivity on residues mod `3^K`, valuation form. -/
theorem eq_of_padicValRat_centreF_sub_ge {α β : ℚ} {e j k K : ℕ} (he : 1 ≤ e)
    (hβ : padicValRat 3 β = -e) (hj : j < 3 ^ K) (hk : k < 3 ^ K)
    (hge : (K : ℤ) ≤ padicValRat 3 (centreF α β e j - centreF α β e k)) :
    j = k := by
  by_contra hjk
  rw [padicValRat_centreF_sub he hβ hjk] at hge
  have hdist : padicValRat 3 ((j : ℚ) - k) = multiplicity 3 (Nat.dist j k) := by
    rcases le_total k j with h | h
    · have : ((j : ℚ) - k) = ((j - k : ℕ) : ℚ) := by
        rw [Nat.cast_sub h]
      rw [this, padicValRat.of_nat, Nat.dist_eq_sub_of_le_right h]
    · have : ((j : ℚ) - k) = -((k - j : ℕ) : ℚ) := by
        rw [Nat.cast_sub h]; push_cast; ring
      rw [this, padicValRat.neg, padicValRat.of_nat, Nat.dist_eq_sub_of_le h]
  rw [hdist] at hge
  have hdvd : 3 ^ K ∣ Nat.dist j k :=
    dvd_trans (Nat.pow_dvd_pow 3 (by exact_mod_cast hge))
      (pow_multiplicity_dvd 3 (Nat.dist j k))
  have hpos : 0 < Nat.dist j k := Nat.pos_of_ne_zero (fun hd => hjk (Nat.eq_of_dist_eq_zero hd))
  have hle : 3 ^ K ≤ Nat.dist j k := Nat.le_of_dvd hpos hdvd
  have hlt : Nat.dist j k < 3 ^ K := by
    rcases le_total k j with h | h
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
    · rw [Nat.dist_eq_sub_of_le h]; omega
  omega

/-- Injectivity on residues mod `3^K`, equality form. -/
theorem eq_of_centreF_eq {α β : ℚ} {e j k K : ℕ} (he : 1 ≤ e)
    (hβ : padicValRat 3 β = -e) (hj : j < 3 ^ K) (hk : k < 3 ^ K)
    (h : centreF α β e j = centreF α β e k) : j = k := by
  by_contra hjk
  exact centreF_sub_ne_zero he hβ hjk (by rw [h, sub_self])

/-- `gamma (e+1) = (2^(2 * 3^e))⁻¹`; at `e = 155` this is the note's
`gamma = 2^-P`, `P = 2 * 3^155` (stated with symbolic `e` to avoid
kernel evaluation of the huge exponent). -/
theorem gamma_156_eq (e : ℕ) : gamma (e + 1) = ((2 : ℚ) ^ (2 * 3 ^ e))⁻¹ := by
  have h : ((4 ^ (3 ^ e) : ℕ) : ℚ) = (2 : ℚ) ^ (2 * 3 ^ e) := by
    push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
  simp only [gamma, Nat.add_sub_cancel, h]

/-- `v3(beta) = -156` for `beta = -2^(1-a0) / (3^156 * u)`, `v3(u) = 0`. -/
theorem padicValRat_beta {u : ℚ} {a0 : ℤ} (hu : u ≠ 0)
    (huv : padicValRat 3 u = 0) :
    padicValRat 3 (-(2 : ℚ) ^ (1 - a0) / (3 ^ 156 * u)) = -156 := by
  have h2 : padicValRat 3 (2 : ℚ) = 0 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    exact_mod_cast multiplicity_eq_zero_of_not_dvd (a := 3) (b := 2) (by norm_num)
  have h3 : padicValRat 3 ((3 : ℚ) ^ 156) = 156 := by
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.pow, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      padicValRat.self (by norm_num : 1 < 3)]
    norm_num
  rw [padicValRat.div (neg_ne_zero.mpr (zpow_ne_zero _ (by norm_num))) (mul_ne_zero (by positivity) hu),
    padicValRat.neg, padicValRat.zpow, h2,
    padicValRat.mul (by positivity) hu, h3, huv]
  norm_num

/-- Closed form: `alpha + beta * gamma^j` solves the centre equation
`D0 + 3^156 * u * F j = -2^(1 - a_j)`, `a_j = a0 + P * j`. -/
theorem closed_form {D0 u : ℚ} (hu : u ≠ 0) (a0 P : ℤ) (j : ℕ) :
    D0 + 3 ^ 156 * u * ((-D0 / (3 ^ 156 * u))
        + (-(2 : ℚ) ^ (1 - a0) / (3 ^ 156 * u)) * ((2 : ℚ) ^ (-P)) ^ j)
      = -(2 : ℚ) ^ (1 - (a0 + P * j)) := by
  have hexp : (2 : ℚ) ^ (1 - (a0 + P * (j : ℤ)))
      = (2 : ℚ) ^ (1 - a0) * ((2 : ℚ) ^ (-P)) ^ j := by
    rw [show (1 - (a0 + P * (j : ℤ))) = (1 - a0) + (-P) * (j : ℤ) by ring,
      zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
  rw [hexp]
  field_simp
  ring

/-- The centre-correction exponent: `(2a + 258) - 156 = (2a + 125) - 23`. -/
theorem correction_exponent (a : ℤ) : (2 * a + 258) - 156 = (2 * a + 125) - 23 := by
  ring

/-- Integer licence ball `U j = {h | h ≡ r j [ZMOD 3^(l j)]}`. -/
def ball (r : ℕ → ℤ) (l : ℕ → ℕ) (j : ℕ) : Set ℤ :=
  {h | h ≡ r j [ZMOD 3 ^ (l j)]}

/-- `s ≠ b` from the centre congruences mod `3^L`, `L ≥ 1`:
`r s ≡ r 0 + 1`, `r b ≡ r 0 + 2` cannot share an index. -/
theorem rep_ne {r : ℕ → ℤ} {L s b : ℕ} (hL : 1 ≤ L)
    (hs : r s ≡ r 0 + 1 [ZMOD 3 ^ L]) (hb : r b ≡ r 0 + 2 [ZMOD 3 ^ L]) :
    s ≠ b := by
  rintro rfl
  have h : r 0 + 1 ≡ r 0 + 2 [ZMOD 3 ^ L] := hs.symm.trans hb
  have h3 : r 0 + 1 ≡ r 0 + 2 [ZMOD 3] :=
    h.of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega : L ≠ 0))
  have : (3 : ℤ) ∣ 1 := by
    have hdvd := (Int.modEq_iff_dvd).mp h3
    convert hdvd using 1
    ring
  norm_num at this

/-- (RC) representative criterion: given the classification of balls
meeting `B` and the measure step `hmeasure` as explicit hypotheses,
some `h ∈ B` has both neighbours licensed and is itself unlicensed,
whether `s > b` or `s < b` (dangerous ball not covering). -/
theorem rc_violation {r : ℕ → ℤ} {l : ℕ → ℕ} {L P b s : ℕ}
    (hL : 1 ≤ L) (hP : 0 < P) (hl : ∀ j, l j = L + 2 * P * j)
    (hb : 1 ≤ b) (hsL : s < 3 ^ L) (hbL : b < 3 ^ L) (hsb : s ≠ b)
    (hrb : r b ≡ r 0 + 2 [ZMOD 3 ^ L])
    (hclass : ∀ j, 1 ≤ j →
      (∃ h, h ≡ r b - 1 [ZMOD 3 ^ (l b)] ∧ h ∈ ball r l j) → j ≡ s [MOD 3 ^ L])
    (hmeasure : ∃ h, h ≡ r b - 1 [ZMOD 3 ^ (l b)]
      ∧ (∀ j, l b < l j → h ∉ ball r l j)
      ∧ (s < b → h ∉ ball r l s)) :
    ∃ h, h - 1 ∈ ball r l 0 ∧ h + 1 ∈ ball r l b ∧ ∀ j, h ∉ ball r l j := by
  obtain ⟨h, hhB, hdeep, hdanger⟩ := hmeasure
  have hlb : L ≤ l b := by rw [hl b]; omega
  have hhL : h ≡ r 0 + 1 [ZMOD 3 ^ L] := by
    have h1 : h ≡ r b - 1 [ZMOD 3 ^ L] :=
      hhB.of_dvd (by exact_mod_cast pow_dvd_pow 3 hlb)
    have h2 : r b - 1 ≡ r 0 + 1 [ZMOD 3 ^ L] := by
      have := hrb.sub_right 1
      convert this using 1 <;> ring
    exact h1.trans h2
  refine ⟨h, ?_, ?_, ?_⟩
  · show h - 1 ≡ r 0 [ZMOD 3 ^ (l 0)]
    rw [hl 0]
    simp only [mul_zero, add_zero]
    have := hhL.sub_right 1
    convert this using 1 <;> ring
  · show h + 1 ≡ r b [ZMOD 3 ^ (l b)]
    have := hhB.add_right 1
    convert this using 1 <;> ring
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · -- `U 0` is disjoint from `B`: centres differ by `1 mod 3^L`.
      have h0 : h ≡ r 0 [ZMOD 3 ^ L] := by
        have := hj
        simp only [ball, Set.mem_setOf_eq, hl 0, mul_zero, add_zero] at this
        exact this
      have hcontra : r 0 ≡ r 0 + 1 [ZMOD 3 ^ L] := h0.symm.trans hhL
      have h3 : r 0 ≡ r 0 + 1 [ZMOD 3] :=
        hcontra.of_dvd (by exact_mod_cast dvd_pow_self 3 (by omega : L ≠ 0))
      have : (3 : ℤ) ∣ 1 := by
        have hdvd := (Int.modEq_iff_dvd).mp h3
        convert hdvd using 1
        ring
      norm_num at this
    · have hjs : j ≡ s [MOD 3 ^ L] := hclass j hjpos ⟨h, hhB, hj⟩
      have hmod : j % 3 ^ L = s := by
        have := hjs
        rw [Nat.ModEq, Nat.mod_eq_of_lt hsL] at this
        exact this
      have hjge : s ≤ j := by
        have hdecomp : j = 3 ^ L * (j / 3 ^ L) + j % 3 ^ L :=
          (Nat.div_add_mod j (3 ^ L)).symm
        omega
      rcases lt_trichotomy s b with hsb' | hsb' | hsb'
      · -- `s < b`: either `j = s` (dangerous ball) or `j ≥ s + 3^L > b`.
        by_cases hjs' : j = s
        · exact hdanger hsb' (hjs' ▸ hj)
        · have hjgt : b < j := by
            have hdecomp : j = 3 ^ L * (j / 3 ^ L) + s := by
              rw [← hmod]; exact (Nat.div_add_mod j (3 ^ L)).symm
            have hq : 1 ≤ j / 3 ^ L := by
              rcases Nat.eq_zero_or_pos (j / 3 ^ L) with hq | hq
              · rw [hq] at hdecomp
                simp at hdecomp
                exact absurd hdecomp hjs'
              · exact hq
            have h3L : 3 ^ L ≤ 3 ^ L * (j / 3 ^ L) :=
              Nat.le_mul_of_pos_right _ hq
            omega
          exact hdeep j (by rw [hl b, hl j]; nlinarith [hP, hjgt]) hj
      · exact hsb hsb'
      · -- `s > b`: every intersecting `j ≥ s > b` is strictly deeper.
        have hjgt : b < j := by omega
        exact hdeep j (by rw [hl b, hl j]; nlinarith [hP, hjgt]) hj

#print axioms multiplicity_four_pow_sub_one
#print axioms padicValRat_gamma
#print axioms centreF_sub_ne_zero
#print axioms padicValRat_gamma_pow_sub_one
#print axioms padicValRat_centreF_sub
#print axioms eq_of_padicValRat_centreF_sub_ge
#print axioms eq_of_centreF_eq
#print axioms gamma_156_eq
#print axioms padicValRat_beta
#print axioms closed_form
#print axioms rep_ne
#print axioms rc_violation

end LicenceCentreClosedForm
