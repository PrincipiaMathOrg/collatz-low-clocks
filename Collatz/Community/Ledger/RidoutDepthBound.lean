import Collatz.Community.Ledger.AbcDepthBound

/-!
# Ridout ⇒ DB′: the 2-adic depth bound for `3^J r - s`, with Ridout's theorem in place of abc

**Role.** This file supplies the *depth input* of the upper-arm equidistribution argument
(findings n-da854fcc76), toward `noDivergentOrbit`. It proves `DBPrime` (from
`Collatz/Community/Ledger/AbcDepthBound.lean`), the hypothesis consumed by
`AbcWhiteChain.white_tendsto`, from **Ridout's theorem** instead of abc. Ridout's theorem is a
theorem (formally proved upstream, see below), so this removes the abc hypothesis from the chain,
modulo porting that proof.

**Ridout is a hypothesis here, never assumed.** `RidoutStatement` is the type of
`Rat.finite_setOf_ridout`, copied verbatim (same binders, Mathlib names only). Every theorem that
uses it takes `hR : RidoutStatement` as an explicit argument. A port of the upstream proof
discharges it by `exact Rat.finite_setOf_ridout`.

**Derivation (ξ = 1).** Put `x = 3^J r`, `β = (x - s)/x = 1 - s/x`, and apply Ridout with
`ξ = 1`, `S₁ = {2}`, `S₂ = {3}`, `ε = 1/(n+2)`. In lowest terms `x - s = g·β.num`, `x = g·β.den`
with `g ∣ x` odd. Then `|1 - β| = |s|/|x|`, `‖β.num‖₂ ≤ 2^(-e)`, `‖β.den‖₃ ≤ |g|/3^J`, and
`|g| · H(β) ≤ |x| + |s|`. Outside Ridout's finite exceptional set this gives
`2^(e(n+2)) ≤ (4|r||s|)^(n+2) (3^J|r| + |s|)` when `|s| ≤ |x|`; the case `|x| < |s|` is trivial.
The exceptional set is a finite set of rationals, independent of `s`; on it `2^e ∣ β.num`, so
`2^e ≤ M := max |β.num|`, and `K = M + 1` works. Hence `DBPrimeAt n K` with `K` uniform in `s`.
-/

set_option autoImplicit false

namespace Collatz.AbcChain

/-! ## §0. Ridout's theorem, verbatim. -/

/-- **Ridout's theorem** (Ridout 1958), stated as a `Prop`. This is verbatim the type of
`Rat.finite_setOf_ridout` (`DiophantineApproximation/Ridout.lean:200`) in
<https://github.com/rwst/Subspace-Theorems>, commit `e345643c`, licensed Apache-2.0, where it is
fully proved (certified against `ChallengeFlat.lean`). For a real algebraic `ξ`, finite sets
`S₁, S₂` of primes and `ε > 0`, only finitely many `β = p/q ∈ ℚ` in lowest terms satisfy
`|ξ - p/q| · ∏_{l ∈ S₁} |p|_l · ∏_{l ∈ S₂} |q|_l ≤ max(|p|, q)^(-2-ε)`.
A port of that repository discharges it by `exact Rat.finite_setOf_ridout`. -/
def RidoutStatement : Prop :=
  ∀ {ξ : ℝ} (halg : IsAlgebraic ℚ ξ) (S₁ S₂ : Finset Nat.Primes)
    {ε : ℝ} (hε : 0 < ε),
    {β : ℚ | |ξ - (β : ℝ)| * (∏ l ∈ S₁, ((padicNorm (l : ℕ) β.num : ℚ) : ℝ))
        * ∏ l ∈ S₂, ((padicNorm (l : ℕ) β.den : ℚ) : ℝ)
      ≤ (max β.num.natAbs β.den : ℝ) ^ (-2 - ε)}.Finite

/-! ## §1. The real-variable core of the generic case. -/

/-- Generic case, real form. With `t = 2^e`, `u = 3^J`, `a = |r|`, `b = |s| ≤ u a`, `G = |g|`, the
Ridout height `H` with `G H ≤ u a + b`, and the Ridout product `P ≤ (b/(u a)) · t⁻¹ · (G/u)`: if
`H^(-2-1/(n+2)) < P` then `t^(n+2) ≤ (4ab)^(n+2) (ua + b)`. -/
theorem ridout_core_real (n : ℕ) (t u a b G H P : ℝ) (ht : 0 < t) (hu : 0 < u) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hG : 1 ≤ G) (hH : 1 ≤ H) (hbX : b ≤ u * a) (hHG : G * H ≤ u * a + b)
    (hP0 : 0 ≤ P) (hPle : P ≤ b / (u * a) * (1 / t) * (G / u))
    (hlt : H ^ ((-2 : ℝ) - 1 / ((n : ℝ) + 2)) < P) :
    t ^ (n + 2) ≤ (4 * a * b) ^ (n + 2) * (u * a + b) := by
  have hH0 : 0 ≤ H := by linarith
  have h1 : (H ^ ((-2 : ℝ) - 1 / ((n : ℝ) + 2))) ^ (n + 2) = (H ^ (2 * n + 5))⁻¹ := by
    rw [← Real.rpow_mul_natCast hH0]
    have : ((-2 : ℝ) - 1 / ((n : ℝ) + 2)) * ((n + 2 : ℕ) : ℝ) = -((2 * n + 5 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, Real.rpow_neg hH0, Real.rpow_natCast]
  have h2 : (H ^ (2 * n + 5))⁻¹ < P ^ (n + 2) := by
    rw [← h1]; exact pow_lt_pow_left₀ hlt (by positivity) (by omega)
  set D := u * a + b with hD
  have hX : 0 < u * a := by positivity
  have hD2 : D ≤ 2 * (u * a) := by linarith
  have hHD : H ≤ D := le_trans (le_mul_of_one_le_left hH0 hG) hHG
  set Q := u * a * u with hQ
  have hQ0 : 0 < Q := by positivity
  have hP' : P ^ (n + 2) ≤ (b * G / (Q * t)) ^ (n + 2) := by
    apply pow_le_pow_left₀ hP0
    calc P ≤ b / (u * a) * (1 / t) * (G / u) := hPle
      _ = b * G / (Q * t) := by rw [hQ]; field_simp
  have hHpos : 0 < H ^ (2 * n + 5) := by positivity
  have h3 : 1 < (b * G / (Q * t)) ^ (n + 2) * H ^ (2 * n + 5) := by
    have := lt_of_lt_of_le h2 hP'
    rw [inv_lt_iff_one_lt_mul₀ hHpos] at this
    linarith [mul_comm (H ^ (2 * n + 5)) ((b * G / (Q * t)) ^ (n + 2))]
  have h4 : (Q * t) ^ (n + 2) < (b * G) ^ (n + 2) * H ^ (2 * n + 5) := by
    rw [div_pow] at h3
    have hqt : 0 < (Q * t) ^ (n + 2) := by positivity
    rw [div_mul_eq_mul_div, one_lt_div hqt] at h3
    exact h3
  have h5 : (b * G) ^ (n + 2) * H ^ (2 * n + 5) ≤ b ^ (n + 2) * (Q * (4 * a)) ^ (n + 2) * D := by
    have e1 : (b * G) ^ (n + 2) * H ^ (2 * n + 5) = b ^ (n + 2) * ((G * H) ^ (n + 2) * H ^ (n + 3)) := by
      rw [show 2 * n + 5 = (n + 2) + (n + 3) by ring, pow_add]; ring
    have hDpos : 0 < D := by linarith
    have hGH : (G * H) ^ (n + 2) * H ^ (n + 3) ≤ D ^ (n + 2) * D ^ (n + 3) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hHG _) (pow_le_pow_left₀ hH0 hHD _)
        (by positivity) (by positivity)
    have hD4 : D ^ (n + 2) * D ^ (n + 3) ≤ (Q * (4 * a)) ^ (n + 2) * D := by
      have : D ^ (n + 2) * D ^ (n + 3) = (D * D) ^ (n + 2) * D := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_right _ hDpos.le
      apply pow_le_pow_left₀ (by positivity)
      have : Q * (4 * a) = (2 * (u * a)) * (2 * (u * a)) := by rw [hQ]; ring
      rw [this]; exact mul_le_mul hD2 hD2 hDpos.le (by positivity)
    rw [e1]
    calc b ^ (n + 2) * ((G * H) ^ (n + 2) * H ^ (n + 3))
        ≤ b ^ (n + 2) * ((Q * (4 * a)) ^ (n + 2) * D) :=
          mul_le_mul_of_nonneg_left (le_trans hGH hD4) (by positivity)
      _ = _ := by ring
  have h6 : Q ^ (n + 2) * t ^ (n + 2) < Q ^ (n + 2) * ((4 * a * b) ^ (n + 2) * D) := by
    calc Q ^ (n + 2) * t ^ (n + 2) = (Q * t) ^ (n + 2) := by ring
      _ < _ := lt_of_lt_of_le h4 h5
      _ = _ := by ring
  exact le_of_lt (lt_of_mul_lt_mul_left h6 (by positivity))

/-! ## §2. Integer bookkeeping. -/

/-- `1 ≤ |g| · ‖g‖_p` for a nonzero integer `g`. -/
theorem one_le_abs_mul_padicNorm (p : ℕ) [Fact p.Prime] (g : ℤ) (hg : g ≠ 0) :
    (1 : ℚ) ≤ |(g : ℚ)| * padicNorm p g := by
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz : padicNorm p (g : ℚ) = (p : ℚ) ^ (-(padicValInt p g : ℤ)) := by
    have h : padicNorm p (g : ℚ) = (p : ℚ) ^ (-padicValRat p (g : ℚ)) := by
      first
        | exact padicNorm.eq_zpow_of_ne_zero hg'
        | exact padicNorm.eq_zpow_of_nonzero hg'
    rw [h, padicValRat.of_int]
  have hdvd : ((p : ℤ) ^ padicValInt p g) ∣ g := padicValInt_dvd g
  have hle : ((p : ℤ) ^ padicValInt p g) ≤ |g| :=
    Int.le_of_dvd (abs_pos.mpr hg) ((dvd_abs _ _).mpr hdvd)
  have hle' : (p : ℚ) ^ padicValInt p g ≤ |(g : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast hle
  rw [hz, zpow_neg, zpow_natCast]
  have hpos : (0 : ℚ) < (p : ℚ) ^ padicValInt p g := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, one_mul]
  exact hle'

/-- The final shape: either bound below gives DB′ at constant `K ≥ 1`. -/
theorem dbPrime_finish (n K e : ℕ) (a b D : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hK : 1 ≤ K)
    (h : (2 : ℤ) ^ (e * (n + 2)) ≤ (K : ℤ) ^ (n + 1) * D ∨
      (2 : ℤ) ^ (e * (n + 2)) ≤ (6 * a * b) ^ (n + 2) * D) :
    (2 : ℤ) ^ (e * (n + 2)) ≤ (K : ℤ) ^ (n + 1) * b ^ (n + 1) * (6 * a * b) ^ (n + 2) * D := by
  have hK1 : (1 : ℤ) ≤ (K : ℤ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hK)
  have hb1 : (1 : ℤ) ≤ b ^ (n + 1) := one_le_pow₀ hb
  have hab : (1 : ℤ) ≤ 6 * a * b := by nlinarith
  have hab1 : (1 : ℤ) ≤ (6 * a * b) ^ (n + 2) := one_le_pow₀ hab
  rcases h with h | h
  · refine le_trans h ?_
    calc (K : ℤ) ^ (n + 1) * D = (K : ℤ) ^ (n + 1) * 1 * 1 * D := by ring
      _ ≤ (K : ℤ) ^ (n + 1) * b ^ (n + 1) * (6 * a * b) ^ (n + 2) * D := by
        gcongr
  · refine le_trans h ?_
    calc (6 * a * b) ^ (n + 2) * D = 1 * 1 * (6 * a * b) ^ (n + 2) * D := by ring
      _ ≤ (K : ℤ) ^ (n + 1) * b ^ (n + 1) * (6 * a * b) ^ (n + 2) * D := by
        gcongr

/-! ## §3. Ridout ⇒ DB′. -/

/-- **Ridout ⇒ DB′ at index `n`.** Apply `RidoutStatement` with `ξ = 1`, `S₁ = {2}`, `S₂ = {3}`,
`ε = 1/(n+2)` to `β = (3^J r - s)/(3^J r) = 1 - s/(3^J r)`. The exceptional set is a finite set of
rationals, independent of `s`; on it `2^e ∣ β.num` bounds `2^e`, and `K` is one more than the
largest `|β.num|` there. -/
theorem dbPrimeAt_of_ridout (hR : RidoutStatement) (n : ℕ) : ∃ K : ℕ, DBPrimeAt n K := by
  classical
  set ε : ℝ := 1 / ((n : ℝ) + 2) with hεdef
  have hε : 0 < ε := by positivity
  set S₁ : Finset Nat.Primes := {⟨2, Nat.prime_two⟩}
  set S₂ : Finset Nat.Primes := {⟨3, Nat.prime_three⟩}
  set E : Set ℚ := {β : ℚ | |(1 : ℝ) - (β : ℝ)| * (∏ l ∈ S₁, ((padicNorm (l : ℕ) β.num : ℚ) : ℝ))
        * ∏ l ∈ S₂, ((padicNorm (l : ℕ) β.den : ℚ) : ℝ)
      ≤ (max β.num.natAbs β.den : ℝ) ^ (-2 - ε)} with hEdef
  have hE : E.Finite := hR isAlgebraic_one S₁ S₂ hε
  set M : ℕ := hE.toFinset.sup (fun β => β.num.natAbs)
  refine ⟨M + 1, ?_⟩
  intro J e r s hr hs hne hdvd
  -- basic data
  set x : ℤ := 3 ^ J * r with hxdef
  have hxodd : Odd x := (Odd.pow (by decide : Odd (3 : ℤ))).mul hr
  have hx0 : x ≠ 0 := by rintro h; rw [h] at hxodd; exact (by decide : ¬ Odd (0 : ℤ)) hxodd
  have hr1 : 1 ≤ |r| := Int.one_le_abs (by rintro rfl; simp at hr)
  have hs1 : 1 ≤ |s| := Int.one_le_abs (by rintro rfl; simp at hs)
  have hxabs : |x| = 3 ^ J * |r| := by
    rw [hxdef, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ J)]
  have hxs0 : x - s ≠ 0 := sub_ne_zero.mpr hne
  have h2e_le : (2 : ℤ) ^ e ≤ 3 ^ J * |r| + |s| := by
    calc (2 : ℤ) ^ e ≤ |x - s| := Int.le_of_dvd (abs_pos.mpr hxs0) ((dvd_abs _ _).mpr hdvd)
      _ ≤ |x| + |s| := abs_sub _ _
      _ = 3 ^ J * |r| + |s| := by rw [hxabs]
  have hD1 : (1 : ℤ) ≤ 3 ^ J * |r| + |s| := by
    have : (0 : ℤ) ≤ 3 ^ J * |r| := by positivity
    linarith
  have hK1 : 1 ≤ M + 1 := by omega
  apply dbPrime_finish n (M + 1) e |r| |s| _ hr1 hs1 hD1 hK1
  have hpow : (2 : ℤ) ^ (e * (n + 2)) = ((2 : ℤ) ^ e) ^ (n + 2) := by rw [pow_mul]
  -- Case A: `|x| < |s|`, no Ridout needed.
  by_cases hA : |x| < |s|
  · right
    rw [hpow]
    have h2s : (2 : ℤ) ^ e ≤ 6 * |r| * |s| := by
      have : (2 : ℤ) ^ e ≤ 2 * |s| := by rw [← hxabs] at h2e_le; linarith
      nlinarith
    calc ((2 : ℤ) ^ e) ^ (n + 2) ≤ (6 * |r| * |s|) ^ (n + 2) :=
          pow_le_pow_left₀ (by positivity) h2s _
      _ = (6 * |r| * |s|) ^ (n + 2) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD1 (by positivity)
  replace hA := not_lt.mp hA
  -- the rational point `β = (x - s)/x` and its lowest-terms data
  set β : ℚ := ((x - s : ℤ) : ℚ) / ((x : ℤ) : ℚ) with hβdef
  obtain ⟨g, hgN, hgD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (x - s) hx0
  rw [← hβdef] at hgN hgD
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgD; exact hx0 hgD
  have hgodd : Odd g := by
    rcases Int.even_or_odd g with hev | hod
    · exfalso
      have : Even x := by rw [hgD]; exact hev.mul_right _
      exact (Int.not_even_iff_odd.mpr hxodd) this
    · exact hod
  have h2num : (2 : ℤ) ^ e ∣ β.num := by
    have hcop : IsCoprime ((2 : ℤ) ^ e) g := by
      apply IsCoprime.pow_left
      rw [Prime.coprime_iff_not_dvd Int.prime_two]
      exact Int.not_even_iff_odd.mpr hgodd ∘ (even_iff_two_dvd.mpr)
    exact hcop.dvd_of_dvd_mul_left (hgN ▸ hdvd)
  -- Case B: `β` is a Ridout exception: then `2^e ≤ |β.num| ≤ M`.
  by_cases hB : β ∈ E
  · left
    have hnum0 : β.num ≠ 0 := by
      rintro h; rw [h, mul_zero] at hgN; exact hxs0 hgN
    have hle1 : (2 : ℤ) ^ e ≤ (β.num.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact Int.le_of_dvd (abs_pos.mpr hnum0) ((dvd_abs _ _).mpr h2num)
    have hle2 : β.num.natAbs ≤ M := Finset.le_sup (f := fun β : ℚ => β.num.natAbs)
      (hE.mem_toFinset.mpr hB)
    have hle : (2 : ℤ) ^ e ≤ ((M + 1 : ℕ) : ℤ) := by
      refine le_trans hle1 ?_; exact_mod_cast Nat.le_succ_of_le hle2
    calc (2 : ℤ) ^ (e * (n + 2)) = ((2 : ℤ) ^ e) ^ (n + 1) * 2 ^ e := by
          rw [← pow_mul, ← pow_add, show e * (n + 1) + e = e * (n + 2) by ring]
      _ ≤ ((M + 1 : ℕ) : ℤ) ^ (n + 1) * (3 ^ J * |r| + |s|) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hle _) h2e_le (by positivity)
            (by positivity)
  -- Case C: generic. Ridout's inequality fails at `β`; unwind it.
  right
  have hnot : ¬ (|(1 : ℝ) - (β : ℝ)| * ((padicNorm 2 β.num : ℚ) : ℝ)
      * ((padicNorm 3 β.den : ℚ) : ℝ) ≤ (max β.num.natAbs β.den : ℝ) ^ (-2 - ε)) := by
    intro h; apply hB
    have e1 : (∏ l ∈ S₁, ((padicNorm (l : ℕ) β.num : ℚ) : ℝ)) = ((padicNorm 2 β.num : ℚ) : ℝ) :=
      Finset.prod_singleton _ _
    have e2 : (∏ l ∈ S₂, ((padicNorm (l : ℕ) β.den : ℚ) : ℝ)) = ((padicNorm 3 β.den : ℚ) : ℝ) :=
      Finset.prod_singleton _ _
    show |(1 : ℝ) - (β : ℝ)| * (∏ l ∈ S₁, ((padicNorm (l : ℕ) β.num : ℚ) : ℝ))
        * ∏ l ∈ S₂, ((padicNorm (l : ℕ) β.den : ℚ) : ℝ) ≤ (max β.num.natAbs β.den : ℝ) ^ (-2 - ε)
    rw [e1, e2]; exact h
  replace hnot := not_le.mp hnot
  -- real data
  set t : ℝ := 2 ^ e
  set u : ℝ := 3 ^ J
  set a : ℝ := |(r : ℝ)|
  set b : ℝ := |(s : ℝ)|
  set G : ℝ := |(g : ℝ)|
  set H : ℝ := (max β.num.natAbs β.den : ℝ)
  set P : ℝ := |(1 : ℝ) - (β : ℝ)| * ((padicNorm 2 β.num : ℚ) : ℝ) * ((padicNorm 3 β.den : ℚ) : ℝ)
  have hxR : (x : ℝ) = u * (r : ℝ) := by simp [hxdef, u]
  have hXR : |(x : ℝ)| = u * a := by rw [hxR, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < u)]
  have ha1 : 1 ≤ a := by simp only [a]; rw [← Int.cast_abs]; exact_mod_cast hr1
  have hb1 : 1 ≤ b := by simp only [b]; rw [← Int.cast_abs]; exact_mod_cast hs1
  have hG1 : 1 ≤ G := by
    simp only [G]; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hg0
  have hbX : b ≤ u * a := by
    rw [← hXR]; simp only [b]; rw [← Int.cast_abs, ← Int.cast_abs]; exact_mod_cast hA
  -- height
  have hden1 : (1 : ℝ) ≤ (β.den : ℝ) := by exact_mod_cast β.den_pos
  have hH1 : 1 ≤ H := le_trans hden1 (le_max_right _ _)
  have hGH : G * H ≤ u * a + b := by
    simp only [H, G]
    rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
    apply max_le
    · have : |(g : ℝ)| * (β.num.natAbs : ℝ) = |((x - s : ℤ) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← abs_mul, hgN]; push_cast; ring_nf
      rw [this]; push_cast
      calc |(x : ℝ) - s| ≤ |(x : ℝ)| + |(s : ℝ)| := abs_sub _ _
        _ = u * a + b := by rw [hXR]
    · have : |(g : ℝ)| * (β.den : ℝ) = |(x : ℝ)| := by
        rw [hgD]; push_cast; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β.den)]
      rw [this, hXR]; linarith
  -- the three local factors
  have hβR : (β : ℝ) = ((x : ℝ) - s) / x := by simp [hβdef]
  have hx0R : (x : ℝ) ≠ 0 := by exact_mod_cast hx0
  have hreal : |(1 : ℝ) - (β : ℝ)| = b / (u * a) := by
    rw [hβR, ← hXR]
    have : (1 : ℝ) - ((x : ℝ) - s) / x = s / x := by field_simp; ring
    rw [this, abs_div]
  have h2 : ((padicNorm 2 β.num : ℚ) : ℝ) ≤ 1 / t := by
    have h := (padicNorm.dvd_iff_norm_le (p := 2) (n := e) (z := β.num)).mp (by exact_mod_cast h2num)
    have h' : ((padicNorm 2 β.num : ℚ) : ℝ) ≤ (((2 : ℕ) : ℚ) ^ (-(e : ℤ)) : ℚ) := by exact_mod_cast h
    simpa [t, zpow_neg, zpow_natCast] using h'
  have h3 : ((padicNorm 3 β.den : ℚ) : ℝ) ≤ G / u := by
    have hx3 : ((3 ^ J : ℕ) : ℤ) ∣ x := by push_cast; exact ⟨r, rfl⟩
    have h := (padicNorm.dvd_iff_norm_le (p := 3) (n := J) (z := x)).mp hx3
    have hmul : padicNorm 3 (x : ℚ) = padicNorm 3 (g : ℚ) * padicNorm 3 (β.den : ℚ) := by
      rw [← padicNorm.mul]; congr 1; rw [hgD]; push_cast; ring
    have hlow := one_le_abs_mul_padicNorm 3 g hg0
    have hq : padicNorm 3 (β.den : ℚ) ≤ |(g : ℚ)| * ((3 : ℚ) ^ J)⁻¹ := by
      have hn0 : 0 ≤ padicNorm 3 (β.den : ℚ) := padicNorm.nonneg _
      calc padicNorm 3 (β.den : ℚ) ≤ (|(g : ℚ)| * padicNorm 3 (g : ℚ)) * padicNorm 3 (β.den : ℚ) :=
            le_mul_of_one_le_left hn0 hlow
        _ = |(g : ℚ)| * padicNorm 3 (x : ℚ) := by rw [hmul]; ring
        _ ≤ |(g : ℚ)| * ((3 : ℚ) ^ J)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            simpa [zpow_neg, zpow_natCast] using h
    have hq' : ((padicNorm 3 β.den : ℚ) : ℝ) ≤ ((|(g : ℚ)| * ((3 : ℚ) ^ J)⁻¹ : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa [G, u, div_eq_mul_inv] using hq'
  have hP0 : 0 ≤ P := by
    have : (0 : ℝ) ≤ ((padicNorm 2 β.num : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have : (0 : ℝ) ≤ ((padicNorm 3 β.den : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    positivity
  have hPle : P ≤ b / (u * a) * (1 / t) * (G / u) := by
    simp only [P]; rw [hreal]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
      (by exact_mod_cast padicNorm.nonneg _) (by positivity)
  have hlt : H ^ ((-2 : ℝ) - 1 / ((n : ℝ) + 2)) < P := hnot
  have hcore := ridout_core_real n t u a b G H P (by positivity) (by positivity) ha1 hb1 hG1 hH1
    hbX hGH hP0 hPle hlt
  have hcoreZ : ((2 : ℤ) ^ e) ^ (n + 2) ≤ (4 * |r| * |s|) ^ (n + 2) * (3 ^ J * |r| + |s|) := by
    have : (((2 : ℤ) ^ e) ^ (n + 2) : ℝ) ≤
        (((4 * |r| * |s|) ^ (n + 2) * (3 ^ J * |r| + |s|) : ℤ) : ℝ) := by
      push_cast; exact hcore
    exact_mod_cast this
  rw [hpow]
  refine le_trans hcoreZ (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (by positivity)) _

/-- **Ridout ⇒ DB′.** Ridout's theorem (as the hypothesis `RidoutStatement`) implies `DBPrime`. -/
theorem dbPrime_of_ridout (hR : RidoutStatement) : DBPrime :=
  fun n => dbPrimeAt_of_ridout hR n

end Collatz.AbcChain
