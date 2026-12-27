import Mathlib

namespace AcdeBeatsPartners

/-- Block `A^a`: letter `A x = (x - 2) / 2`, applied `a` times. -/
def blockA (a : ℕ) (x : ℚ) : ℚ := (1 / 2 : ℚ) ^ a * x - 2 * (1 - (1 / 2 : ℚ) ^ a)

/-- Block `C^n`: letter `C x = (x + c) / 2`, applied `n` times. -/
def blockC (c : ℚ) (n : ℕ) (x : ℚ) : ℚ :=
  (1 / 2 : ℚ) ^ n * x + c * (1 - (1 / 2 : ℚ) ^ n)

/-- Block `D^d`: letter `D x = (3x + c) / 2`, applied `d` times. -/
def blockD (c : ℚ) (d : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ d * x + c * ((3 / 2 : ℚ) ^ d - 1)

/-- Block `E^s`: letter `E x = (3x - 2) / 2`, applied `s` times. -/
def blockE (s : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ s * x - 2 * ((3 / 2 : ℚ) ^ s - 1)

/-- Candidate `ACDE(s) = A^2 C^(s+δ) D^d E^s` from `0`. -/
def runTarget (c : ℚ) (s d δ : ℕ) : ℚ :=
  blockE s (blockD c d (blockC c (s + δ) (blockA 2 0)))

/-- Partner `CDEA(σ)`, counts `E=σ, A=s+2-σ, D=s+d-σ, C=σ+δ`. -/
def runCDEA (c : ℚ) (s d δ σ : ℕ) : ℚ :=
  blockA (s + 2 - σ) (blockE σ (blockD c (s + d - σ) (blockC c (σ + δ) 0)))

/-- Partner `DEAC(σ)` with the same counts. -/
def runDEAC (c : ℚ) (s d δ σ : ℕ) : ℚ :=
  blockC c (σ + δ) (blockA (s + 2 - σ) (blockE σ (blockD c (s + d - σ) 0)))

/-- Partner `EACD(σ)` with the same counts. -/
def runEACD (c : ℚ) (s d δ σ : ℕ) : ℚ :=
  blockD c (s + d - σ) (blockC c (σ + δ) (blockA (s + 2 - σ) (blockE σ 0)))

/-- Exponent relations used in all three gap formulas. -/
theorem pow_rels {s d δ σ : ℕ} (hσ : σ ≤ s + 2) (hd : 2 ≤ d) :
    (1 / 2 : ℚ) ^ (s + 2 - σ) = ((1 / 2 : ℚ) ^ (s + δ) / (1 / 2 : ℚ) ^ (σ + δ)) / 4 ∧
    (3 / 2 : ℚ) ^ (s + d - σ) =
      ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) / (3 / 2 : ℚ) ^ σ := by
  constructor
  · have h1 : (1 / 2 : ℚ) ^ (σ + δ) * (1 / 2 : ℚ) ^ (s + 2 - σ)
        = (1 / 2 : ℚ) ^ (s + δ) / 4 := by
      rw [← pow_add, show σ + δ + (s + 2 - σ) = (s + δ) + 2 from by omega,
        pow_add]
      norm_num; ring
    rw [div_div, eq_div_iff (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ (σ + δ) * 4).ne']
    linarith [h1]
  · have h1 : (3 / 2 : ℚ) ^ σ * (3 / 2 : ℚ) ^ (s + d - σ) =
        (3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s := by
      rw [← pow_add, show σ + (s + d - σ) = s + d from by omega, pow_add]
      ring
    have h2 : (0 : ℚ) < (3 / 2 : ℚ) ^ σ := by positivity
    field_simp
    linarith [h1]

/-- Exact affine gap formula for `CDEA(σ)` minus the candidate. -/
theorem gap_cdea (c : ℚ) {s d δ σ : ℕ} (hσ : σ ≤ s + 2) (hd : 2 ≤ d) :
    runCDEA c s d δ σ - runTarget c s d δ =
      (2 * (3 / 2 : ℚ) ^ s - 4
        + 3 / 2 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        + ((1 / 2 : ℚ) ^ (s + δ) / (1 / 2 : ℚ) ^ (σ + δ)) * (1 - (3 / 2 : ℚ) ^ σ / 2))
      + ((3 / 2 : ℚ) ^ s - 2 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s)
        + 3 / 4 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        + ((1 / 2 : ℚ) ^ (s + δ) / (1 / 2 : ℚ) ^ (σ + δ))
          * (((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) / 2 - (3 / 2 : ℚ) ^ σ / 4)) * c := by
  obtain ⟨eA, eD⟩ := pow_rels hσ hd
  unfold runCDEA runTarget blockA blockC blockD blockE
  rw [eA, eD]
  field_simp
  ring

/-- Exact affine gap formula for `DEAC(σ)` minus the candidate. -/
theorem gap_deac (c : ℚ) {s d δ σ : ℕ} (hσ : σ ≤ s + 2) (hd : 2 ≤ d) :
    runDEAC c s d δ σ - runTarget c s d δ =
      (2 * (3 / 2 : ℚ) ^ s - 2
        + 3 / 2 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        + (1 / 2 : ℚ) ^ (s + δ) - 2 * (1 / 2 : ℚ) ^ (σ + δ)
        - (3 / 2 : ℚ) ^ σ * (1 / 2 : ℚ) ^ (s + δ) / 2)
      + ((3 / 2 : ℚ) ^ s + 1 - 2 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s)
        + 5 / 4 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        - (1 / 2 : ℚ) ^ (σ + δ)
        - (3 / 2 : ℚ) ^ σ * (1 / 2 : ℚ) ^ (s + δ) / 4) * c := by
  obtain ⟨eA, eD⟩ := pow_rels hσ hd
  unfold runDEAC runTarget blockA blockC blockD blockE
  rw [eA, eD]
  field_simp
  ring

/-- Exact affine gap formula for `EACD(σ)` minus the candidate. -/
theorem gap_eacd (c : ℚ) {s d δ σ : ℕ} (hσ : σ ≤ s + 2) (hd : 2 ≤ d) :
    runEACD c s d δ σ - runTarget c s d δ =
      (2 * (3 / 2 : ℚ) ^ s - 2
        + ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        + (((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) / (3 / 2 : ℚ) ^ σ)
          * ((1 / 2 : ℚ) ^ (s + δ) - 2 * (1 / 2 : ℚ) ^ (σ + δ)))
      + ((3 / 2 : ℚ) ^ s - 1 - 2 * ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s)
        + ((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ (s + δ)
        + (((3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s) / (3 / 2 : ℚ) ^ σ)
          * (2 - (1 / 2 : ℚ) ^ (σ + δ))) * c := by
  obtain ⟨eA, eD⟩ := pow_rels hσ hd
  unfold runEACD runTarget blockA blockC blockD blockE
  rw [eA, eD]
  field_simp
  ring

set_option maxHeartbeats 3200000 in
/-- Under (H), the candidate `A^2 C^(s+δ) D^d E^s` strictly beats every
`CDEA(σ)`, `DEAC(σ)` and `EACD(σ)` partner, `σ ≤ s + 2`, for
`6/(3/2)^d + 5·2^{-(s+δ)} ≤ c < 2`. -/
theorem acde_beats_partners {c : ℚ} {s d δ σ : ℕ}
    (hs : 4 ≤ s) (hd : 2 ≤ d) (hσ : σ ≤ s + 2)
    (hUδ : 4 * (2 : ℚ) ^ δ ≤ (3 / 2 : ℚ) ^ d)
    (hUt : (3 / 2 : ℚ) ^ d * (1 / 2 : ℚ) ^ (s + δ) < 5 / 3)
    (hc_lo : 6 / (3 / 2 : ℚ) ^ d + 5 * (1 / 2 : ℚ) ^ (s + δ) ≤ c)
    (hc_hi : c < 2) :
    runCDEA c s d δ σ < runTarget c s d δ ∧
    runDEAC c s d δ σ < runTarget c s d δ ∧
    runEACD c s d δ σ < runTarget c s d δ := by
  set U : ℚ := (3 / 2 : ℚ) ^ d with hUdef
  set V : ℚ := (3 / 2 : ℚ) ^ s with hVdef
  set M : ℚ := U * V with hMdef
  set P : ℚ := (3 / 2 : ℚ) ^ σ with hPdef
  set t : ℚ := (1 / 2 : ℚ) ^ (s + δ) with htdef
  set τ : ℚ := (1 / 2 : ℚ) ^ (σ + δ) with hτdef
  set h : ℚ := t / τ with hhdef
  set Q : ℚ := M / P with hQdef
  have hUpos : 0 < U := by positivity
  have hVpos : 0 < V := by positivity
  have hMpos : 0 < M := by positivity
  have hPpos : 0 < P := by positivity
  have htpos : 0 < t := by positivity
  have hτpos : 0 < τ := by positivity
  have hhpos : 0 < h := by positivity
  have hQpos : 0 < Q := by positivity
  have hU4 : 4 ≤ U := by
    have h2δ : (1 : ℚ) ≤ (2 : ℚ) ^ δ := one_le_pow₀ (by norm_num)
    linarith
  have hVge : 81 / 16 ≤ V := by
    rw [hVdef]
    calc (81 / 16 : ℚ) = (3 / 2 : ℚ) ^ 4 := by norm_num
      _ ≤ (3 / 2 : ℚ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have htle : t ≤ 1 / 16 := by
    rw [htdef]
    calc (1 / 2 : ℚ) ^ (s + δ) ≤ (1 / 2 : ℚ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hτle : τ ≤ 1 := by
    rw [hτdef]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hPge : 1 ≤ P := by
    rw [hPdef]; exact one_le_pow₀ (by norm_num)
  have hPle : P ≤ 9 / 4 * V := by
    rw [hPdef, hVdef]
    have : (3 / 2 : ℚ) ^ σ ≤ (3 / 2 : ℚ) ^ (s + 2) :=
      pow_le_pow_right₀ (by norm_num) hσ
    calc (3 / 2 : ℚ) ^ σ ≤ (3 / 2 : ℚ) ^ (s + 2) := this
      _ = 9 / 4 * (3 / 2 : ℚ) ^ s := by rw [pow_add]; norm_num; ring
  have hw : U * t < 5 / 3 := hUt
  have hMt : M * t < 5 / 3 * V := by
    have : M * t = V * (U * t) := by rw [hMdef]; ring
    rw [this]
    nlinarith [hw, hVpos]
  have hMge : 4 * V ≤ M := by
    rw [hMdef]
    nlinarith [hU4, hVpos]
  have hMbig : 81 / 4 ≤ M := by linarith
  have hcpos : 0 < c := by
    have : 0 < 6 / U + 5 * t := by positivity
    linarith
  have hε : 6 / U + 5 * t ≤ c := hc_lo
  -- Generic closer: α ≤ αb, β ≤ -βb, 0 < βb, U * αb < βb * (6 + 5 * U * t)
  -- gives α + β * c < 0.
  have closer : ∀ α β αb βb : ℚ, α ≤ αb → β ≤ -βb → 0 < βb →
      U * αb < βb * (6 + 5 * U * t) → α + β * c < 0 := by
    intro α β αb βb hα hβ hβb hineq
    have h1 : αb < βb * (6 / U + 5 * t) := by
      have h2 : U * αb < U * (βb * (6 / U + 5 * t)) := by
        have heq : U * (βb * (6 / U + 5 * t)) = βb * (6 + 5 * U * t) := by
          field_simp <;> ring
        rw [heq]; exact hineq
      exact lt_of_mul_lt_mul_left h2 hUpos.le
    have h3 : β * c ≤ -βb * (6 / U + 5 * t) := by
      have h4 : β * c ≤ -βb * c :=
        mul_le_mul_of_nonneg_right hβ hcpos.le
      have h5 : -βb * c ≤ -βb * (6 / U + 5 * t) := by
        apply mul_le_mul_of_nonpos_left hε
        linarith
      linarith
    linarith
  have key : ∀ αb βb : ℚ, βb * (6 + 5 * U * t) - U * αb > 0 →
      U * αb < βb * (6 + 5 * U * t) := fun αb βb hh => by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- CDEA
    rw [show runCDEA c s d δ σ < runTarget c s d δ ↔
        runCDEA c s d δ σ - runTarget c s d δ < 0 from by constructor <;> intro hh <;> linarith,
      gap_cdea c hσ hd]
    simp only [← hUdef, ← hVdef, ← hPdef, ← htdef, ← hτdef, ← hhdef, ← hMdef]
    by_cases hσ2 : σ = s + 2
    · -- f = (3Mt - 5V)(1/2 + c/4) < 0
      have hh4 : h = 4 := by
        rw [hhdef, htdef, hτdef, hσ2,
          show s + 2 + δ = (s + δ) + 2 from by omega, pow_add]
        field_simp
        rw [pow_add, pow_add]; norm_num; ring
      have hPeq : P = 9 / 4 * V := by
        rw [hPdef, hVdef, hσ2, pow_add]; norm_num; ring
      have hfact : (2 * V - 4 + 3 / 2 * M * t + h * (1 - P / 2))
          + (V - 2 * M + 3 / 4 * M * t + h * (M / 2 - P / 4)) * c
          = (3 * M * t - 5 * V) * (1 / 2 + c / 4) := by
        rw [hh4, hPeq]; ring
      rw [hfact]
      apply mul_neg_of_neg_of_pos
      · linarith [hMt]
      · linarith [hcpos]
    by_cases hσ1 : σ = s + 1
    · have hh2 : h = 2 := by
        rw [hhdef, htdef, hτdef, hσ1,
          show s + 1 + δ = (s + δ) + 1 from by omega, pow_add]
        field_simp
        rw [pow_add, pow_add]; norm_num; ring
      have hPeq : P = 3 / 2 * V := by
        rw [hPdef, hVdef, hσ1, pow_add]; norm_num; ring
      apply closer _ _ (V / 2 + 3 / 2 * M * t) (M - V / 4 - 3 / 4 * M * t)
      · rw [hh2, hPeq]; linarith
      · rw [hh2, hPeq]; linarith
      · nlinarith [hMge, hMt, hVpos, hMpos]
      · apply key
        nlinarith [hU4, hVge, htpos, htle, hw, hMge, hMt, hVpos, hUpos,
          mul_pos hVpos (show (0 : ℚ) < 5 / 3 - U * t by linarith),
          mul_pos hVpos htpos,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith) hVpos.le,
          mul_pos (show (0 : ℚ) < 5 / 3 - U * t by linarith)
            (show (0 : ℚ) < U * t by positivity),
          mul_nonneg (show (0 : ℚ) ≤ 1 / 16 - t by linarith) hVpos.le,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith)
            (mul_nonneg hVpos.le htpos.le)]
    · -- σ ≤ s: h ≤ 1
      have hσs : σ ≤ s := by omega
      have hhle : h ≤ 1 := by
        rw [hhdef, div_le_one hτpos, htdef, hτdef]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      apply closer _ _ (2 * V + 3 / 2 * M * t) (3 / 2 * M - V - 3 / 4 * M * t)
      · nlinarith [hhle, hPge, hhpos]
      · nlinarith [hhle, hMpos, hhpos, hPpos]
      · nlinarith [hMge, hMt, hVpos, hMpos]
      · apply key
        nlinarith [hU4, hVge, htpos, htle, hw, hMge, hMt, hVpos, hUpos,
          mul_pos hVpos (show (0 : ℚ) < 5 / 3 - U * t by linarith),
          mul_pos hVpos htpos,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith) hVpos.le,
          mul_nonneg (show (0 : ℚ) ≤ 1 / 16 - t by linarith) hVpos.le,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith)
            (mul_nonneg hVpos.le htpos.le)]
  · -- DEAC
    rw [show runDEAC c s d δ σ < runTarget c s d δ ↔
        runDEAC c s d δ σ - runTarget c s d δ < 0 from by constructor <;> intro hh <;> linarith,
      gap_deac c hσ hd]
    simp only [← hUdef, ← hVdef, ← hPdef, ← htdef, ← hτdef, ← hhdef, ← hMdef]
    apply closer _ _ (2 * V + 3 / 2 * M * t) (2 * M - V - 1 - 5 / 4 * M * t)
    · nlinarith [htle, hτpos, hPpos, htpos]
    · nlinarith [hτpos, hPpos, htpos]
    · nlinarith [hMge, hMt, hVpos, hMpos, hMbig]
    · apply key
      nlinarith [hU4, hVge, htpos, htle, hw, hMge, hMt, hVpos, hUpos,
        mul_pos hVpos (show (0 : ℚ) < 5 / 3 - U * t by linarith),
        mul_pos hVpos htpos,
        mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith) hVpos.le,
        mul_nonneg (show (0 : ℚ) ≤ 1 / 16 - t by linarith) hVpos.le,
        mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith)
          (mul_nonneg hVpos.le htpos.le)]
  · -- EACD
    rw [show runEACD c s d δ σ < runTarget c s d δ ↔
        runEACD c s d δ σ - runTarget c s d δ < 0 from by constructor <;> intro hh <;> linarith,
      gap_eacd c hσ hd]
    simp only [← hUdef, ← hVdef, ← hPdef, ← htdef, ← hτdef, ← hhdef, ← hMdef]
    by_cases hσ0 : σ = 0
    · have hP1 : P = 1 := by rw [hPdef, hσ0]; norm_num
      have hτeq : τ = (1 / 2 : ℚ) ^ δ := by rw [hτdef, hσ0]; norm_num
      have hUτ : 4 ≤ U * τ := by
        rw [hτeq]
        have h1 : (2 : ℚ) ^ δ * (1 / 2 : ℚ) ^ δ = 1 := by
          rw [← mul_pow]; norm_num
        have h2 := mul_le_mul_of_nonneg_right hUδ
          (show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ δ by positivity)
        rw [show 4 * (2 : ℚ) ^ δ * (1 / 2 : ℚ) ^ δ = 4 from by
          have : 4 * (2 : ℚ) ^ δ * (1 / 2 : ℚ) ^ δ
              = 4 * ((2 : ℚ) ^ δ * (1 / 2 : ℚ) ^ δ) := by ring
          rw [this, h1]; norm_num] at h2
        exact h2
      have hMτ : 4 * V ≤ M * τ := by
        have : M * τ = V * (U * τ) := by rw [hMdef]; ring
        rw [this]
        nlinarith [hUτ, hVpos]
      have hQeq : M / P = M := by rw [hP1]; norm_num
      rw [hQeq]
      nlinarith [hMt, hMτ, hcpos, hVpos]
    · have hσ1 : 1 ≤ σ := by omega
      have hPge32 : 3 / 2 ≤ P := by
        rw [hPdef]
        calc (3 / 2 : ℚ) = (3 / 2 : ℚ) ^ 1 := by norm_num
          _ ≤ (3 / 2 : ℚ) ^ σ := pow_le_pow_right₀ (by norm_num) hσ1
      have hQle : Q ≤ 2 / 3 * M := by
        rw [hQdef, div_le_iff₀ hPpos]
        nlinarith [hPge32, hMpos]
      have hQt : Q * t ≤ 2 / 3 * (M * t) := by
        nlinarith [hQle, htpos]
      apply closer _ _ (2 * V + 5 / 3 * M * t) (2 / 3 * M - M * t - V)
      · -- α ≤ 2V + Mt + Qt ≤ 2V + 5Mt/3, noting M / P = Q
        have : M / P = Q := rfl
        rw [this]
        nlinarith [hQt, hQpos, hτpos, htpos]
      · have : M / P = Q := rfl
        rw [this]
        nlinarith [hQle, hτle, hQpos]
      · nlinarith [hMge, hMt, hVpos, hMpos, htle, htpos,
          mul_le_mul_of_nonneg_left htle hMpos.le]
      · apply key
        nlinarith [hU4, hVge, htpos, htle, hw, hMge, hMt, hVpos, hUpos,
          mul_pos hVpos (show (0 : ℚ) < 5 / 3 - U * t by linarith),
          mul_pos hVpos htpos,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith) hVpos.le,
          mul_nonneg (show (0 : ℚ) ≤ 1 / 16 - t by linarith) hVpos.le,
          mul_nonneg (show (0 : ℚ) ≤ U - 4 by linarith)
            (mul_nonneg hVpos.le htpos.le),
          mul_pos (show (0 : ℚ) < U - 3 - 3 * (U * t) by
            nlinarith [hU4, htle, htpos, hUpos,
              mul_le_mul_of_nonneg_left htle hUpos.le]) hVpos]

#print axioms gap_cdea
#print axioms gap_deac
#print axioms gap_eacd
#print axioms acde_beats_partners

end AcdeBeatsPartners
