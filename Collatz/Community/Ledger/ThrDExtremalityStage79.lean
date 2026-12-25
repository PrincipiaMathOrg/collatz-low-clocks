import Mathlib
import Collatz.Community.Ledger.ThrDExtremalityStage78

/-! Stage 79 for lean-18a4a177c455 (uniform extremality thr_D,
n-e59015c04f): existence of the level-delta zstar.  For every
delta there is t' with zstar' = (3/2)^(3+t') / 2^(delta+2) in
(2,3]: take the least m with (3/2)^m > 2^(delta+3); m >= 4 since
(3/2)^3 = 27/8 <= 8 <= 2^(delta+3), and minimality gives
(3/2)^(m-1) <= 2^(delta+3), hence (3/2)^m <= 3 * 2^(delta+2).
This discharges stage 78's explicit zstar' hypotheses, so the
delta >= D assembly (s >= 2, a >= 0) now needs only D-level
data.  Remaining: s <= 1, full part-goal assembly, and
extremality, which is NOT established. -/

namespace CollatzConjecture.ThrDExtremalityStage79

open CollatzConjecture.ThrDBetaBlocks
open CollatzConjecture.ThrDExtremalityStage78

theorem exists_zstar (delta : ℕ) :
    ∃ t' : ℕ, 2 < (3 / 2 : ℝ) ^ (3 + t') / 2 ^ (delta + 2)
      ∧ (3 / 2 : ℝ) ^ (3 + t') / 2 ^ (delta + 2) ≤ 3 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ (delta + 3))
    (by norm_num : (1 : ℝ) < 3 / 2)
  classical
  set P : ℕ → Prop := fun m => (2 : ℝ) ^ (delta + 3) < (3 / 2) ^ m with hP
  have hex : ∃ m, P m := ⟨n, hn⟩
  set m := Nat.find hex with hm
  have hspec : P m := Nat.find_spec hex
  have hpow3 : (3 / 2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (delta + 3) := by
    have h2 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (delta + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (3 / 2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 3 := by norm_num
    linarith
  have hm4 : 4 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hle : (3 / 2 : ℝ) ^ m ≤ (3 / 2) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact absurd (lt_of_lt_of_le hspec hle) (not_lt.mpr hpow3)
  have hprev : ¬ P (m - 1) := Nat.find_min hex (by omega)
  have hprev' : (3 / 2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ (delta + 3) :=
    le_of_not_gt hprev
  refine ⟨m - 3, ?_, ?_⟩
  · have h3m : 3 + (m - 3) = m := by omega
    rw [h3m]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (delta + 2))]
    have h2 : (2 : ℝ) * 2 ^ (delta + 2) = 2 ^ (delta + 3) := by
      rw [pow_add, pow_add]
      norm_num
      ring
    rw [h2]
    exact hspec
  · have h3m : 3 + (m - 3) = m := by omega
    rw [h3m]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (delta + 2))]
    have hsplit : (3 / 2 : ℝ) ^ m = (3 / 2) * (3 / 2) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
      rw [pow_add]
      ring
    rw [hsplit]
    have h3 : (3 : ℝ) * 2 ^ (delta + 2) = (3 / 2) * 2 ^ (delta + 3) := by
      rw [pow_add, pow_add]
      norm_num
      ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hprev' (by norm_num)

theorem cdea_le_max_sandwich_counts_stage79 (s delta d a t : ℕ) (c : ℝ)
    {zstar Wstar : ℝ} {D : ℕ}
    (had : a ≤ d) (hs : 2 ≤ s)
    (hd2 : 2 ≤ d) (hD : 3 ≤ D) (hdelta : D ≤ delta)
    (hzp : (2 : ℝ) ^ a
      < ((3 / 2) ^ s * (3 / 2) ^ d) * (1 / 2) ^ (s + delta))
    (hWs : Wstar = zstar * 2 ^ (D + 2))
    (hzstar : 2 < zstar) (hzstar3 : zstar ≤ 3)
    (hzdef : zstar = (3 / 2 : ℝ) ^ (3 + t) / 2 ^ (D + 2))
    (hc : min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c) :
    betaA a (betaE s (betaD d c (betaC (s + delta) c 0)))
      ≤ max (betaE s (betaD d c (betaC (s + delta) c (betaA a 0))))
          (max (betaC (s + delta) c (betaA a (betaE s (betaD d c 0))))
            (betaE (s + a) (betaD (d - a) c
              (betaC (s + delta + a) c (betaA 0 0)))))
      ∧ (5 / 24) / 2 ^ D
        < min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4))
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ (16 / 55) / 2 ^ D
      ∧ min ((2 * zstar + 1 / 2) / (2 * Wstar - zstar - 9 / 4))
            ((5 / 2) / (Wstar - 9 / 4)) ≤ c := by
  obtain ⟨t', hz'2, hz'3⟩ := exists_zstar delta
  exact cdea_le_max_sandwich_counts_stage78 s delta d a t t' c
    (zstar' := (3 / 2 : ℝ) ^ (3 + t') / 2 ^ (delta + 2))
    (Wstar' := ((3 / 2 : ℝ) ^ (3 + t') / 2 ^ (delta + 2))
      * 2 ^ (delta + 2))
    had hs hd2 hD hdelta hzp hWs hzstar hzstar3 hzdef rfl hz'2 hz'3
    rfl hc

#print axioms exists_zstar
#print axioms cdea_le_max_sandwich_counts_stage79
end CollatzConjecture.ThrDExtremalityStage79
