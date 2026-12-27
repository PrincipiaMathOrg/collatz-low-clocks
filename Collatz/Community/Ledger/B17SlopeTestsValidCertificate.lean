import Mathlib
import Collatz.Community.Ledger.B17SlopeTestsPrunedPath

/-!
# B17 slope tests: valid pruned certificates

Staged slice of part `lean-cc7e8bd0014a`, from n-08b6c0ba28 §1
and the traversal definitions in n-7ec91daf1c (backward tree
depth `≤ 10`, children `x = ((u << (f+1)) - 1) / 3`,
`y = (v << (f+1)) / 3`, `f ≤ 20`, parity of `f` forced by
`u % 3`, non-root node visited only if `393218 * x ≤ 4 * B`
and `393218 * y ≤ 4 * N`; candidate ratio
`max (393218 * u / B, 393218 * v / N) < 4`).

A `ValidCertificate` at clock `j` is a pruned word path of
length `≤ 10` from the root pair whose endpoint node ratio
is `< 4`.  Any such certificate is already a slope hit at
the same clock: the empty path is the root test, and a
nonempty path's first child passes the width prune, so its
width ratio `2 ^ (f + 1) / 3` times the slope is `≤ 4`;
for `f = 0` this gives slope `< 6` with residue `2` (slope
equality with `6` is impossible), and for `f ≥ 1` it gives
slope `≤ 3 < 4`.  Conversely, under the arm hypotheses, a
slope certificate through `J ≤ min (48, 11 + S)` yields an
abstract candidate, hence a valid certificate of length
`≤ 1 ≤ 10`.  So slope certification through `J` is exactly
existence of a valid pruned certificate at some clock `≤ J`,
for both arms; with no valid certificate, every clock `≤ J`
is classified as before.

Remaining open: identification of `ValidCertificate` with
the traversal's visit order / `best < 4` (`c1 ≤ 3`)
statement, and the MarkedRows i=16 composition.
-/

namespace B17SlopeTests

/-- A valid pruned backward certificate at clock `j`: a
pruned word path of length `≤ 10` from the root pair whose
endpoint node ratio (both ratios) is `< 4`. -/
def ValidCertificate (e a r S j : ℕ) : Prop :=
  ∃ fs u v, fs.length ≤ 10 ∧
    PrunedWordPath r S (fwd a j) (pairWidth e a S j)
      fs u v ∧
    NodeRatio r S u v < 4

/-- A valid certificate at clock `j ≤ 11 + S` is a slope hit
at the same clock: empty path is the root test; a nonempty
path's first child passes the width prune, forcing slope
`< 6` with residue `2` when `f = 0` and slope `≤ 3` when
`f ≥ 1`. -/
theorem hitAt_of_validCertificate {e a r S j : ℕ}
    (hjS : j ≤ 11 + S)
    (h : ValidCertificate e a r S j) :
    HitAt (expOf e a) (fwd a) j := by
  obtain ⟨fs, u, v, -, hpath, hratio⟩ := h
  unfold HitAt Hit
  rcases fs with _ | ⟨f, fs⟩
  · cases hpath
    left
    have hwidth :
        (393218 * pairWidth e a S j : ℚ) / widthN S < 4 := by
      unfold NodeRatio at hratio
      exact lt_of_le_of_lt (le_max_right _ _) hratio
    rwa [width_ratio_root hjS] at hwidth
  · obtain ⟨x, y, hstep, hprune, -⟩ :
        ∃ x y, ChildStep (fwd a j) (pairWidth e a S j) x y f ∧
          (393218 * x ≤ 4 * baseB r ∧
            393218 * y ≤ 4 * widthN S) ∧
          PrunedWordPath r S x y fs u v := by
      cases hpath with
      | cons hstep hprune rest =>
          exact ⟨_, _, hstep, hprune, rest⟩
    obtain ⟨-, hpar, -, hy⟩ := hstep
    have hchildle :
        (393218 * y : ℚ) / widthN S ≤ 4 := by
      rw [div_le_iff₀ (by
        exact_mod_cast widthN_pos S : (0 : ℚ) < widthN S)]
      have h' : ((393218 * y : ℕ) : ℚ) ≤
          ((4 * widthN S : ℕ) : ℚ) := by
        exact_mod_cast hprune.2
      push_cast at h'
      linarith [h']
    rw [childStep_width_ratio hjS hy] at hchildle
    by_cases hf : f = 0
    · subst hf
      have hslope6 : slope (expOf e a j) j ≤ 6 := by
        norm_num at hchildle
        linarith [hchildle]
      have hres : fwd a j % 3 = 2 := by
        rcases hpar with ⟨hres, -⟩ | ⟨-, hodd⟩
        · exact hres
        · obtain ⟨k, hk⟩ := hodd
          omega
      rcases slope_trichotomy (expOf e a j) j with
        hlt | ⟨-, h6⟩ | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨hres, h6⟩
      · linarith [hslope6, hgt]
    · left
      have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.mpr hf
      have hpowN : 4 ≤ 2 ^ (f + 1) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (f + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
      have hfactor : (4 : ℚ) / 3 ≤
          (2 : ℚ) ^ (f + 1) / 3 := by
        have hpow : (4 : ℚ) ≤ 2 ^ (f + 1) := by
          exact_mod_cast hpowN
        linarith [hpow]
      have hmul := mul_le_mul_of_nonneg_right hfactor
        (le_of_lt (slope_pos (expOf e a j) j))
      linarith [hchildle, hmul]

/-- An abstract candidate is a valid certificate (of length
`≤ 1 ≤ 10`). -/
theorem validCertificate_of_candidate {e a r S j : ℕ}
    (h : Candidate e a r S j) :
    ValidCertificate e a r S j := by
  obtain ⟨fs, u, v, hlen, hpath, hratio, -⟩ :=
    candidate_exists_prunedWordPath h
  exact ⟨fs, u, v, le_trans hlen (by norm_num), hpath, hratio⟩

/-- Slope certification through `J` is exactly existence of
a valid pruned certificate at some clock `≤ J`, under the
arm hypotheses. -/
theorem certThrough_iff_exists_validCertificate
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000) :
    CertThrough (expOf e a) (fwd a) J ↔
      ∃ j ≤ J, ValidCertificate e a r S j := by
  constructor
  · intro hcert
    obtain ⟨j, hjJ, hj⟩ :=
      (certThrough_iff_exists_candidate he hJ hJS hr ha h0).mp
        hcert
    exact ⟨j, hjJ, validCertificate_of_candidate hj⟩
  · rintro ⟨j, hjJ, hj⟩
    exact ⟨j, hjJ,
      hitAt_of_validCertificate (le_trans hjJ hJS) hj⟩

/-- Arm 1 slope certification iff a valid certificate exists
at some clock `≤ J`. -/
theorem certThrough_iff_exists_validCertificate_arm1
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 5 (arm1Start r))
        (fwd (arm1Start r)) J ↔
      ∃ j ≤ J, ValidCertificate 5 (arm1Start r) r S j :=
  certThrough_iff_exists_validCertificate (Or.inl rfl) hJ hJS hr
    (by unfold arm1Start; omega) (repQ_zero_arm1 hr)

/-- Arm 2 slope certification iff a valid certificate exists
at some clock `≤ J`. -/
theorem certThrough_iff_exists_validCertificate_arm2
    {r S J : ℕ} (hr : 230 ≤ r) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) :
    CertThrough (expOf 7 (arm2Start r))
        (fwd (arm2Start r)) J ↔
      ∃ j ≤ J, ValidCertificate 7 (arm2Start r) r S j :=
  certThrough_iff_exists_validCertificate (Or.inr rfl) hJ hJS hr
    (by unfold arm2Start arm1Start; omega)
    (repQ_zero_arm2 hr)

/-- No valid certificate through `J` (under the arm
hypotheses) classifies every clock `≤ J`: slope in `(4, 6)`
with the residue test failing, or slope `> 6`. -/
theorem not_validCertificate_cases
    {e a r S J : ℕ}
    (he : e = 5 ∨ e = 7) (hJ : J ≤ 48)
    (hJS : J ≤ 11 + S) (hr : 230 ≤ r) (ha : 0 < a)
    (h0 : 1 ≤ repQ (baseB r) e a 0 ∧
      repQ (baseB r) e a 0 ≤ 1 + 2 / 1000000000)
    (h : ¬ ∃ j ≤ J, ValidCertificate e a r S j) :
    ∀ j ≤ J,
      (4 < slope (expOf e a j) j ∧
          slope (expOf e a j) j < 6 ∧
          fwd a j % 3 ≠ 2) ∨
        6 < slope (expOf e a j) j := by
  apply not_certThrough_cases
  intro hcert
  exact h ((certThrough_iff_exists_validCertificate
    he hJ hJS hr ha h0).mp hcert)

end B17SlopeTests

#print axioms B17SlopeTests.hitAt_of_validCertificate
#print axioms B17SlopeTests.validCertificate_of_candidate
#print axioms B17SlopeTests.certThrough_iff_exists_validCertificate
#print axioms B17SlopeTests.certThrough_iff_exists_validCertificate_arm1
#print axioms B17SlopeTests.certThrough_iff_exists_validCertificate_arm2
#print axioms B17SlopeTests.not_validCertificate_cases
