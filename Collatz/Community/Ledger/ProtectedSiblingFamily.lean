import Mathlib
import Collatz.Community.Ledger.InitialSiblingDepth

namespace CollatzConjecture.ProtectedSiblingFamily

open Function

set_option maxHeartbeats 2000000

def depthClock (J : ℕ) : ℕ := 3 ^ J - 1
def coefficient (J : ℕ) : ℕ := 3 ^ J - 2
def start (J : ℕ) : ℕ := 2 ^ depthClock J * coefficient J - 1
def phase (J f : ℕ) : ℕ := 2 ^ (depthClock J - f) * 3 ^ f * coefficient J - 1
def gapWord (J : ℕ) : List ℕ := List.replicate (depthClock J - 1) 1 ++ [2]
def endpoint (J : ℕ) : ℕ := phase J (depthClock J) / 2

theorem three_pow_ge_three {J : ℕ} (hJ : 0 < J) : 3 ≤ (3 : ℕ) ^ J := by
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hJ

theorem depthClock_ge_two {J : ℕ} (hJ : 0 < J) : 2 ≤ depthClock J := by
  have := three_pow_ge_three hJ
  unfold depthClock
  omega

theorem coefficient_pos {J : ℕ} (hJ : 0 < J) : 0 < coefficient J := by
  have := three_pow_ge_three hJ
  unfold coefficient
  omega

theorem depthClock_succ (J : ℕ) : depthClock J + 1 = 3 ^ J := by
  have hp : 0 < (3 : ℕ) ^ J := by positivity
  unfold depthClock
  omega

theorem coefficient_add_two {J : ℕ} (hJ : 0 < J) : coefficient J + 2 = 3 ^ J := by
  have := three_pow_ge_three hJ
  unfold coefficient
  omega

/-- The relevant plus-version of LTE, before using any orbit arithmetic. -/
theorem two_pow_three_pow_add_one_multiplicity (J : ℕ) :
    multiplicity 3 ((2 : ℕ) ^ (3 ^ J) + 1) = J + 1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hself : multiplicity 3 (3 : ℕ) = 1 := Nat.multiplicity_self (by decide)
  have hpow : multiplicity 3 ((3 : ℕ) ^ J) = J :=
    multiplicity_pow_self_of_prime (Nat.Prime.prime (by decide)) J
  simpa only [one_pow, Nat.reduceAdd, hself, hpow, Nat.add_comm] using
    (Nat.multiplicity_pow_add_pow (p := 3) (x := 2) (y := 1)
      (by decide : Odd (3 : ℕ)) (by decide : 3 ∣ (2 : ℕ) + 1)
      (by decide : ¬3 ∣ (2 : ℕ))
      ((by decide : Odd (3 : ℕ)).pow : Odd ((3 : ℕ) ^ J)))

theorem three_pow_succ_dvd_two_pow_three_pow_add_one (J : ℕ) :
    3 ^ (J + 1) ∣ (2 : ℕ) ^ (3 ^ J) + 1 := by
  apply (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
    (by positivity : (2 : ℕ) ^ (3 ^ J) + 1 ≠ 0)).mpr
  rw [two_pow_three_pow_add_one_multiplicity]

theorem start_add_one {J : ℕ} (hJ : 0 < J) :
    start J + 1 = 2 ^ depthClock J * coefficient J := by
  have hp : 0 < (2 : ℕ) ^ depthClock J * coefficient J :=
    Nat.mul_pos (by positivity) (coefficient_pos hJ)
  exact Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ depthClock J * coefficient J)

theorem start_pos {J : ℕ} (hJ : 0 < J) : 0 < start J := by
  have hA : 4 ≤ (2 : ℕ) ^ depthClock J := by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (depthClock_ge_two hJ)
  have hprod := Nat.le_mul_of_pos_right ((2 : ℕ) ^ depthClock J) (coefficient_pos hJ)
  have hs := start_add_one hJ
  omega

theorem start_ternary_identity {J : ℕ} (hJ : 0 < J) :
    start J + ((2 : ℕ) ^ (3 ^ J) + 1) = 3 ^ J * 2 ^ depthClock J := by
  have hpow : (2 : ℕ) ^ (3 ^ J) = 2 * 2 ^ depthClock J := by
    rw [← depthClock_succ J, pow_succ]
    ring
  have hc := coefficient_add_two hJ
  have hs := start_add_one hJ
  rw [hpow, ← hc]
  nlinarith

theorem three_pow_dvd_start {J : ℕ} (hJ : 0 < J) : 3 ^ J ∣ start J := by
  have hb : 3 ^ J ∣ (2 : ℕ) ^ (3 ^ J) + 1 :=
    (pow_dvd_pow (3 : ℕ) (Nat.le_succ J)).trans
      (three_pow_succ_dvd_two_pow_three_pow_add_one J)
  have ht : 3 ^ J ∣ start J + ((2 : ℕ) ^ (3 ^ J) + 1) := by
    rw [start_ternary_identity hJ]
    exact dvd_mul_right _ _
  simpa only [Nat.add_sub_cancel_right] using Nat.dvd_sub ht hb

theorem three_pow_succ_not_dvd_start {J : ℕ} (hJ : 0 < J) :
    ¬3 ^ (J + 1) ∣ start J := by
  intro hn
  have ht := dvd_add hn (three_pow_succ_dvd_two_pow_three_pow_add_one J)
  rw [start_ternary_identity hJ, pow_succ] at ht
  have htwo : 3 ∣ (2 : ℕ) ^ depthClock J :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (3 : ℕ) ^ J)).mp ht
  have hbad : 3 ∣ (2 : ℕ) := Nat.Prime.dvd_of_dvd_pow (by decide) htwo
  norm_num at hbad

/-- This family has exactly the advertised ternary depth, not merely a lower bound. -/
theorem start_multiplicity {J : ℕ} (hJ : 0 < J) : multiplicity 3 (start J) = J :=
  multiplicity_eq_of_dvd_of_not_dvd (three_pow_dvd_start hJ)
    (three_pow_succ_not_dvd_start hJ)

theorem two_pow_dvd_start_add_one {J : ℕ} (hJ : 0 < J) :
    2 ^ depthClock J ∣ start J + 1 := by
  rw [start_add_one hJ]
  exact dvd_mul_right _ _

theorem start_lt_product {J : ℕ} (hJ : 0 < J) :
    start J < 2 ^ depthClock J * 3 ^ J := by
  have hA : 0 < (2 : ℕ) ^ depthClock J := by positivity
  have hc := coefficient_add_two hJ
  have hs := start_add_one hJ
  nlinarith

/-- `start J` is the unique representative below the CRT product modulus. -/
theorem crt_characterization {J m : ℕ} (hJ : 0 < J)
    (hm : m < 2 ^ depthClock J * 3 ^ J) :
    (2 ^ depthClock J ∣ m + 1 ∧ 3 ^ J ∣ m) ↔ m = start J := by
  constructor
  · rintro ⟨h2, h3⟩
    have h2' : m + 1 ≡ start J + 1 [MOD 2 ^ depthClock J] := by
      exact (Nat.modEq_zero_iff_dvd.mpr h2).trans
        (Nat.modEq_zero_iff_dvd.mpr (two_pow_dvd_start_add_one hJ)).symm
    have h3' : m ≡ start J [MOD 3 ^ J] :=
      (Nat.modEq_zero_iff_dvd.mpr h3).trans
        (Nat.modEq_zero_iff_dvd.mpr (three_pow_dvd_start hJ)).symm
    have hcop : Nat.Coprime ((2 : ℕ) ^ depthClock J) ((3 : ℕ) ^ J) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨Nat.ModEq.add_right_cancel' 1 h2', h3'⟩
    exact hh.eq_of_lt_of_lt hm (start_lt_product hJ)
  · rintro rfl
    exact ⟨two_pow_dvd_start_add_one hJ, three_pow_dvd_start hJ⟩

theorem phase_add_one {J f : ℕ} (hJ : 0 < J) :
    phase J f + 1 = 2 ^ (depthClock J - f) * 3 ^ f * coefficient J := by
  have hp : 0 < (2 : ℕ) ^ (depthClock J - f) * 3 ^ f * coefficient J := by
    exact Nat.mul_pos (by positivity) (coefficient_pos hJ)
  exact Nat.sub_add_cancel (by omega :
    1 ≤ 2 ^ (depthClock J - f) * 3 ^ f * coefficient J)

theorem phase_zero (J : ℕ) : phase J 0 = start J := by
  simp [phase, start]

theorem phase_next {J f : ℕ} (hJ : 0 < J) (hf : f < depthClock J) :
    2 * phase J (f + 1) = 3 * phase J f + 1 := by
  have hpow : (2 : ℕ) ^ (depthClock J - f) =
      2 * 2 ^ (depthClock J - (f + 1)) := by
    rw [show depthClock J - f = (depthClock J - (f + 1)) + 1 by omega,
      pow_succ]
    ring
  have hleft := phase_add_one (f := f) hJ
  have hright := phase_add_one (f := f + 1) hJ
  rw [hpow] at hleft
  rw [pow_succ] at hright
  nlinarith

theorem phase_not_even {J f : ℕ} (hJ : 0 < J) (hf : f < depthClock J) :
    ¬Even (phase J f) := by
  have hpow : (2 : ℕ) ^ (depthClock J - f) =
      2 * 2 ^ (depthClock J - (f + 1)) := by
    rw [show depthClock J - f = (depthClock J - (f + 1)) + 1 by omega,
      pow_succ]
    ring
  have hs := phase_add_one (f := f) hJ
  rw [hpow] at hs
  have hpair : phase J f + 1 =
      2 * (2 ^ (depthClock J - (f + 1)) * 3 ^ f * coefficient J) := by
    rw [hs]
    ring
  rw [Nat.even_iff]
  omega

private theorem ones_numerator (h : ℕ) :
    wordNumerator (List.replicate h 1) + 2 ^ h = 3 ^ h := by
  induction h with
  | zero => simp [wordNumerator]
  | succ h ih =>
    simp only [List.replicate_succ, wordNumerator, List.length_replicate, pow_one]
    rw [pow_succ, pow_succ]
    nlinarith

/-- Every initial all-odd prefix is an actual affine word. -/
theorem prefix_affineWord {J h : ℕ} (hJ : 0 < J) (hh : h ≤ depthClock J) :
    AffineWord (List.replicate h 1) (start J) (phase J h) := by
  apply affineWord_of_formula
  have hsum : (List.replicate h (1 : ℕ)).sum = h := by simp
  rw [hsum, List.length_replicate]
  have hmul : 2 ^ h * (phase J h + 1) = 3 ^ h * (start J + 1) := by
    rw [phase_add_one hJ, start_add_one hJ]
    calc
      _ = ((2 : ℕ) ^ h * 2 ^ (depthClock J - h)) * (3 ^ h * coefficient J) := by ring
      _ = 2 ^ depthClock J * (3 ^ h * coefficient J) := by
        rw [← pow_add, Nat.add_sub_of_le hh]
      _ = _ := by ring
  nlinarith [ones_numerator h]

theorem three_pow_mod_eight_of_even {J : ℕ} (hJ : Even J) :
    (3 : ℕ) ^ J % 8 = 1 := by
  rcases hJ with ⟨r, hr⟩
  rw [hr, ← two_mul, pow_mul]
  simp [Nat.pow_mod]

theorem depthClock_even (J : ℕ) : Even (depthClock J) := by
  have hodd : Odd ((3 : ℕ) ^ J) := (by decide : Odd (3 : ℕ)).pow
  have hm := Nat.odd_iff.mp hodd
  have hs := depthClock_succ J
  rw [Nat.even_iff]
  omega

/-- The first ternary digit after the protected zero block is exactly one. -/
theorem start_mod_three_succ {J : ℕ} (hJ : 0 < J) :
    start J % 3 ^ (J + 1) = 3 ^ J := by
  have htwo : (2 : ℕ) ^ depthClock J ≡ 1 [MOD 3] := by
    rcases depthClock_even J with ⟨r, hr⟩
    rw [hr, ← two_mul, pow_mul]
    simp [Nat.ModEq, Nat.pow_mod]
  have hsum : start J + ((2 : ℕ) ^ (3 ^ J) + 1) ≡ 3 ^ J [MOD 3 ^ (J + 1)] := by
    rw [start_ternary_identity hJ, pow_succ]
    simpa only [mul_one] using htwo.mul_left' ((3 : ℕ) ^ J)
  have hz : ((2 : ℕ) ^ (3 ^ J) + 1) ≡ 0 [MOD 3 ^ (J + 1)] :=
    Nat.modEq_zero_iff_dvd.mpr (three_pow_succ_dvd_two_pow_three_pow_add_one J)
  have hres : start J ≡ 3 ^ J [MOD 3 ^ (J + 1)] :=
    Nat.ModEq.add_right_cancel hz (by simpa only [Nat.add_zero] using hsum)
  apply Nat.mod_eq_of_modEq hres
  rw [pow_succ]
  have hp : 0 < (3 : ℕ) ^ J := by positivity
  omega

theorem coefficient_mod_eight {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    coefficient J % 8 = 7 := by
  have hm := three_pow_mod_eight_of_even hJeven
  have hs := coefficient_add_two hJ
  omega

theorem first_even_phase_mod_eight {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    phase J (depthClock J) % 8 = 6 := by
  have hf := three_pow_mod_eight_of_even (depthClock_even J)
  have hc := coefficient_mod_eight hJ hJeven
  have hm : ((3 : ℕ) ^ depthClock J * coefficient J) % 8 = 7 := by
    rw [Nat.mul_mod, hf, hc]
  have hs : phase J (depthClock J) + 1 = 3 ^ depthClock J * coefficient J := by
    simpa only [Nat.sub_self, pow_zero, one_mul] using
      phase_add_one (f := depthClock J) hJ
  omega

theorem first_even_phase_mod_four {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    phase J (depthClock J) % 4 = 2 := by
  have := first_even_phase_mod_eight hJ hJeven
  omega

theorem twice_endpoint {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    2 * endpoint J = phase J (depthClock J) := by
  have := first_even_phase_mod_four hJ hJeven
  unfold endpoint
  omega

theorem endpoint_mod_four {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    endpoint J % 4 = 3 := by
  have := first_even_phase_mod_eight hJ hJeven
  unfold endpoint
  omega

theorem endpoint_not_even {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    ¬Even (endpoint J) := by
  have := endpoint_mod_four hJ hJeven
  rw [Nat.even_iff]
  omega

/-- The last odd step has exactly two divisions, since its endpoint is odd. -/
theorem last_odd_edge {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    4 * endpoint J = 3 * phase J (depthClock J - 1) + 1 := by
  have hF := depthClock_ge_two hJ
  have he := phase_next hJ (show depthClock J - 1 < depthClock J by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ depthClock J)] at he
  rw [← twice_endpoint hJ hJeven] at he
  nlinarith

private theorem multiplicity_two_of_odd_affine {a x y : ℕ}
    (hy : ¬Even y) (hstep : 2 ^ a * y = 3 * x + 1) :
    multiplicity 2 (3 * x + 1) = a := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨y, hstep.symm⟩
  · intro hdiv
    rw [← hstep, pow_succ] at hdiv
    have htwo : 2 ∣ y := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2 : ℕ) ^ a)).mp hdiv
    obtain ⟨r, hr⟩ := htwo
    apply hy
    exact ⟨r, by omega⟩

theorem prefix_gap_multiplicity {J f : ℕ} (hJ : 0 < J)
    (hf : f < depthClock J - 1) :
    multiplicity 2 (3 * phase J f + 1) = 1 := by
  apply multiplicity_two_of_odd_affine (phase_not_even hJ (show f + 1 < depthClock J by omega))
  simpa using phase_next hJ (show f < depthClock J by omega)

theorem last_gap_multiplicity {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    multiplicity 2 (3 * phase J (depthClock J - 1) + 1) = 2 := by
  apply multiplicity_two_of_odd_affine (endpoint_not_even hJ hJeven)
  simpa using last_odd_edge hJ hJeven

private theorem affineWord_append {u v : List ℕ} {x y z : ℕ}
    (hu : AffineWord u x y) (hv : AffineWord v y z) : AffineWord (u ++ v) x z := by
  induction hu with
  | nil => exact hv
  | cons hstep _ ih => exact .cons hstep (ih hv)

theorem gapWord_affineWord {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    AffineWord (gapWord J) (start J) (endpoint J) := by
  have htail : AffineWord [2] (phase J (depthClock J - 1)) (endpoint J) :=
    .cons (by simpa using last_odd_edge hJ hJeven) (.nil _)
  exact affineWord_append (prefix_affineWord hJ (Nat.sub_le _ _)) htail

theorem gapWord_length {J : ℕ} (hJ : 0 < J) : (gapWord J).length = depthClock J := by
  have := depthClock_ge_two hJ
  simp [gapWord]
  omega

theorem gapWord_sum {J : ℕ} (hJ : 0 < J) : (gapWord J).sum = depthClock J + 1 := by
  have := depthClock_ge_two hJ
  simp [gapWord]
  omega

theorem gapWord_positive (J : ℕ) : ∀ a ∈ gapWord J, 0 < a := by
  intro a ha
  simp [gapWord] at ha
  omega

/-- These are actual shortcut iterates, not only formal affine endpoint values. -/
theorem shortcut_prefix {J h : ℕ} (hJ : 0 < J) (hh : h ≤ depthClock J) :
    shortcutStep^[h] (start J) = phase J h := by
  simpa using InitialSiblingMerger.shortcut_of_affineWord (prefix_affineWord hJ hh)
    (by intro a ha; simpa using (List.eq_of_mem_replicate ha ▸ Nat.zero_lt_one))

theorem ordinary_prefix {J h : ℕ} (hJ : 0 < J) (hh : h ≤ depthClock J) :
    collatzStep^[2 * h] (start J) = phase J h := by
  simpa [two_mul] using iterate_of_affineWord (prefix_affineWord hJ hh)
    (by intro a ha; simpa using (List.eq_of_mem_replicate ha ▸ Nat.zero_lt_one))

theorem phase_ge_start {J h : ℕ} (hJ : 0 < J) (hh : h ≤ depthClock J) :
    start J ≤ phase J h := by
  rw [← shortcut_prefix hJ hh]
  apply le_shortcutIterate_of_allOdd
  exact allOddShortcutPrefix_of_dvd_add_one
    ((pow_dvd_pow (2 : ℕ) hh).trans (two_pow_dvd_start_add_one hJ))

theorem phase_pos {J h : ℕ} (hJ : 0 < J) (hh : h ≤ depthClock J) :
    0 < phase J h := (start_pos hJ).trans_le (phase_ge_start hJ hh)

theorem phase_mod_four {J h : ℕ} (hJ : 0 < J) (hh : h < depthClock J - 1) :
    phase J h % 4 = 3 := by
  have hdiv : 4 ∣ (2 : ℕ) ^ (depthClock J - h) :=
    pow_dvd_pow (2 : ℕ) (show 2 ≤ depthClock J - h by omega)
  obtain ⟨q, hq⟩ := hdiv
  have hs := phase_add_one (f := h) hJ
  rw [hq] at hs
  have hpair : phase J h + 1 = 4 * (q * 3 ^ h * coefficient J) := by
    rw [hs]
    ring
  omega

theorem first_even_shortcut {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    (∀ f < depthClock J, ¬Even (shortcutStep^[f] (start J))) ∧
      shortcutStep^[depthClock J] (start J) % 4 = 2 := by
  constructor
  · intro f hf
    rw [shortcut_prefix hJ hf.le]
    exact phase_not_even hJ hf
  · rw [shortcut_prefix hJ le_rfl]
    exact first_even_phase_mod_four hJ hJeven

theorem shortcut_endpoint {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    shortcutStep^[depthClock J + 1] (start J) = endpoint J := by
  simpa only [gapWord_sum hJ] using
    InitialSiblingMerger.shortcut_of_affineWord (gapWord_affineWord hJ hJeven)
      (gapWord_positive J)

theorem ordinary_endpoint {J : ℕ} (hJ : 0 < J) (hJeven : Even J) :
    collatzStep^[2 * depthClock J + 1] (start J) = endpoint J := by
  simpa only [gapWord_length hJ, gapWord_sum hJ,
    show depthClock J + (depthClock J + 1) = 2 * depthClock J + 1 by omega] using
    iterate_of_affineWord (gapWord_affineWord hJ hJeven) (gapWord_positive J)

theorem depthClock_ge_twelve {J : ℕ} (hJ : 8 ≤ J) : 12 ≤ depthClock J := by
  have hp : 6561 ≤ (3 : ℕ) ^ J := by
    simpa only [show (3 : ℕ) ^ 8 = 6561 by decide] using
      Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hJ
  unfold depthClock
  omega

/-- The family survives exactly the existing shared mixed-residue filter. -/
theorem start_mixedShortcutCandidate {J : ℕ} (hJ : 8 ≤ J) :
    MixedShortcutCandidate (start J) := by
  have hJpos : 0 < J := by omega
  have htwo : 4096 ∣ start J + 1 :=
    (pow_dvd_pow (2 : ℕ) (depthClock_ge_twelve hJ)).trans
      (two_pow_dvd_start_add_one hJpos)
  have hthree : 2187 ∣ start J :=
    (pow_dvd_pow (3 : ℕ) (show 7 ≤ J by omega)).trans (three_pow_dvd_start hJpos)
  exact mixedShortcutCandidate_of_dvd htwo hthree

/-- Protection is obtained from the existing all-clock theorem without reproving it. -/
theorem start_clockProtected {J : ℕ} (hJ : 0 < J) :
    ShortcutClockProtected (depthClock J) J (start J) :=
  shortcutClockProtected_of_dvd (start_pos hJ) (two_pow_dvd_start_add_one hJ)
    (three_pow_dvd_start hJ)

#print axioms start_multiplicity
#print axioms crt_characterization
#print axioms prefix_affineWord
#print axioms gapWord_affineWord
#print axioms first_even_shortcut
#print axioms start_mixedShortcutCandidate
#print axioms start_clockProtected

end CollatzConjecture.ProtectedSiblingFamily
