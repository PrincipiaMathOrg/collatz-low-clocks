import Collatz.Community.Ledger.ActualBlockProfiles
import Collatz.Community.Ledger.CyclotomicZeroForcing
import Collatz.Ledger.CycleCertificates

/-!
# Actual normalized block forcing and cycle-denominator certificates

All phase numerators and profile increments are derived from the word.
The exact obstruction has no coprimality assumption on length and total sum.
-/
namespace CollatzConjecture.ActualBlockCertificates

open BinaryAlphabet ActualBlockProfiles
open scoped BigOperators

def commonFactor (w : List ℕ) : ℕ :=
  Nat.gcd (cycleDenominatorNat w) (wordNumerator w)

def phaseNumerator (w : List ℕ) (i : Fin w.length) : ℕ :=
  wordNumerator (w.rotate i.val)

private theorem denominator_pos (w : List ℕ) (hd : 0 < cycleDenominator w) :
    0 < cycleDenominatorNat w := by
  have hc := cycleDenominatorNat_cast w hd
  omega

/-- The cancelled factor is derived from the actual reduced rational denominator. -/
theorem denominator_factor (w : List ℕ) (hd : 0 < cycleDenominator w) :
    cycleDenominatorNat w = (cycleRoot w).den * commonFactor w := by
  rw [cycleRoot_den w hd]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm

private theorem denominator_mul_phaseRoot (w : List ℕ) (hd : 0 < cycleDenominator w)
    (i : Fin w.length) :
    (cycleDenominatorNat w : ℚ) * phaseRoot w i = (phaseNumerator w i : ℚ) := by
  have hD : (cycleDenominatorNat w : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos w hd).ne'
  unfold phaseRoot cycleRoot phaseNumerator
  rw [cycleDenominator_list_rotate, ← cycleDenominatorNat_cast w hd, Int.cast_natCast]
  field_simp

/-- Every rotated numerator has the same actual cancelled factor. -/
theorem phaseNumerator_factor (w : List ℕ) (hd : 0 < cycleDenominator w)
    (i : Fin w.length) :
    phaseNumerator w i = commonFactor w * phaseHeight w i := by
  have hD := denominator_factor w hd
  have hr := denominator_mul_phaseRoot w hd i
  have hb := den_mul_phaseRoot w hd i
  have hq : (phaseNumerator w i : ℚ) =
      (commonFactor w : ℚ) * (phaseHeight w i : ℚ) := by
    calc
      _ = (cycleDenominatorNat w : ℚ) * phaseRoot w i := hr.symm
      _ = (commonFactor w : ℚ) * (((cycleRoot w).den : ℚ) * phaseRoot w i) := by
        rw [hD]
        push_cast
        ring
      _ = _ := by rw [hb]
  exact_mod_cast hq

private theorem phaseNumerator_edge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (i : Fin w.length) :
    2 ^ phaseExponent w i * phaseNumerator w ((finRotate w.length) i) =
      3 * phaseNumerator w i + cycleDenominatorNat w := by
  have he := phaseRoot_edge w hd i
  have hq : (2 : ℚ) ^ phaseExponent w i *
      (phaseNumerator w ((finRotate w.length) i) : ℚ) =
        3 * (phaseNumerator w i : ℚ) + (cycleDenominatorNat w : ℚ) := by
    rw [← denominator_mul_phaseRoot w hd ((finRotate w.length) i),
      ← denominator_mul_phaseRoot w hd i]
    linear_combination (cycleDenominatorNat w : ℚ) * he
  exact_mod_cast hq

section Family

variable {J : Type*} [Fintype J] [Nonempty J]

def combination (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (r : ℕ) : ℤ :=
  ∑ j, c j * (2 : ℤ) ^ height w start offset j r *
    (phaseNumerator w (phase w (start j) r) : ℤ)

def forcing (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (r : ℕ) : ℤ :=
  ∑ j, c j * (2 : ℤ) ^ height w start offset j r

def totalIncrement (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (L : ℕ) : ℕ :=
  ∑ r ∈ Finset.range L, increment w start offset r

/-- The forcing recurrence follows from the word, not from a supplied recurrence premise. -/
theorem combination_recurrence (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (r : ℕ) :
    (2 : ℤ) ^ increment w start offset r * combination w start offset c (r + 1) =
      3 * combination w start offset c r +
        (cycleDenominatorNat w : ℤ) * forcing w start offset c r := by
  unfold combination forcing
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hc := calibration w start offset hpos j r
  have heN := phaseNumerator_edge w hd (phase w (start j) r)
  rw [← phase_succ w (start j) r] at heN
  have he : (2 : ℤ) ^ phaseExponent w (phase w (start j) r) *
      (phaseNumerator w (phase w (start j) (r + 1)) : ℤ) =
        3 * (phaseNumerator w (phase w (start j) r) : ℤ) + (cycleDenominatorNat w : ℤ) := by
    exact_mod_cast heN
  calc
    _ = c j * (2 : ℤ) ^
        (increment w start offset r + height w start offset j (r + 1)) *
          (phaseNumerator w (phase w (start j) (r + 1)) : ℤ) := by
      rw [pow_add]
      ring
    _ = c j * (2 : ℤ) ^
        (phaseExponent w (phase w (start j) r) + height w start offset j r) *
          (phaseNumerator w (phase w (start j) (r + 1)) : ℤ) := by rw [hc]
    _ = c j * (2 : ℤ) ^ height w start offset j r *
        ((2 : ℤ) ^ phaseExponent w (phase w (start j) r) *
          (phaseNumerator w (phase w (start j) (r + 1)) : ℤ)) := by
      rw [pow_add]
      ring
    _ = c j * (2 : ℤ) ^ height w start offset j r *
        (3 * (phaseNumerator w (phase w (start j) r) : ℤ) +
          (cycleDenominatorNat w : ℤ)) := by rw [he]
    _ = _ := by ring

theorem commonFactor_dvd_combination (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w) (r : ℕ) :
    (commonFactor w : ℤ) ∣ combination w start offset c r := by
  unfold combination
  apply Finset.dvd_sum
  intro j _
  have hn : commonFactor w ∣ phaseNumerator w (phase w (start j) r) :=
    ⟨phaseHeight w (phase w (start j) r), phaseNumerator_factor w hd _⟩
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hn)
    (c j * (2 : ℤ) ^ height w start offset j r)

theorem totalIncrement_eq_baseline_difference (w : List ℕ) (start : J → Fin w.length)
    (offset : J → ℤ) (hpos : ∀ a ∈ w, 0 < a) (L : ℕ) :
    (totalIncrement w start offset L : ℤ) =
      baseline w start offset L - baseline w start offset 0 :=
  sum_increment w start offset hpos L

/-- Zero actual block forcing yields the exact homogeneous endpoint equation. -/
theorem homogeneous_endpoints (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hzero : ∀ r < L, forcing w start offset c r = 0) :
    (2 : ℤ) ^ totalIncrement w start offset L * combination w start offset c L =
      (3 : ℤ) ^ L * combination w start offset c 0 := by
  exact CyclotomicZeroForcing.endpoint_of_zero_forcing
    (increment w start offset) (combination w start offset c)
    (fun r => (cycleDenominatorNat w : ℤ) * forcing w start offset c r) L
    (fun r _ => combination_recurrence w start offset c hd hpos r)
    (fun r hr => by rw [hzero r hr, mul_zero])

/-- Both actual endpoints have the denominator's cancelled factor and the
full accumulated dyadic/ternary factors, with the same nonzero integer quotient. -/
theorem actual_common_factor (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hzero : ∀ r < L, forcing w start offset c r = 0)
    (hne : combination w start offset c 0 ≠ 0) :
    ∃ β : ℤ, β ≠ 0 ∧
      combination w start offset c 0 =
        (commonFactor w : ℤ) * 2 ^ totalIncrement w start offset L * β ∧
      combination w start offset c L = (commonFactor w : ℤ) * 3 ^ L * β := by
  have he := homogeneous_endpoints w start offset c hd hpos L hzero
  obtain ⟨α, hα, hstart, hend⟩ :=
    CyclotomicZeroForcing.nonzero_coprime_common_factor
      ((2 : ℤ) ^ totalIncrement w start offset L) ((3 : ℤ) ^ L)
      (combination w start offset c 0) (combination w start offset c L)
      (CyclotomicZeroForcing.two_three_powers_coprime _ _) he hne
  have hK2 : Nat.Coprime (commonFactor w) (2 ^ totalIncrement w start offset L) := by
    have h2 : Nat.Coprime 2 (commonFactor w) :=
      Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _)
        (cycleDenominatorNat_coprime_two w hd)
    exact h2.symm.pow_right _
  have hKalpha : commonFactor w ∣ α.natAbs := by
    apply hK2.dvd_of_dvd_mul_left
    have hdiv := Int.natCast_dvd.mp (commonFactor_dvd_combination w start offset c hd 0)
    rw [hstart, Int.natAbs_mul, Int.natAbs_pow] at hdiv
    simpa using hdiv
  obtain ⟨β, hβ⟩ := Int.natCast_dvd.mpr hKalpha
  have hβne : β ≠ 0 := by
    intro hz
    apply hα
    simpa [hz] using hβ
  refine ⟨β, hβne, ?_, ?_⟩
  · rw [hstart, hβ]
    ring
  · rw [hend, hβ]
    ring

/-- Quantitative constraints on the actual reduced denominator at both endpoints. -/
theorem denominator_bounds (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hzero : ∀ r < L, forcing w start offset c r = 0)
    (hne : combination w start offset c 0 ≠ 0) :
    cycleDenominatorNat w * 2 ^ totalIncrement w start offset L ≤
      (cycleRoot w).den * (combination w start offset c 0).natAbs ∧
    cycleDenominatorNat w * 3 ^ L ≤
      (cycleRoot w).den * (combination w start offset c L).natAbs := by
  obtain ⟨β, hβ, hstart, hend⟩ := actual_common_factor w start offset c hd hpos L hzero hne
  have hb : 1 ≤ β.natAbs := Int.natAbs_pos.mpr hβ
  have hsabs : (combination w start offset c 0).natAbs =
      commonFactor w * 2 ^ totalIncrement w start offset L * β.natAbs := by
    rw [hstart]
    norm_num [Int.natAbs_mul, Int.natAbs_pow]
  have heabs : (combination w start offset c L).natAbs =
      commonFactor w * 3 ^ L * β.natAbs := by
    rw [hend]
    norm_num [Int.natAbs_mul, Int.natAbs_pow]
  constructor
  · calc
      _ = (cycleRoot w).den * (commonFactor w * 2 ^ totalIncrement w start offset L) := by
        rw [denominator_factor w hd]
        ring
      _ ≤ _ := by
        rw [hsabs]
        have hm : commonFactor w * 2 ^ totalIncrement w start offset L ≤
            commonFactor w * 2 ^ totalIncrement w start offset L * β.natAbs := by
          simpa only [Nat.mul_one] using
            (Nat.mul_le_mul_left (commonFactor w * 2 ^ totalIncrement w start offset L) hb)
        exact Nat.mul_le_mul_left _ hm
  · calc
      _ = (cycleRoot w).den * (commonFactor w * 3 ^ L) := by
        rw [denominator_factor w hd]
        ring
      _ ≤ _ := by
        rw [heabs]
        have hm : commonFactor w * 3 ^ L ≤ commonFactor w * 3 ^ L * β.natAbs := by
          simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (commonFactor w * 3 ^ L) hb)
        exact Nat.mul_le_mul_left _ hm

/-- A nonzero dyadically normalized combination below D is an explicit cycle certificate. -/
theorem certificate_of_start_bound (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hzero : ∀ r < L, forcing w start offset c r = 0)
    (hne : combination w start offset c 0 ≠ 0)
    (hsmall : (combination w start offset c 0).natAbs <
      cycleDenominatorNat w * 2 ^ totalIncrement w start offset L) :
    CycleWordCertificate w := by
  obtain ⟨β, hβ, hstart, _⟩ := actual_common_factor w start offset c hd hpos L hzero hne
  let α : ℤ := (commonFactor w : ℤ) * β
  have hα : α ≠ 0 := by
    intro hz
    apply hne
    calc
      combination w start offset c 0 = (2 : ℤ) ^ totalIncrement w start offset L * α := by
        rw [hstart]
        dsimp [α]
        ring
      _ = 0 := by rw [hz, mul_zero]
  have hsabs : (combination w start offset c 0).natAbs =
      2 ^ totalIncrement w start offset L * α.natAbs := by
    have hh : combination w start offset c 0 =
        (2 : ℤ) ^ totalIncrement w start offset L * α := by
      rw [hstart]
      dsimp [α]
      ring
    rw [hh]
    norm_num [Int.natAbs_mul, Int.natAbs_pow]
  have habound : α.natAbs < cycleDenominatorNat w := by
    rw [hsabs, Nat.mul_comm (cycleDenominatorNat w)] at hsmall
    exact (Nat.mul_lt_mul_left (by positivity)).mp hsmall
  apply CycleWordCertificate.smallMultiple (cycleDenominatorNat w) α (dvd_refl _) _ hα habound
  intro hdvd
  have hK : commonFactor w = cycleDenominatorNat w := by
    exact Nat.gcd_eq_left hdvd
  exact ⟨β, by dsimp [α]; rw [hK]⟩

/-- The terminal ternary normalization supplies the companion certificate. -/
theorem certificate_of_end_bound (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hzero : ∀ r < L, forcing w start offset c r = 0)
    (hne : combination w start offset c 0 ≠ 0)
    (hsmall : (combination w start offset c L).natAbs < cycleDenominatorNat w * 3 ^ L) :
    CycleWordCertificate w := by
  obtain ⟨β, hβ, hstart, hend⟩ := actual_common_factor w start offset c hd hpos L hzero hne
  let α : ℤ := (commonFactor w : ℤ) * β
  have hα : α ≠ 0 := by
    intro hz
    apply hne
    calc
      combination w start offset c 0 = (2 : ℤ) ^ totalIncrement w start offset L * α := by
        rw [hstart]
        dsimp [α]
        ring
      _ = 0 := by rw [hz, mul_zero]
  have heabs : (combination w start offset c L).natAbs = 3 ^ L * α.natAbs := by
    have hh : combination w start offset c L = (3 : ℤ) ^ L * α := by
      rw [hend]
      dsimp [α]
      ring
    rw [hh]
    norm_num [Int.natAbs_mul, Int.natAbs_pow]
  have habound : α.natAbs < cycleDenominatorNat w := by
    rw [heabs, Nat.mul_comm (cycleDenominatorNat w)] at hsmall
    exact (Nat.mul_lt_mul_left (by positivity)).mp hsmall
  apply CycleWordCertificate.smallMultiple (cycleDenominatorNat w) α (dvd_refl _) _ hα habound
  intro hdvd
  have hK : commonFactor w = cycleDenominatorNat w := Nat.gcd_eq_left hdvd
  exact ⟨β, by dsimp [α]; rw [hK]⟩


/-- Executable exact cancellation test on the finite stretch. -/
def zeroCheck (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (L : ℕ) : Bool :=
  (List.range L).all (fun r => decide (forcing w start offset c r = 0))

/-- A true result supplies the explicit dyadic small-multiple certificate below. -/
def startCheck (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (L : ℕ) : Bool :=
  zeroCheck w start offset c L &&
    (decide (combination w start offset c 0 ≠ 0) &&
      decide ((combination w start offset c 0).natAbs <
        cycleDenominatorNat w * 2 ^ totalIncrement w start offset L))

def endCheck (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (L : ℕ) : Bool :=
  zeroCheck w start offset c L &&
    (decide (combination w start offset c 0 ≠ 0) &&
      decide ((combination w start offset c L).natAbs < cycleDenominatorNat w * 3 ^ L))

theorem startCheck_sound (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hc : startCheck w start offset c L = true) :
    CycleWordCertificate w := by
  have h : (∀ r ∈ List.range L, forcing w start offset c r = 0) ∧
      combination w start offset c 0 ≠ 0 ∧
      (combination w start offset c 0).natAbs <
        cycleDenominatorNat w * 2 ^ totalIncrement w start offset L := by
    simpa [startCheck, zeroCheck, List.all_eq_true] using hc
  exact certificate_of_start_bound w start offset c hd hpos L
    (fun r hr => h.1 r (List.mem_range.mpr hr)) h.2.1 h.2.2

theorem endCheck_sound (w : List ℕ) (start : J → Fin w.length)
    (offset c : J → ℤ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (L : ℕ)
    (hc : endCheck w start offset c L = true) :
    CycleWordCertificate w := by
  have h : (∀ r ∈ List.range L, forcing w start offset c r = 0) ∧
      combination w start offset c 0 ≠ 0 ∧
      (combination w start offset c L).natAbs < cycleDenominatorNat w * 3 ^ L := by
    simpa [endCheck, zeroCheck, List.all_eq_true] using hc
  exact certificate_of_end_bound w start offset c hd hpos L
    (fun r hr => h.1 r (List.mem_range.mpr hr)) h.2.1 h.2.2

end Family

/-- The gcd gives the actual block dimensions, without a coprime-shape assumption. -/
theorem canonical_shape (w : List ℕ) :
    Nat.gcd w.length w.sum * (w.length / Nat.gcd w.length w.sum) = w.length ∧
    Nat.gcd w.length w.sum * (w.sum / Nat.gcd w.length w.sum) = w.sum := by
  constructor
  · simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_left w.length w.sum))
  · simpa only [Nat.mul_comm] using (Nat.div_mul_cancel (Nat.gcd_dvd_right w.length w.sum))

/-- The fully word-derived gcd-block check. Empty words return false. -/
def canonicalStartCheck (w : List ℕ) (c : Fin (Nat.gcd w.length w.sum) → ℤ)
    (L : ℕ) : Bool :=
  if hw : 0 < w.length then
    let g := Nat.gcd w.length w.sum
    letI : Nonempty (Fin g) := ⟨⟨0, Nat.gcd_pos_of_pos_left _ hw⟩⟩
    startCheck w
      (blockStarts w ⟨0, hw⟩ (w.length / g) g)
      (blockOffsets w ⟨0, hw⟩ (w.length / g) (w.sum / g) g) c L
  else false

def canonicalEndCheck (w : List ℕ) (c : Fin (Nat.gcd w.length w.sum) → ℤ)
    (L : ℕ) : Bool :=
  if hw : 0 < w.length then
    let g := Nat.gcd w.length w.sum
    letI : Nonempty (Fin g) := ⟨⟨0, Nat.gcd_pos_of_pos_left _ hw⟩⟩
    endCheck w
      (blockStarts w ⟨0, hw⟩ (w.length / g) g)
      (blockOffsets w ⟨0, hw⟩ (w.length / g) (w.sum / g) g) c L
  else false

theorem canonicalStartCheck_sound (w : List ℕ)
    (c : Fin (Nat.gcd w.length w.sum) → ℤ) (L : ℕ)
    (hd : 0 < cycleDenominator w) (hpos : ∀ a ∈ w, 0 < a)
    (hc : canonicalStartCheck w c L = true) : CycleWordCertificate w := by
  have hw : 0 < w.length := by
    by_contra! hh
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz, cycleDenominator] at hd
  let g := Nat.gcd w.length w.sum
  let : Nonempty (Fin g) := ⟨⟨0, Nat.gcd_pos_of_pos_left _ hw⟩⟩
  have hr : startCheck w
      (blockStarts w ⟨0, hw⟩ (w.length / g) g)
      (blockOffsets w ⟨0, hw⟩ (w.length / g) (w.sum / g) g) c L = true := by
    simpa only [canonicalStartCheck, dite_eq_left hw] using hc
  exact startCheck_sound w _ _ c hd hpos L hr

theorem canonicalEndCheck_sound (w : List ℕ)
    (c : Fin (Nat.gcd w.length w.sum) → ℤ) (L : ℕ)
    (hd : 0 < cycleDenominator w) (hpos : ∀ a ∈ w, 0 < a)
    (hc : canonicalEndCheck w c L = true) : CycleWordCertificate w := by
  have hw : 0 < w.length := by
    by_contra! hh
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz, cycleDenominator] at hd
  let g := Nat.gcd w.length w.sum
  let : Nonempty (Fin g) := ⟨⟨0, Nat.gcd_pos_of_pos_left _ hw⟩⟩
  have hr : endCheck w
      (blockStarts w ⟨0, hw⟩ (w.length / g) g)
      (blockOffsets w ⟨0, hw⟩ (w.length / g) (w.sum / g) g) c L = true := by
    simpa only [canonicalEndCheck, dite_eq_left hw] using hc
  exact endCheck_sound w _ _ c hd hpos L hr

namespace Example

/-- A positive noncoprime word inside length<sum<2*length. -/
def word : List ℕ :=
  [3,2,2,1,1, 2,2,2,2,1, 3,1,2,2,1, 2,3,1,2,1]

def coeff : Fin 4 → ℤ := ![1,1,-1,-1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- A kernel-checked success using a four-term cancellation. -/
theorem check : canonicalStartCheck word coeff 3 = true := by decide

/-- The four selected exponent prefixes are all different; a matching pair is not supplied. -/
theorem shape_and_distinct_prefixes :
    Nat.gcd word.length word.sum = 4 ∧ word.length < word.sum ∧
    word.sum < 2 * word.length ∧
    Function.Injective (fun j : Fin 4 => (word.rotate (j.val * 5)).take 3) := by decide

theorem nonintegral : (cycleRoot word).den ≠ 1 := by
  have hd : 0 < cycleDenominator word := by decide
  exact (canonicalStartCheck_sound word coeff 3 hd (by decide) check).not_integral hd

end Example


#print axioms denominator_factor
#print axioms phaseNumerator_factor
#print axioms combination_recurrence
#print axioms actual_common_factor
#print axioms denominator_bounds
#print axioms certificate_of_start_bound
#print axioms startCheck_sound
#print axioms endCheck_sound
#print axioms canonicalStartCheck_sound
#print axioms canonicalEndCheck_sound
#print axioms Example.nonintegral
#print axioms certificate_of_end_bound

end CollatzConjecture.ActualBlockCertificates
