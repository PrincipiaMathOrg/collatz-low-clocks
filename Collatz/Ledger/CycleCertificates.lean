import Collatz.Ledger.CycleRealization
import Collatz.Ledger.CycleSuffix

/-!
# Arithmetic certificates for cycle exclusion

A divisor of the cycle denominator can certify nonintegrality by a nonzero
numerator residue. More generally, a consequence of numerator divisibility
can certify nonintegrality if it gives a nonzero multiple smaller in absolute
value than its divisor. The universal supply of certificates is a hypothesis.
-/

namespace CollatzConjecture

/-- The arithmetic conditions needed by the certificate reduction. -/
structure CycleWordCandidate (w : List ℕ) : Prop where
  length_ge_five : 5 ≤ w.length
  positive_exponents : ∀ a ∈ w, 0 < a
  length_lt_sum : w.length < w.sum
  sum_lt_twice_length : w.sum < 2 * w.length
  one_mem : 1 ∈ w
  denominator_pos : 0 < cycleDenominator w
  numerator_ne_denominator : wordNumerator w ≠ cycleDenominatorNat w

/-- A pointwise certificate refuting divisibility of the cycle numerator by
the cycle denominator. The second constructor accepts a divisibility consequence
from another argument, with a signed witness and a strict size bound. -/
inductive CycleWordCertificate (w : List ℕ) : Prop where
  | residue (m : ℕ) (hdiv : m ∣ cycleDenominatorNat w)
      (hres : wordNumerator w % m ≠ 0)
  | smallMultiple (m : ℕ) (x : ℤ) (hdiv : m ∣ cycleDenominatorNat w)
      (hforce : cycleDenominatorNat w ∣ wordNumerator w → (m : ℤ) ∣ x)
      (hne : x ≠ 0) (hbound : x.natAbs < m)

theorem CycleWordCertificate.not_dvd {w : List ℕ} (hcert : CycleWordCertificate w) :
    ¬ cycleDenominatorNat w ∣ wordNumerator w := by
  intro hd
  cases hcert with
  | residue m hdiv hres =>
    exact hres (Nat.mod_eq_zero_of_dvd (hdiv.trans hd))
  | smallMultiple m x _ hforce hne hbound =>
    obtain ⟨a, ha⟩ := hforce hd
    have hdiv : m ∣ x.natAbs := ⟨a.natAbs, by rw [ha, Int.natAbs_mul]; rfl⟩
    exact (not_le_of_gt hbound) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv)

theorem CycleWordCertificate.not_integral {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hcert : CycleWordCertificate w) : (cycleRoot w).den ≠ 1 :=
  fun hi => hcert.not_dvd ((cycleRoot_den_eq_one_iff_dvd w hd).mp hi)

theorem cycleWordCertificate_iff_not_dvd (w : List ℕ) :
    CycleWordCertificate w ↔ ¬ cycleDenominatorNat w ∣ wordNumerator w :=
  ⟨CycleWordCertificate.not_dvd, fun h =>
    CycleWordCertificate.residue _ (dvd_refl _) fun hz => h (Nat.dvd_of_mod_eq_zero hz)⟩

/-- The gcd criterion records the exact reach of the certificate interface.
An explicit witness can be checked without first evaluating the gcd. -/
theorem cycleWordCertificate_iff_gcd_lt_denominator (w : List ℕ)
    (hd : 0 < cycleDenominator w) :
    CycleWordCertificate w ↔ Nat.gcd (cycleDenominatorNat w) (wordNumerator w) <
      cycleDenominatorNat w := by
  rw [cycleWordCertificate_iff_not_dvd]
  have hcast := cycleDenominatorNat_cast w hd
  have hpos : 0 < cycleDenominatorNat w := by omega
  constructor
  · intro hn
    have hle := Nat.le_of_dvd hpos
      (Nat.gcd_dvd_left (cycleDenominatorNat w) (wordNumerator w))
    exact lt_of_le_of_ne hle fun he => hn (Nat.gcd_eq_left_iff_dvd.mp he)
  · intro hlt hdiv
    rw [Nat.gcd_eq_left hdiv] at hlt
    exact (Nat.lt_irrefl _) hlt

/-- A signed witness in the numerator and denominator ideal suffices once its
absolute value is nonzero and strictly smaller than the denominator. -/
theorem cycleWordCertificate_of_small_gcd_multiple {w : List ℕ} {x : ℤ}
    (hg : (↑(Nat.gcd (cycleDenominatorNat w) (wordNumerator w)) : ℤ) ∣ x)
    (hne : x ≠ 0) (hbound : x.natAbs < cycleDenominatorNat w) :
    CycleWordCertificate w := by
  apply CycleWordCertificate.smallMultiple (cycleDenominatorNat w) x (dvd_refl _) _ hne hbound
  intro hdiv
  simpa only [Nat.gcd_eq_left hdiv] using hg

/-- A known nonzero residue of a scaled numerator is a certificate even if the
scale is not a unit modulo the testing divisor. -/
theorem cycleWordCertificate_of_scaled_residue {w : List ℕ} {m c r : ℕ}
    (hdiv : m ∣ cycleDenominatorNat w)
    (hmod : c * wordNumerator w ≡ r [MOD m]) (hr : 0 < r) (hrm : r < m) :
    CycleWordCertificate w := by
  apply CycleWordCertificate.residue m hdiv
  intro hn
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hn
  have hmul : m ∣ c * wordNumerator w := ⟨c * k, by rw [hk]; ring⟩
  have heq : c * wordNumerator w % m = r % m := hmod
  rw [Nat.mod_eq_zero_of_dvd hmul, Nat.mod_eq_of_lt hrm] at heq
  omega

/-- A reference completion with a known zero residue allows the common prefix
to be removed from the certificate check. Only the suffix lengths need agree. -/
theorem cycleWordCertificate_of_suffix_residue {p u v : List ℕ} {m : ℕ}
    (hlen : u.length = v.length) (hcop : Nat.Coprime m 2)
    (hdiv : m ∣ cycleDenominatorNat (p ++ u))
    (href : m ∣ wordNumerator (p ++ v))
    (hres : wordNumerator u % m ≠ wordNumerator v % m) :
    CycleWordCertificate (p ++ u) :=
  CycleWordCertificate.residue m hdiv fun hz =>
    hres (wordNumerator_suffix_modEq hlen hcop (Nat.dvd_of_mod_eq_zero hz) href)

/-- If the full numerator vanishes modulo a denominator factor, the two complementary
arc numerators vanish together modulo that factor. -/
theorem complementary_wordNumerator_dvd_iff {u v : List ℕ} {m : ℕ}
    (hd : 0 < cycleDenominator (u ++ v)) (hm : m ∣ cycleDenominatorNat (u ++ v))
    (hfull : m ∣ wordNumerator (u ++ v)) :
    m ∣ wordNumerator u ↔ m ∣ wordNumerator v := by
  have h₂ : Nat.Coprime m (2 ^ u.sum) :=
    (Nat.Coprime.of_dvd_left hm (cycleDenominatorNat_coprime_two (u ++ v) hd).symm).pow_right _
  have h₃ : Nat.Coprime m (3 ^ v.length) :=
    (Nat.Coprime.of_dvd_left hm (cycleDenominatorNat_coprime_three (u ++ v) hd).symm).pow_right _
  rw [wordNumerator_append] at hfull
  constructor
  · intro hu
    have ha : m ∣ 3 ^ v.length * wordNumerator u := hu.trans (dvd_mul_left _ _)
    exact h₂.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right ha).mpr hfull)
  · intro hv
    have hb : m ∣ 2 ^ u.sum * wordNumerator v := hv.trans (dvd_mul_left _ _)
    exact h₃.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left hb).mpr hfull)

/-- Testing just the two selected complementary arcs can certify nonintegrality. -/
theorem cycleWordCertificate_of_complementary_residues {u v : List ℕ} {m : ℕ}
    (hd : 0 < cycleDenominator (u ++ v)) (hm : m ∣ cycleDenominatorNat (u ++ v))
    (hres : ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator v)) :
    CycleWordCertificate (u ++ v) :=
  CycleWordCertificate.residue m hm fun hz =>
    hres (complementary_wordNumerator_dvd_iff hd hm (Nat.dvd_of_mod_eq_zero hz))

/-- An integral root forces complementary arc numerators to have the same gcd
with the cycle denominator. -/
theorem complementary_wordNumerator_gcd_eq_of_integral {u v : List ℕ}
    (hd : 0 < cycleDenominator (u ++ v)) (hroot : (cycleRoot (u ++ v)).den = 1) :
    Nat.gcd (cycleDenominatorNat (u ++ v)) (wordNumerator u) =
      Nat.gcd (cycleDenominatorNat (u ++ v)) (wordNumerator v) := by
  let D := cycleDenominatorNat (u ++ v)
  let a := Nat.gcd D (wordNumerator u)
  let b := Nat.gcd D (wordNumerator v)
  have hfull : D ∣ wordNumerator (u ++ v) := (cycleRoot_den_eq_one_iff_dvd _ hd).mp hroot
  have ha : a ∣ D := Nat.gcd_dvd_left _ _
  have hb : b ∣ D := Nat.gcd_dvd_left _ _
  change a = b
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ha ((complementary_wordNumerator_dvd_iff hd ha (ha.trans hfull)).1
      (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd hb ((complementary_wordNumerator_dvd_iff hd hb (hb.trans hfull)).2
      (Nat.gcd_dvd_right _ _))

theorem cycleRoot_eq_one_iff_numerator_eq_denominator {w : List ℕ}
    (hd : 0 < cycleDenominator w) :
    cycleRoot w = 1 ↔ wordNumerator w = cycleDenominatorNat w := by
  have hcast := cycleDenominatorNat_cast w hd
  have hpos : 0 < cycleDenominatorNat w := by omega
  have hne : (cycleDenominatorNat w : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [cycleRoot, ← hcast, Int.cast_natCast]
  constructor
  · intro he
    have hp := (div_eq_iff hne).mp he
    simp only [one_mul] at hp
    exact_mod_cast hp
  · intro he
    simp [he, hne]

/-- Certificates need only cover the proved length and sum range and can
omit the trivial fixed root. -/
theorem integralCycleWordExclusion_of_cycleWordCertificates
    (hcert : ∀ w : List ℕ, CycleWordCandidate w → CycleWordCertificate w) :
    IntegralCycleWordExclusion := by
  apply integralCycleWordExclusion_of_long_words_in_range
  intro w hlen ha hlo hhi hd hi
  by_contra hroot
  have hc : CycleWordCandidate w :=
    ⟨hlen, ha, hlo, hhi, one_mem_of_nontrivial_integral_root ha hd hi hroot, hd,
      fun he => hroot ((cycleRoot_eq_one_iff_numerator_eq_denominator hd).mpr he)⟩
  exact (hcert w hc).not_integral hd hi

theorem noNontrivialCycle_of_cycleWordCertificates
    (hcert : ∀ w : List ℕ, CycleWordCandidate w → CycleWordCertificate w) :
    NoNontrivialCycle :=
  integralCycleWordExclusion_iff_noNontrivialCycle.mp
    (integralCycleWordExclusion_of_cycleWordCertificates hcert)

#print axioms complementary_wordNumerator_dvd_iff
#print axioms cycleWordCertificate_of_complementary_residues
#print axioms complementary_wordNumerator_gcd_eq_of_integral

end CollatzConjecture
