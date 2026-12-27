import Collatz.Community.Ledger.NativeEligibleNoImage

/-!
# Pointwise eligibility of an affine helper, reduced to arithmetic

For a buyer `A+S*z` and a helper `a+s*z`, `NativeProfileFlow.Ready A S a s`
(eligibility at every `z`) is equivalent to:
`a ≡ 2098 (mod 2304)`, `2304 ∣ s`, `a < 2^30*A`, `s ≤ 2^30*S`,
`gcd(s, 9437184) ∤ 6010930 - a` (Raised is avoided at every `z`), and `Floor LowDonors`
at every point. All conditions except the last are decided by the points `z = 0, 1`
together with the one `z = 2^30*A`, and the last one forces the two point
checks `Floor LowDonors a` and `Floor LowDonors (a+s)`.
-/

namespace CollatzConjecture.NativeReadyAffine
open NativeProfileFlow (Ready Eligible)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

/-- The linear-congruence test for hitting the `9437184` Raised class. -/
def RaisedHit (a s : ℕ) : Prop := ((Nat.gcd s 9437184 : ℕ) : ℤ) ∣ (6010930 - (a : ℤ))

theorem raised_hit {a s : ℕ} (h : RaisedHit a s) : ∃ z : ℕ, (a + s*z) % 9437184 = 6010930 := by
  obtain ⟨k, hk⟩ := h
  have bez := Nat.gcd_eq_gcd_ab s 9437184
  set x := Nat.gcdA s 9437184
  set y := Nat.gcdB s 9437184
  have hnn : 0 ≤ (x*k) % 9437184 := Int.emod_nonneg _ (by norm_num)
  refine ⟨((x*k) % 9437184).toNat, ?_⟩
  have hz : ((((x*k) % 9437184).toNat : ℕ) : ℤ) = (x*k) % 9437184 := Int.toNat_of_nonneg hnn
  have key : ((a : ℤ) + s * ((x*k) % 9437184)) % 9437184 = 6010930 := by
    have m1 : ((a : ℤ) + s * ((x*k) % 9437184)) % 9437184 = ((a : ℤ) + s * (x*k)) % 9437184 := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod,
        ← Int.add_emod]
    rw [m1]
    have e : (a : ℤ) + s * (x*k) = 6010930 + 9437184 * (-(y*k)) := by
      have : (s : ℤ) * x = (Nat.gcd s 9437184 : ℤ) - 9437184 * y := by rw [bez]; ring
      calc (a : ℤ) + s * (x*k) = a + ((s:ℤ) * x) * k := by ring
        _ = a + ((Nat.gcd s 9437184 : ℤ) - 9437184 * y) * k := by rw [this]
        _ = a + (Nat.gcd s 9437184 : ℤ) * k - 9437184 * y * k := by ring
        _ = 6010930 + 9437184 * (-(y*k)) := by rw [← hk]; ring
    rw [e, Int.add_mul_emod_self_left]
    norm_num
  have : (((a + s * ((x*k) % 9437184).toNat) % 9437184 : ℕ) : ℤ) = 6010930 := by
    push_cast
    rw [hz]
    exact key
  exact_mod_cast this

theorem not_raised_hit {a s : ℕ} (h : ¬RaisedHit a s) (z : ℕ) : (a + s*z) % 9437184 ≠ 6010930 := by
  intro e
  apply h
  unfold RaisedHit
  have hM : (9437184 : ℤ) ∣ ((a : ℤ) + s*z) - 6010930 := by
    have : (((a + s*z) % 9437184 : ℕ) : ℤ) = 6010930 := by exact_mod_cast e
    push_cast at this
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, this]
    norm_num
  have g1 : ((Nat.gcd s 9437184 : ℕ) : ℤ) ∣ 9437184 := by exact_mod_cast Nat.gcd_dvd_right s 9437184
  have g2 : ((Nat.gcd s 9437184 : ℕ) : ℤ) ∣ (s : ℤ) := by exact_mod_cast Nat.gcd_dvd_left s 9437184
  have h3 := dvd_trans g1 hM
  have h4 : ((Nat.gcd s 9437184 : ℕ) : ℤ) ∣ (s : ℤ) * z := dvd_mul_of_dvd_left g2 _
  have : (6010930 : ℤ) - a = (s : ℤ) * z - (((a : ℤ) + s*z) - 6010930) := by ring
  rw [this]
  exact dvd_sub h4 h3

theorem slope_bound {A S a s : ℕ} (h : ∀ z, a + s*z < 2^30*(A + S*z)) : s ≤ 2^30*S := by
  by_contra hs
  replace hs := Nat.lt_of_not_le hs
  have h1 := h (2^30*A)
  have h2 : (2^30*S + 1) * (2^30*A) ≤ s * (2^30*A) := Nat.mul_le_mul_right _ hs
  have h3 : 2^30*(A + S*(2^30*A)) = (2^30*S + 1) * (2^30*A) := by ring
  omega

/-- Eligibility at every point, reduced to residues, the two size bounds,
the Raised congruence and Floor membership. -/
theorem ready_iff (A S a s : ℕ) : Ready A S a s ↔
    a % 2304 = 2098 ∧ s % 2304 = 0 ∧ a < 2^30*A ∧ s ≤ 2^30*S ∧ ¬RaisedHit a s ∧
      ∀ z, Floor LowDonors (a + s*z) := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
    refine ⟨h0.2.1, by have := h0.2.1; have := h1.2.1; omega, h0.2.2.2, slope_bound fun z => (h z).2.2.2, ?_, fun z => (h z).1⟩
    intro hit
    obtain ⟨z, hz⟩ := raised_hit hit
    exact (h z).2.2.1 (Or.inr (Or.inr (Or.inr hz)))
  · rintro ⟨ha, hs, hA, hS, hr, hf⟩ z
    have mz : (s*z) % 2304 = 0 := by rw [Nat.mul_mod, hs]; simp
    have lt : a + s*z < 2^30*(A + S*z) := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le hA (Nat.mul_le_mul_right _ hS)
    have nr := not_raised_hit hr z
    refine ⟨hf z, by omega, ?_, lt⟩
    unfold Row314OwnThreeFourFive.Raised
    omega

/-- The two necessary point checks. -/
theorem ready_two_points {A S a s : ℕ} (h : Ready A S a s) :
    Floor LowDonors a ∧ Floor LowDonors (a + s) := by
  have h0 := (h 0).1
  have h1 := (h 1).1
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
  exact ⟨h0, h1⟩

/-- At each point the Floor witness is a genuine LowDonors donor or the 127/226 ray
(no Image disjunct). -/
theorem ready_sources {A S a s : ℕ} (h : Ready A S a s) (z : ℕ) :
    LowDonors (a + s*z) ∨ NativeEligibleNoImage.Ray127 (a + s*z) :=
  NativeEligibleNoImage.ready_source h z

end CollatzConjecture.NativeReadyAffine
