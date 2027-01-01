import Collatz.Community.Ledger.TriplingSignedPairsClock35

/-! # Physical clock 34 at second valuation two

On this sector the first thirty steps of the clock at 3645 reach 2.
The resulting adjacent arguments reach the same label in three ordinary
steps. Both scaling laws apply to the actual positive odd ternary units.
-/

namespace CollatzConjecture.TriplingPhysicalClock34Sector

open private affine halve odd_upper from Collatz.Community.Ledger.TriplingSignedPairsClock35

private theorem clock_quotient (k r : ℕ) (clock : 243*(5+144*k)+1=2^34*r) :
    76+2187*k=2^30*r := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<16)
  calc
    16*(76+2187*k) = 243*(5+144*k)+1 := by ring
    _ = 2^34*r := clock
    _ = 16*(2^30*r) := by ring

private theorem odd_entry (z r : ℕ) (shape : 81*z=2^30*r+5) : Odd z := by
  have h := congrArg (fun a : ℕ => a%2) shape
  change (81*z)%2=(2^30*r+5)%2 at h
  rw [Nat.add_mod, Nat.mul_mod 81 z, Nat.mul_mod (2^30) r] at h
  norm_num at h
  exact Nat.odd_iff.mpr h

private theorem unit_entry (k : ℕ) : ¬3 ∣ 1+27*k := by omega

private theorem unit_cofactor (k r : ℕ) (shape : 76+2187*k=2^30*r) : ¬3 ∣ r := by
  intro bad
  have d : 3 ∣ 2^30*r := dvd_mul_of_dvd_right bad _
  rw [← shape] at d
  clear shape bad
  omega

private theorem phase_guards (r : ℕ) (h : r%8=3) : 0<r ∧ Odd r := by
  constructor
  · omega
  · rw [Nat.odd_iff]; omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem adjacent (a : ℕ) (phase : a%8=4) : P (a+1) ↔ P a := by
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, a=4+8*v := ⟨a/8, by omega⟩
  have lower := affine hp 3 1 4 2 v (by decide +kernel)
  have upper := affine hp 3 1 5 2 v (by decide +kernel)
  rw [show 4+8*v+1=5+8*v by ring]
  exact upper.trans lower.symm

/-- The whole physical clock-34 sector with second valuation two. -/
theorem physical34_mod8_three
    (s10 : TriplingSignedPairsClock35.Scale P 10)
    (s17 : TriplingSignedPairsClock35.Scale P 17)
    (k r : ℕ)
    (clock : 243*(5+144*k)+1 = 2^34*r)
    (phase : r % 8 = 3) :
    (P (5+144*k) ↔ P r) ∧
    (P (10+288*k) ↔ P (9*(10+288*k)-1)) := by
  let z := 1+27*k
  have quotient := clock_quotient k r clock
  have hz : 81*z=2^30*r+5 := by rw [← quotient]; dsimp [z]; ring
  have zpos : 0<z := by dsimp [z]; positivity
  have zodd := odd_entry z r hz
  have zunit : ¬3 ∣ z := unit_entry k
  obtain ⟨rpos, rodd⟩ := phase_guards r phase
  have runit := unit_cofactor k r quotient

  have entry : P (5+144*k) ↔ P z := by
    simpa [z, ← Nat.mul_assoc] using affine hp 4 1 5 1 (9*k) (by decide +kernel)
  have start : 3^10*z=3645+2^30*(3^6*r) := by
    calc
      3^10*z = 3^6*(81*z) := by ring
      _ = 3645+2^30*(3^6*r) := by rw [hz]; ring
  have endpoint : P (3^10*z) ↔ P (2+3^18*r) := by
    rw [start, show 3^18*r=3^12*(3^6*r) by ring]
    exact affine hp 30 12 3645 2 (3^6*r) (by decide +kernel)
  have mod8 : (1+3^18*r)%8=4 := by rw [Nat.add_mod, Nat.mul_mod, phase]; decide
  have join : P (2+3^18*r) ↔ P (1+3^18*r) := by
    rw [show 2+3^18*r=(1+3^18*r)+1 by ring]
    exact adjacent hp _ mod8
  have bridge : P (1+3^18*r) ↔ P (3^17*r) := by
    rw [show 1+3^18*r=3*(3^17*r)+1 by ring]
    exact odd_upper hp _ (((by decide : Odd (3:ℕ)).pow).mul rodd)
  have pair := entry.trans ((s10 z zpos zodd zunit).symm.trans
    (endpoint.trans (join.trans (bridge.trans (s17 r rpos rodd runit)))))

  have lower : P (10+288*k) ↔ P (5+144*k) := by
    rw [show 10+288*k=2*(5+144*k) by ring]
    exact halve hp _
  have upper := affine hp 5 3 89 76 (81*k) (by decide +kernel)
  have upper_start : 9*(10+288*k)-1=89+2^5*(81*k) := by
    rw [show 9*(10+288*k)=(89+2^5*(81*k))+1 by ring, Nat.add_sub_cancel]
  have upper_end : 76+3^3*(81*k)=2^30*r := by rw [← quotient]; ring
  have upper_label : P (9*(10+288*k)-1) ↔ P r := by
    rw [upper_start]
    rw [upper_end] at upper
    exact upper.trans (by simpa using affine hp 30 0 0 0 r (by decide +kernel))
  exact ⟨pair, lower.trans (pair.trans upper_label.symm)⟩

#print axioms physical34_mod8_three

end CollatzConjecture.TriplingPhysicalClock34Sector
