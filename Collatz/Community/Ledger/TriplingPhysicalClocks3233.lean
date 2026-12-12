import Collatz.Community.Ledger.TriplingSignedPairsClock35

/-! # Two physical comparisons from the prefixes at clocks 33 and 32

The ordinary blocks F = HOHHH and G = OH may be applied in either order on
the displayed progressions. FG and GF meet after seven steps; FGG and GGF
meet after nine. They join the earlier endpoints of the clock at 3645 to
the argument supplied by S17. Each conclusion retains the original k and r.
-/

namespace CollatzConjecture.TriplingPhysicalClocks3233

open private Clock affine halve odd_upper from Collatz.Community.Ledger.TriplingSignedPairsClock35

private theorem clock_quotient (h k r : ℕ) (clock : 243*(5+144*k)+1=2^(h+4)*r) :
    76+2187*k=2^h*r := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<16)
  calc
    16*(76+2187*k) = 243*(5+144*k)+1 := by ring
    _ = 2^(h+4)*r := clock
    _ = 16*(2^h*r) := by ring

private theorem odd_entry (z v : ℕ) (shape : 81*z=2*v+5) : Odd z := by
  have h := congrArg (fun a : ℕ => a%2) shape
  change (81*z)%2=(2*v+5)%2 at h
  rw [Nat.add_mod, Nat.mul_mod 81 z, Nat.mul_mod 2 v] at h
  norm_num at h
  exact Nat.odd_iff.mpr h

private theorem entry_unit (k : ℕ) : ¬3 ∣ 1+27*k := by omega

private theorem cofactor_unit (k r b : ℕ) (shape : 76+2187*k=b*r) : ¬3 ∣ r := by
  intro bad
  have d : 3 ∣ b*r := dvd_mul_of_dvd_right bad _
  rw [← shape] at d
  clear shape bad
  omega

private theorem phase_guards (r q c : ℕ) (phase : r%q=c) (even : 2 ∣ q)
    (odd : c%2=1) : 0<r ∧ Odd r := by
  have h := congrArg (fun a : ℕ => a%2) phase
  rw [Nat.mod_mod_of_dvd _ even, odd] at h
  exact ⟨by clear phase even odd; omega, Nat.odd_iff.mpr h⟩

section
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem halves (h r : ℕ) : P (2^h*r) ↔ P r := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2^(h+1)*r=2*(2^h*r) by ring]
    exact (halve hp _).trans ih

/-- The two composite words have the same endpoint and odd-step count. -/
private theorem block_join (j o delta a : ℕ) (phase : a%2^j=10)
    (low : Clock j o 10 1) (high : Clock j o (10+delta) 1) :
    P (a+delta) ↔ P a := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ, a=10+2^j*v := by
    refine ⟨a/2^j, ?_⟩
    have shape := Nat.mod_add_div a (2^j)
    rwa [phase, eq_comm] at shape
  rw [hv, show 10+2^j*v+delta=(10+delta)+2^j*v by ring]
  exact (affine hp j o (10+delta) 1 v high).trans (affine hp j o 10 1 v low).symm

/-- Use one prefix of the accepted 3645 clock and join its endpoint at the same cofactor. -/
private theorem from_prefix
    (s10 : TriplingSignedPairsClock35.Scale P 10)
    (s17 : TriplingSignedPairsClock35.Scale P 17)
    (h delta k r : ℕ) (guards : 0<r ∧ Odd r)
    (quotient : 76+2187*k=2^(h+1)*r) (word : Clock (h+1) 12 3645 (1+delta))
    (join : P ((1+3^18*r)+delta) ↔ P (1+3^18*r)) :
    (P (5+144*k) ↔ P r) ∧ (P (10+288*k) ↔ P (9*(10+288*k)-1)) := by
  let z := 1+27*k
  have hz : 81*z=2^(h+1)*r+5 := by rw [← quotient]; dsimp [z]; ring
  have zpos : 0<z := by dsimp [z]; positivity
  have zodd : Odd z := odd_entry z (2^h*r) (by rw [hz]; ring)
  have zunit : ¬3 ∣ z := entry_unit k
  have runit := cofactor_unit k r _ quotient
  have entry : P (5+144*k) ↔ P z := by
    simpa [z, ← Nat.mul_assoc] using affine hp 4 1 5 1 (9*k) (by decide +kernel)
  have start : 3^10*z=3645+2^(h+1)*(3^6*r) := by
    calc
      3^10*z = 3^6*(81*z) := by ring
      _ = 3645+2^(h+1)*(3^6*r) := by rw [hz]; ring
  have endpoint : P (3^10*z) ↔ P ((1+3^18*r)+delta) := by
    rw [start, show (1+3^18*r)+delta=(1+delta)+3^12*(3^6*r) by ring]
    exact affine hp (h+1) 12 3645 (1+delta) (3^6*r) word
  have bridge : P (1+3^18*r) ↔ P (3^17*r) := by
    rw [show 1+3^18*r=3*(3^17*r)+1 by ring]
    exact odd_upper hp _ (((by decide : Odd (3:ℕ)).pow).mul guards.2)
  have pair := entry.trans ((s10 z zpos zodd zunit).symm.trans
    (endpoint.trans (join.trans (bridge.trans (s17 r guards.1 guards.2 runit)))))
  have lower : P (10+288*k) ↔ P (5+144*k) := by
    rw [show 10+288*k=2*(5+144*k) by ring]
    exact halve hp _
  have upper := affine hp 5 3 89 76 (81*k) (by decide +kernel)
  have upper_start : 9*(10+288*k)-1=89+2^5*(81*k) := by
    rw [show 9*(10+288*k)=(89+2^5*(81*k))+1 by ring, Nat.add_sub_cancel]
  have upper_end : 76+3^3*(81*k)=2^(h+1)*r := by rw [← quotient]; ring
  have upper_label : P (9*(10+288*k)-1) ↔ P r := by
    rw [upper_start]
    rw [upper_end] at upper
    exact upper.trans (halves hp (h+1) r)
  exact ⟨pair, lower.trans (pair.trans upper_label.symm)⟩

end

/-- FG and GF supply the physical comparison at clock 33 on the phase 65 modulo 128. -/
theorem physical33_phase65
    {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s10 : TriplingSignedPairsClock35.Scale P 10)
    (s17 : TriplingSignedPairsClock35.Scale P 17)
    (k r : ℕ)
    (clock : 243 * (5 + 144*k) + 1 = 2^33 * r)
    (phase : r % 128 = 65) :
    (P (5 + 144*k) ↔ P r) ∧
    (P (10 + 288*k) ↔ P (9*(10 + 288*k)-1)) := by
  have guards := phase_guards r 128 65 phase (by decide) (by decide)
  have shifted : (1+3^18*r)%128=10 := by rw [Nat.add_mod, Nat.mul_mod, phase]; decide
  exact from_prefix hp s10 s17 28 3 k r guards (clock_quotient 29 k r clock) (by decide +kernel)
    (block_join hp 7 2 3 _ shifted (by decide +kernel) (by decide +kernel))

/-- FGG and GGF supply the physical comparison at clock 32 on the phase 193 modulo 512. -/
theorem physical32_phase193
    {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s10 : TriplingSignedPairsClock35.Scale P 10)
    (s17 : TriplingSignedPairsClock35.Scale P 17)
    (k r : ℕ)
    (clock : 243 * (5 + 144*k) + 1 = 2^32 * r)
    (phase : r % 512 = 193) :
    (P (5 + 144*k) ↔ P r) ∧
    (P (10 + 288*k) ↔ P (9*(10 + 288*k)-1)) := by
  have guards := phase_guards r 512 193 phase (by decide) (by decide)
  have shifted : (1+3^18*r)%512=10 := by rw [Nat.add_mod, Nat.mul_mod, phase]; decide
  exact from_prefix hp s10 s17 27 7 k r guards (clock_quotient 28 k r clock) (by decide +kernel)
    (block_join hp 9 3 7 _ shifted (by decide +kernel) (by decide +kernel))

#print axioms physical33_phase65
#print axioms physical32_phase193

end CollatzConjecture.TriplingPhysicalClocks3233
