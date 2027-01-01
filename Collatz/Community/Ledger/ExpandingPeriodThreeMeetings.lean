import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-! Ordinary shortcut meetings on the physical one-family pair and canonical
tower triples, with an arbitrary number of laps of the expanding period-three
signed cycle. All iterates and subtraction in these conclusions are natural. -/
namespace CollatzConjecture.ExpandingPeriodThreeMeetings
open Function

private theorem enterLower (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[15] (32768*z-150) = (2187*z-7) := by
  have input : (32768*z-150) = 32618 + 2^15*(1*(z-1)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[15] 32618 = 2180 by decide,
    show shortcutSlope 15 32618 = 2187 by decide]
  omega

private theorem enterUpper (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[15] (294912*z-1351) = (2187*z-10) := by
  have input : (294912*z-1351) = 293561 + 2^15*(9*(z-1)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[15] 293561 = 2177 by decide,
    show shortcutSlope 15 293561 = 243 by decide]
  omega

private theorem enterOne (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[15] (32768*z-112) = (2187*z-5) := by
  have input : (32768*z-112) = 32656 + 2^15*(1*(z-1)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[15] 32656 = 2182 by decide,
    show shortcutSlope 15 32656 = 2187 by decide]
  omega

private theorem enterThree (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[15] (98304*z-334) = (2187*z-7) := by
  have input : (98304*z-334) = 97970 + 2^15*(3*(z-1)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[15] 97970 = 2180 by decide,
    show shortcutSlope 15 97970 = 729 by decide]
  omega

private theorem enterNine (z : ℕ) (hz : 1 ≤ z) :
    shortcutStep^[15] (294912*z-1000) = (2187*z-7) := by
  have input : (294912*z-1000) = 293912 + 2^15*(9*(z-1)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[15] 293912 = 2180 by decide,
    show shortcutSlope 15 293912 = 243 by decide]
  omega

private theorem lapFive (z : ℕ) (hz : 2 ≤ z) :
    shortcutStep^[3] (8*z-5) = (9*z-5) := by
  have input : (8*z-5) = 11 + 2^3*(1*(z-2)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[3] 11 = 13 by decide,
    show shortcutSlope 3 11 = 9 by decide]
  omega

private theorem lapSeven (z : ℕ) (hz : 2 ≤ z) :
    shortcutStep^[3] (8*z-7) = (9*z-7) := by
  have input : (8*z-7) = 9 + 2^3*(1*(z-2)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[3] 9 = 11 by decide,
    show shortcutSlope 3 9 = 9 by decide]
  omega

private theorem lapTen (z : ℕ) (hz : 2 ≤ z) :
    shortcutStep^[3] (8*z-10) = (9*z-10) := by
  have input : (8*z-10) = 6 + 2^3*(1*(z-2)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[3] 6 = 8 by decide,
    show shortcutSlope 3 6 = 9 by decide]
  omega

private theorem exitLo (z : ℕ) (hz : 0 ≤ z) :
    shortcutStep^[7] (128*z+24) = (9*z+2) := by
  have input : (128*z+24) = 24 + 2^7*(1*(z-0)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[7] 24 = 2 by decide,
    show shortcutSlope 7 24 = 9 by decide]
  omega

private theorem exitHi (z : ℕ) (hz : 0 ≤ z) :
    shortcutStep^[7] (128*z+21) = (9*z+2) := by
  have input : (128*z+21) = 21 + 2^7*(1*(z-0)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[7] 21 = 2 by decide,
    show shortcutSlope 7 21 = 9 by decide]
  omega

private theorem exitFive (z : ℕ) (hz : 0 ≤ z) :
    shortcutStep^[4] (16*z+10) = (3*z+2) := by
  have input : (16*z+10) = 10 + 2^4*(1*(z-0)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[4] 10 = 2 by decide,
    show shortcutSlope 4 10 = 3 by decide]
  omega

private theorem exitSeven (z : ℕ) (hz : 0 ≤ z) :
    shortcutStep^[4] (16*z+8) = (3*z+2) := by
  have input : (16*z+8) = 8 + 2^4*(1*(z-0)) := by norm_num <;> omega
  rw [input, shortcutIterate_add_pow,
    show shortcutStep^[4] 8 = 2 by decide,
    show shortcutSlope 4 8 = 3 by decide]
  omega

private theorem physicalLoBefore (z : ℕ) :
    shortcutStep^[6] (128*z+24) = 18*z+4 := by
  rw [show 128*z+24 = 24+2^6*(2*z) by ring, shortcutIterate_add_pow,
    show shortcutStep^[6] 24 = 4 by decide,
    show shortcutSlope 6 24 = 9 by decide]
  omega

private theorem physicalHiBefore (z : ℕ) :
    shortcutStep^[6] (128*z+21) = 6*z+1 := by
  rw [show 128*z+21 = 21+2^6*(2*z) by ring, shortcutIterate_add_pow,
    show shortcutStep^[6] 21 = 1 by decide,
    show shortcutSlope 6 21 = 3 by decide]
  omega

private theorem canonicalLoBefore (z : ℕ) :
    shortcutStep^[3] (16*z+10) = 6*z+4 := by
  rw [show 16*z+10 = 10+2^3*(2*z) by ring, shortcutIterate_add_pow,
    show shortcutStep^[3] 10 = 4 by decide,
    show shortcutSlope 3 10 = 3 by decide]
  omega

private theorem canonicalHiBefore (z : ℕ) :
    shortcutStep^[3] (16*z+8) = 2*z+1 := by
  rw [show 16*z+8 = 8+2^3*(2*z) by ring, shortcutIterate_add_pow,
    show shortcutStep^[3] 8 = 1 by decide,
    show shortcutSlope 3 8 = 1 by decide]
  omega

private theorem repeat_laps {d : ℕ}
    (lap : ∀ z : ℕ, 2 ≤ z → shortcutStep^[3] (8*z-d) = 9*z-d)
    (m z : ℕ) (hz : 2 ≤ z) :
    shortcutStep^[3*m] (8^m*z-d) = 9^m*z-d := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have big : 2 ≤ 8^m*z := by
      have hp : 0 < (8:ℕ)^m := by positivity
      nlinarith
    rw [Nat.mul_succ, iterate_add_apply, pow_succ,
      show 8^m*8*z = 8*(8^m*z) by ring, lap _ big,
      show 9*(8^m*z) = 8^m*(9*z) by ring, ih (9*z) (by omega), pow_succ]
    ring_nf

private theorem pow_start (m : ℕ) : 2^(15+3*m) = 32768*8^m := by
  rw [pow_add, pow_mul]
  rfl

private theorem pow_end (m : ℕ) : 3^(7+2*m) = 9^m*2187 := by
  rw [pow_add, pow_mul]
  exact Nat.mul_comm _ _

private theorem meet_after {m u d x : ℕ} (positive : 0 < u)
    (entrance : shortcutStep^[15] x = 2187*(8^m*u)-d)
    (lap : ∀ z : ℕ, 2 ≤ z → shortcutStep^[3] (8*z-d) = 9*z-d) :
    shortcutStep^[3*m+15] x = 3^(7+2*m)*u-d := by
  rw [iterate_add_apply,entrance,
    show 2187*(8^m*u) = 8^m*(2187*u) by ring,
    repeat_laps lap m (2187*u) (by omega),pow_end]
  rw [Nat.mul_assoc]

private theorem physical_lap_values (m u B : ℕ) (hu : 0 < u)
    (parent : B = 2^(15+3*m)*u-150) :
    shortcutStep^[3*m+15] B = 3^(7+2*m)*u-7 ∧
    shortcutStep^[3*m+15] (9*B-1) = 3^(7+2*m)*u-10 := by
  let z := 8^m*u
  have zp : 0 < z := by dsimp [z]; positivity
  have form : B = 32768*z-150 := by
    rw [parent,pow_start,Nat.mul_assoc]
  have upper : 9*B-1 = 294912*z-1351 := by omega
  have lo := meet_after (m:=m) (u:=u) (x:=B) (d:=7) hu
    (by simpa only [form] using enterLower z zp) lapSeven
  have hi := meet_after (m:=m) (u:=u) (x:=9*B-1) (d:=10) hu
    (by rw [upper]; exact enterUpper z zp) lapTen
  exact ⟨lo,hi⟩

private theorem canonical_lap_values (m u c : ℕ) (hu : 0 < u)
    (cofactor : c = 2^(15+3*m)*u-111) :
    shortcutStep^[3*m+15] (c-1) = 3^(7+2*m)*u-5 ∧
    shortcutStep^[3*m+15] (3*c-1) = 3^(7+2*m)*u-7 ∧
    shortcutStep^[3*m+15] (9*c-1) = 3^(7+2*m)*u-7 := by
  let z := 8^m*u
  have zp : 0 < z := by dsimp [z]; positivity
  have form : c = 32768*z-111 := by
    rw [cofactor,pow_start,Nat.mul_assoc]
  have h1 : c-1=32768*z-112 := by omega
  have h3 : 3*c-1=98304*z-334 := by omega
  have h9 : 9*c-1=294912*z-1000 := by omega
  have one := meet_after (m:=m) (u:=u) (x:=c-1) (d:=5) hu
    (by rw [h1]; exact enterOne z zp) lapFive
  have three := meet_after (m:=m) (u:=u) (x:=3*c-1) (d:=7) hu
    (by rw [h3]; exact enterThree z zp) lapSeven
  have nine := meet_after (m:=m) (u:=u) (x:=9*c-1) (d:=7) hu
    (by rw [h9]; exact enterNine z zp) lapSeven
  exact ⟨one,three,nine⟩

theorem physical_meeting (m u B : ℕ) (hu : 0 < u)
    (parent : B = 2^(15+3*m)*u-150) (phase : 3^(7+2*m)*u % 128 = 31) :
    shortcutStep^[22+3*m] B = shortcutStep^[22+3*m] (9*B-1) := by
  obtain ⟨lo,hi⟩ := physical_lap_values m u B hu parent
  let h := 3^(7+2*m)*u / 128
  have qa : 3^(7+2*m)*u-7 = 128*h+24 := by dsimp [h]; omega
  have qb : 3^(7+2*m)*u-10 = 128*h+21 := by dsimp [h]; omega
  rw [show 22+3*m=7+(3*m+15) by omega]
  simp only [iterate_add_apply shortcutStep 7 (3*m+15), lo,hi,qa,qb,exitLo h (Nat.zero_le _),exitHi h (Nat.zero_le _)]

theorem canonical_meeting (m u c : ℕ) (hu : 0 < u)
    (cofactor : c = 2^(15+3*m)*u-111) (phase : 3^(7+2*m)*u % 16 = 15) :
    shortcutStep^[19+3*m] (c-1) = shortcutStep^[19+3*m] (3*c-1) ∧
    shortcutStep^[19+3*m] (c-1) = shortcutStep^[19+3*m] (9*c-1) := by
  obtain ⟨one,three,nine⟩ := canonical_lap_values m u c hu cofactor
  let h := 3^(7+2*m)*u / 16
  have qa : 3^(7+2*m)*u-5 = 16*h+10 := by dsimp [h]; omega
  have qb : 3^(7+2*m)*u-7 = 16*h+8 := by dsimp [h]; omega
  rw [show 19+3*m=4+(3*m+15) by omega]
  simp only [iterate_add_apply shortcutStep 4 (3*m+15),one,three,nine,qa,qb,
    exitFive h (Nat.zero_le _),exitSeven h (Nat.zero_le _),and_self]

theorem physical_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (m u B : ℕ) (hu : 0 < u) (parent : B = 2^(15+3*m)*u-150)
    (phase : 3^(7+2*m)*u % 128 = 31) : P B ↔ P (9*B-1) := by
  have meet := physical_meeting m u B hu parent phase
  exact (TriplingR3NativeAdapter.labels hp (22+3*m) B).trans
    (meet ▸ (TriplingR3NativeAdapter.labels hp (22+3*m) (9*B-1)).symm)

theorem canonical_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (m u c : ℕ) (hu : 0 < u) (cofactor : c = 2^(15+3*m)*u-111)
    (phase : 3^(7+2*m)*u % 16 = 15) :
    (P (c-1) ↔ P (3*c-1)) ∧ (P (c-1) ↔ P (9*c-1)) := by
  obtain ⟨h3,h9⟩ := canonical_meeting m u c hu cofactor phase
  have first := TriplingR3NativeAdapter.labels hp (19+3*m) (c-1)
  constructor
  · exact first.trans (h3 ▸ (TriplingR3NativeAdapter.labels hp (19+3*m) (3*c-1)).symm)
  · exact first.trans (h9 ▸ (TriplingR3NativeAdapter.labels hp (19+3*m) (9*c-1)).symm)

theorem physical_penultimate (m u B : ℕ) (hu : 0 < u)
    (parent : B = 2^(15+3*m)*u-150) (phase : 3^(7+2*m)*u % 128 = 31) :
    let h := 3^(7+2*m)*u / 128
    shortcutStep^[21+3*m] B = 18*h+4 ∧ shortcutStep^[21+3*m] (9*B-1) = 6*h+1 := by
  obtain ⟨lo,hi⟩ := physical_lap_values m u B hu parent
  let h := 3^(7+2*m)*u / 128
  have qa : 3^(7+2*m)*u-7 = 128*h+24 := by dsimp [h]; omega
  have qb : 3^(7+2*m)*u-10 = 128*h+21 := by dsimp [h]; omega
  rw [show 21+3*m=6+(3*m+15) by omega]
  simp only [iterate_add_apply shortcutStep 6 (3*m+15), lo,hi,qa,qb,physicalLoBefore,
    physicalHiBefore,h,and_self]

theorem canonical_penultimate (m u c : ℕ) (hu : 0 < u)
    (cofactor : c = 2^(15+3*m)*u-111) (phase : 3^(7+2*m)*u % 16 = 15) :
    let h := 3^(7+2*m)*u / 16
    shortcutStep^[18+3*m] (c-1) = 6*h+4 ∧ shortcutStep^[18+3*m] (3*c-1) = 2*h+1 ∧
    shortcutStep^[18+3*m] (9*c-1) = 2*h+1 := by
  obtain ⟨one,three,nine⟩ := canonical_lap_values m u c hu cofactor
  let h := 3^(7+2*m)*u / 16
  have qa : 3^(7+2*m)*u-5 = 16*h+10 := by dsimp [h]; omega
  have qb : 3^(7+2*m)*u-7 = 16*h+8 := by dsimp [h]; omega
  rw [show 18+3*m=3+(3*m+15) by omega]
  simp only [iterate_add_apply shortcutStep 3 (3*m+15),one,three,nine,qa,qb,
    canonicalLoBefore,canonicalHiBefore,h,and_self]

private theorem separated_before {n i x y : ℕ}
    (unequal : shortcutStep^[n] x ≠ shortcutStep^[n] y) (hi : i ≤ n) :
    shortcutStep^[i] x ≠ shortcutStep^[i] y := by
  intro h
  apply unequal
  rw [← Nat.sub_add_cancel hi, iterate_add_apply, h, iterate_add_apply]

theorem physical_first (m u B : ℕ) (hu : 0 < u)
    (parent : B = 2^(15+3*m)*u-150) (phase : 3^(7+2*m)*u % 128 = 31)
    (i : ℕ) (early : i < 22+3*m) :
    shortcutStep^[i] B ≠ shortcutStep^[i] (9*B-1) := by
  obtain ⟨lo,hi⟩ := physical_penultimate m u B hu parent phase
  apply separated_before (n:=21+3*m) _ (by omega)
  rw [lo,hi]
  omega

theorem canonical_first (m u c : ℕ) (hu : 0 < u)
    (cofactor : c = 2^(15+3*m)*u-111) (phase : 3^(7+2*m)*u % 16 = 15)
    (i : ℕ) (early : i < 19+3*m) :
    shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (3*c-1) ∧
    shortcutStep^[i] (c-1) ≠ shortcutStep^[i] (9*c-1) := by
  obtain ⟨one,three,nine⟩ := canonical_penultimate m u c hu cofactor phase
  constructor
  · apply separated_before (n:=18+3*m) _ (by omega)
    rw [one,three]
    omega
  · apply separated_before (n:=18+3*m) _ (by omega)
    rw [one,nine]
    omega

/-- Every lap count has a common positive phase representative below 128
for both identities. The physical and canonical starting integers differ. -/
theorem phase_witness (m : ℕ) :
    ∃ u : ℕ, 0 < u ∧ u < 128 ∧ 3^(7+2*m)*u % 128 = 31 ∧
      3^(7+2*m)*u % 16 = 15 := by
  let r := 7+2*m
  let w := 31*3^(31*r)
  have period : 3^32 ≡ 1 [MOD 128] := by decide
  have many := period.pow r
  have hp : 3^r*w ≡ 31 [MOD 128] := by
    have eq : 3^r*w = 31*(3^32)^r := by
      change 3^r*(31*3^(31*r)) = 31*(3^32)^r
      rw [←pow_mul, show 32*r=r+31*r by omega, pow_add]
      ring
    rw [eq]
    simpa using many.mul_left 31
  let u := w%128
  have reduced : u ≡ w [MOD 128] := by dsimp [u,Nat.ModEq]; simp
  have both : (3^r*u)%128 = 31 := (reduced.mul_left (3^r)).trans hp
  refine ⟨u, ?_, Nat.mod_lt _ (by decide), both, ?_⟩
  · by_contra! h
    have z : u=0 := by omega
    simp [z] at both
  · change (3^r*u)%16=15
    omega

end CollatzConjecture.ExpandingPeriodThreeMeetings
