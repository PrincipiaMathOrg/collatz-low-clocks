import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS

/-!
All-parameter arithmetic and literal source support for Kolpakov's J=241
surviving family (findings n-aabb009d9d). Latest K=61371 policy retention is
NOT asserted here. The frozen old-suite survival claim is external policy
evidence; only the exact source/profile/low-five facts are proved below.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

namespace CollatzConjecture.TriplingLowFiveSourceCandidate

open TriplingProfile214ThickOriginalS

def period : ℕ := 64 * 3 ^ 59
def height (t : ℕ) : ℕ := 241 + period * t
def half (t : ℕ) : ℕ := 2 ^ (240 + period * t)
def source (t : ℕ) : ℕ := 2 ^ height t - 1
def parent (t : ℕ) : ℕ := 8 * source t + 2
def coordinate (t : ℕ) : ℕ := 27 * 2 ^ height t - 20
def index (t : ℕ) : ℕ := (half t - 1) / 9
def phaseOneNumerator (t : ℕ) : ℕ := 2 ^ 27 * coordinate t - 14914901
def complementNumerator (t : ℕ) : ℕ := 2 ^ 17 * coordinate t - 87551

theorem period_exact : period = 904344709871279008304947908288 := by decide

theorem period_multiple : period = 1458 * (period / 1458) := by decide

theorem half_mod2187 (t : ℕ) : half t % 2187 = 91 := by
  have hb : Nat.ModEq 2187 (2 ^ 240) 91 := by decide
  have hp : Nat.ModEq 2187 (2 ^ 1458) 1 := by decide
  have he : 240 + period * t = 240 + 1458 * ((period / 1458) * t) := by
    calc
      240 + period * t = 240 + (1458 * (period / 1458)) * t := by rw [← period_multiple]
      _ = _ := by ring
  change Nat.ModEq 2187 (2 ^ (240 + period * t)) 91
  rw [he, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using hb.mul (hp.pow ((period / 1458) * t))

theorem half_mod16384 (t : ℕ) : half t % 16384 = 0 := by
  have hd : 2 ^ 14 ∣ 2 ^ (240 + period * t) := pow_dvd_pow 2 (by omega)
  exact Nat.mod_eq_zero_of_dvd hd

theorem half_positive (t : ℕ) : 0 < half t := by unfold half; positivity

theorem twice_half (t : ℕ) : 2 ^ height t = 2 * half t := by
  unfold height half
  rw [show 241 + period * t = (240 + period * t) + 1 by omega, pow_succ]
  ring

theorem source_half (t : ℕ) : source t = 2 * half t - 1 := by
  unfold source
  rw [twice_half]

theorem parent_half (t : ℕ) : parent t = 16 * half t - 6 := by
  have hp := half_positive t
  unfold parent
  rw [source_half]
  omega

theorem coordinate_half (t : ℕ) : coordinate t = 54 * half t - 20 := by
  unfold coordinate
  rw [twice_half]
  congr 1
  ring

theorem index_relation (t : ℕ) : 9 * index t + 1 = half t := by
  have hp := half_positive t
  have hm := half_mod2187 t
  unfold index
  omega

theorem parent_profile (t : ℕ) : parent t = 10 + 144 * index t := by
  have hp := half_positive t
  have hk := index_relation t
  rw [parent_half]
  omega

theorem parent_admitted (t : ℕ) : parent t % 144 = 10 := by
  rw [parent_profile]
  omega

theorem physical_coordinate (t : ℕ) : 27 * parent t + 2 = 8 * coordinate t := by
  have hp := half_positive t
  rw [parent_half, coordinate_half]
  omega

theorem coordinate_mod16 (t : ℕ) : coordinate t % 16 = 12 := by
  have hm := half_mod16384 t
  have hp := half_positive t
  rw [coordinate_half]
  omega

theorem coordinate_mod243 (t : ℕ) : coordinate t % 243 = 34 := by
  have hm := half_mod2187 t
  have hp := half_positive t
  rw [coordinate_half]
  omega

theorem physical_height_two (t : ℕ) :
    ∃ w : ℕ, 0 < w ∧ w % 4 = 3 ∧ coordinate t = 2 ^ 2 * w := by
  have hp := half_positive t
  have hq := coordinate_half t
  have hm := coordinate_mod16 t
  refine ⟨coordinate t / 4, ?_, ?_, ?_⟩ <;> omega

theorem coordinate_mod729 (t : ℕ) : coordinate t % 729 = 520 := by
  have hm := half_mod2187 t
  have hp := half_positive t
  rw [coordinate_half]
  omega

/-- Exactly valuation five: residue 486 modulo3^6. -/
theorem phaseOne_mod729 (t : ℕ) : phaseOneNumerator t % 729 = 486 := by
  have hm := coordinate_mod729 t
  have hp := half_positive t
  have hq := coordinate_half t
  unfold phaseOneNumerator
  norm_num
  omega

/-- Exactly valuation five: residue 243 modulo3^6. -/
theorem complement_mod729 (t : ℕ) : complementNumerator t % 729 = 243 := by
  have hm := coordinate_mod729 t
  have hp := half_positive t
  have hq := coordinate_half t
  unfold complementNumerator
  norm_num
  omega

theorem exact_low_five (t : ℕ) :
    3 ^ 5 ∣ phaseOneNumerator t ∧ ¬3 ^ 6 ∣ phaseOneNumerator t ∧
    3 ^ 5 ∣ complementNumerator t ∧ ¬3 ^ 6 ∣ complementNumerator t := by
  have ha := phaseOne_mod729 t
  have hb := complement_mod729 t
  norm_num only [Nat.dvd_iff_mod_eq_zero, Nat.reducePow]
  omega

theorem positive_low_five_cofactors (t : ℕ) :
    (∃ m : ℕ, 0 < m ∧ phaseOneNumerator t = 243 * m ∧ m % 3 = 2) ∧
    (∃ m : ℕ, 0 < m ∧ complementNumerator t = 243 * m ∧ m % 3 = 1) := by
  have ha := phaseOne_mod729 t
  have hb := complement_mod729 t
  constructor
  · refine ⟨phaseOneNumerator t / 243, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨complementNumerator t / 243, ?_, ?_, ?_⟩ <;> omega

theorem index_mod3981312 (t : ℕ) : index t % 3981312 = 2896327 := by
  have hx := half_mod16384 t
  have hy := half_mod2187 t
  have he := index_relation t
  have hb9 : Nat.ModEq 16384 (9 * index t) (9 * 2896327) := by
    unfold Nat.ModEq
    norm_num
    omega
  have hb : Nat.ModEq 16384 (index t) 2896327 :=
    Nat.ModEq.cancel_left_of_coprime (by decide) hb9
  have ht9 : Nat.ModEq (9 * 243) (9 * index t) (9 * 2896327) := by
    unfold Nat.ModEq
    norm_num
    omega
  have ht : Nat.ModEq 243 (index t) 2896327 := Nat.ModEq.mul_left_cancel' (by decide) ht9
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16384 243)).mp ⟨hb, ht⟩
  simpa only [Nat.ModEq, Nat.reduceMul, Nat.reduceMod] using h

theorem source_large (t : ℕ) : 4358143 ≤ source t := by
  have hp : 2 ^ 241 ≤ 2 ^ height t := Nat.pow_le_pow_right (by decide) (by unfold height; omega)
  have hb : 4358144 ≤ 2 ^ 241 := by decide
  unfold source
  omega

/-- Literal original row11022, zero-based11021; positive-tail coordinates. -/
theorem source_in_original_row (t : ℕ) :
    ∃ j : ℕ, source t = 4358143 + 2985984 * j := by
  have hx := half_mod16384 t
  have hy := half_mod2187 t
  have hs := source_half t
  have hp := half_positive t
  have h2 : Nat.ModEq 4096 (source t) 4358143 := by
    unfold Nat.ModEq
    norm_num
    omega
  have h3 : Nat.ModEq 729 (source t) 4358143 := by
    unfold Nat.ModEq
    norm_num
    omega
  have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 729)).mp ⟨h2, h3⟩
  have hd : 2985984 ∣ source t - 4358143 := h.symm.dvd'
  obtain ⟨j, hj⟩ := hd
  have bound := source_large t
  exact ⟨j, by omega⟩

theorem source_paperE (t : ℕ) : PaperE (source t) := by
  intro i hi
  have hp : 0 < 2 ^ height t := by positivity
  have hb : Nat.size (source t) ≤ height t := by
    apply Nat.size_le.mpr
    unfold source
    omega
  have hs := odd_run_survives (height t) 1 (by decide) i (by omega)
  simpa only [mul_one, source] using hs

/-- Records the literal original G request, without identifying a later pruned support. -/
def OriginalRow11022Support (B : ℕ) : Prop :=
  ∃ j : ℕ, B = 34865146 + 23887872 * j ∧ PaperE (4358143 + 2985984 * j)

theorem literal_source_support (t : ℕ) : OriginalRow11022Support (parent t) := by
  obtain ⟨j, hj⟩ := source_in_original_row t
  refine ⟨j, ?_, ?_⟩
  · unfold parent
    rw [hj]
    ring
  · rw [← hj]
    exact source_paperE t

#print axioms half_mod2187
#print axioms parent_admitted
#print axioms physical_coordinate
#print axioms physical_height_two
#print axioms phaseOne_mod729
#print axioms complement_mod729
#print axioms exact_low_five
#print axioms positive_low_five_cofactors
#print axioms index_mod3981312
#print axioms source_in_original_row
#print axioms source_paperE
#print axioms literal_source_support

end CollatzConjecture.TriplingLowFiveSourceCandidate
