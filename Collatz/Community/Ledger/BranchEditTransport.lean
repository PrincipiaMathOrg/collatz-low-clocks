import Mathlib
import Collatz.Community.Ledger.InitialSiblingDepth
import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Ledger.CycleRealization
import Collatz.Ledger.CycleFormula

set_option maxHeartbeats 3000000

/- Component: TernaryReset.lean -/
/-! Exact ternary-credit accounting for aligned inverse odd words.
This is a proof draft, not a physical transport estimate. -/

namespace CollatzConjecture.TernaryReset

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def inverseGap (e : ℕ) (x : ℚ) : ℚ := ((2 : ℚ) ^ e * x - 1) / 3

theorem substitution_identity (a b : ℕ) (x y : ℚ) :
    inverseGap a x - inverseGap b y =
      ((2 : ℚ) ^ a * (x - y) + ((2 : ℚ) ^ a - 2 ^ b) * y) / 3 := by
  unfold inverseGap
  ring

theorem insertion_identity (a : ℕ) (x y : ℚ) :
    inverseGap a x - y =
      ((2 : ℚ) ^ a * (x - y) + (((2 : ℚ) ^ a - 3) * y - 1)) / 3 := by
  unfold inverseGap
  ring

private theorem valuation_two : padicValRat 3 (2 : ℚ) = 0 := by
  have h := padicValRat.of_nat (p := 3) (n := 2)
  simpa only [multiplicity_eq_zero_of_not_dvd (by decide : ¬(3 : ℕ) ∣ 2),
    Nat.cast_zero, Nat.cast_ofNat] using h

private theorem valuation_three : padicValRat 3 (3 : ℚ) = 1 :=
  padicValRat.self (by decide)

private theorem valuation_two_pow (a : ℕ) : padicValRat 3 ((2 : ℚ) ^ a) = 0 := by
  rw [padicValRat.pow, valuation_two]
  simp

/-- The exact substitution resonance scale, using the already checked sibling LTE. -/
theorem valuation_even_gap_difference (b s : ℕ) (hs : 0 < s) :
    padicValRat 3 ((2 : ℚ) ^ (b + 2 * s) - 2 ^ b) =
      1 + (multiplicity 3 s : ℤ) := by
  have h4 : 4 ≤ (4 : ℕ) ^ s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hs
  have hcast : (((4 ^ s - 1 : ℕ) : ℚ)) = (4 : ℚ) ^ s - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ (4 : ℕ) ^ s), Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat]
  have hfour : (4 : ℚ) ^ s - 1 ≠ 0 := by
    rw [← hcast]
    exact_mod_cast (show (4 : ℕ) ^ s - 1 ≠ 0 by omega)
  have hfactor : (2 : ℚ) ^ (b + 2 * s) - 2 ^ b =
      2 ^ b * ((4 : ℚ) ^ s - 1) := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  rw [hfactor, padicValRat.mul (pow_ne_zero _ (by norm_num)) hfour,
    valuation_two_pow, zero_add, ← hcast, padicValRat.of_nat,
    InitialSiblingBarrier.sibling_constant_multiplicity s hs]
  push_cast
  ring

/-- Generic nonresonant reset: unequal valuations cannot cancel. -/
theorem reset_nonresonant {A B : ℚ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hsum : A + B ≠ 0) (hval : padicValRat 3 A ≠ padicValRat 3 B) :
    padicValRat 3 ((A + B) / 3) =
      min (padicValRat 3 A) (padicValRat 3 B) - 1 := by
  rw [padicValRat.div hsum (by norm_num),
    padicValRat.add_eq_min hsum hA hB hval, valuation_three]

/-- Exact valuation of a substitution when its two contributions do not resonate. -/
theorem substitution_nonresonant {a b : ℕ} {x y : ℚ}
    (hxy : x - y ≠ 0) (hy : y ≠ 0)
    (hunit : padicValRat 3 y = 0)
    (hgap : (2 : ℚ) ^ a - 2 ^ b ≠ 0)
    (hout : inverseGap a x - inverseGap b y ≠ 0)
    (hval : padicValRat 3 (x - y) ≠ padicValRat 3 ((2 : ℚ) ^ a - 2 ^ b)) :
    padicValRat 3 (inverseGap a x - inverseGap b y) =
      min (padicValRat 3 (x - y)) (padicValRat 3 ((2 : ℚ) ^ a - 2 ^ b)) - 1 := by
  let A := (2 : ℚ) ^ a * (x - y)
  let B := ((2 : ℚ) ^ a - 2 ^ b) * y
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hxy
  have hB : B ≠ 0 := mul_ne_zero hgap hy
  have hsum : A + B ≠ 0 := by
    intro h
    apply hout
    rw [substitution_identity]
    change (A + B) / 3 = 0
    rw [h]
    norm_num
  have hvA : padicValRat 3 A = padicValRat 3 (x - y) := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hxy, valuation_two_pow, zero_add]
  have hvB : padicValRat 3 B = padicValRat 3 ((2 : ℚ) ^ a - 2 ^ b) := by
    rw [padicValRat.mul hgap hy, hunit, add_zero]
  rw [substitution_identity]
  change padicValRat 3 ((A + B) / 3) = _
  rw [reset_nonresonant hA hB hsum (by rwa [hvA, hvB]), hvA, hvB]

/-- An edit that preserves or increases existing ternary credit must resonate. -/
theorem substitution_requires_resonance {a b : ℕ} {x y : ℚ}
    (hxy : x - y ≠ 0) (hy : y ≠ 0)
    (hunit : padicValRat 3 y = 0)
    (hgap : (2 : ℚ) ^ a - 2 ^ b ≠ 0)
    (hout : inverseGap a x - inverseGap b y ≠ 0)
    (hcredit : padicValRat 3 (x - y) ≤
      padicValRat 3 (inverseGap a x - inverseGap b y)) :
    padicValRat 3 (x - y) = padicValRat 3 ((2 : ℚ) ^ a - 2 ^ b) := by
  by_contra hne
  have he := substitution_nonresonant hxy hy hunit hgap hout hne
  have hm := min_le_left (padicValRat 3 (x - y))
    (padicValRat 3 ((2 : ℚ) ^ a - 2 ^ b))
  omega

/-- A one-sided insertion has the same accounting, with its rational-center defect. -/
theorem insertion_nonresonant {a : ℕ} {x y : ℚ}
    (hxy : x - y ≠ 0)
    (hdefect : ((2 : ℚ) ^ a - 3) * y - 1 ≠ 0)
    (hout : inverseGap a x - y ≠ 0)
    (hval : padicValRat 3 (x - y) ≠
      padicValRat 3 (((2 : ℚ) ^ a - 3) * y - 1)) :
    padicValRat 3 (inverseGap a x - y) =
      min (padicValRat 3 (x - y))
        (padicValRat 3 (((2 : ℚ) ^ a - 3) * y - 1)) - 1 := by
  let A := (2 : ℚ) ^ a * (x - y)
  let B := ((2 : ℚ) ^ a - 3) * y - 1
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hxy
  have hsum : A + B ≠ 0 := by
    intro h
    apply hout
    rw [insertion_identity]
    change (A + B) / 3 = 0
    rw [h]
    norm_num
  have hvA : padicValRat 3 A = padicValRat 3 (x - y) := by
    rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) hxy, valuation_two_pow, zero_add]
  rw [insertion_identity]
  change padicValRat 3 ((A + B) / 3) = _
  have he := reset_nonresonant hA hdefect hsum (by rwa [hvA])
  simpa only [hvA] using he

theorem insertion_requires_resonance {a : ℕ} {x y : ℚ}
    (hxy : x - y ≠ 0)
    (hdefect : ((2 : ℚ) ^ a - 3) * y - 1 ≠ 0)
    (hout : inverseGap a x - y ≠ 0)
    (hcredit : padicValRat 3 (x - y) ≤ padicValRat 3 (inverseGap a x - y)) :
    padicValRat 3 (x - y) =
      padicValRat 3 (((2 : ℚ) ^ a - 3) * y - 1) := by
  by_contra hne
  have he := insertion_nonresonant hxy hdefect hout hne
  have hm := min_le_left (padicValRat 3 (x - y))
    (padicValRat 3 (((2 : ℚ) ^ a - 3) * y - 1))
  omega

/-- Deletion is the same reset law with the two branches exchanged. -/
theorem deletion_nonresonant {b : ℕ} {x y : ℚ}
    (hxy : x - y ≠ 0)
    (hdefect : ((2 : ℚ) ^ b - 3) * x - 1 ≠ 0)
    (hout : x - inverseGap b y ≠ 0)
    (hval : padicValRat 3 (x - y) ≠
      padicValRat 3 (((2 : ℚ) ^ b - 3) * x - 1)) :
    padicValRat 3 (x - inverseGap b y) =
      min (padicValRat 3 (x - y))
        (padicValRat 3 (((2 : ℚ) ^ b - 3) * x - 1)) - 1 := by
  have hxy' : y - x ≠ 0 := by intro h; apply hxy; linarith
  have hout' : inverseGap b y - x ≠ 0 := by intro h; apply hout; linarith
  have hvdiff : padicValRat 3 (y - x) = padicValRat 3 (x - y) := by
    rw [show y - x = -(x - y) by ring, padicValRat.neg]
  have hvout : padicValRat 3 (inverseGap b y - x) =
      padicValRat 3 (x - inverseGap b y) := by
    rw [show inverseGap b y - x = -(x - inverseGap b y) by ring, padicValRat.neg]
  have he := insertion_nonresonant hxy' hdefect hout' (by rwa [hvdiff])
  rwa [hvdiff, hvout] at he

/-- Exact integer divisibility for a substitution followed by a common reverse run. -/
theorem substitution_credit_dvd_iff {a b j : ℕ} {x y u v : ℤ}
    (hu : 3 * u = 2 ^ a * x - 1) (hv : 3 * v = 2 ^ b * y - 1) :
    (3 : ℤ) ^ (j + 1) ∣ 2 ^ a * x - 2 ^ b * y ↔ (3 : ℤ) ^ j ∣ u - v := by
  have hnum : 2 ^ a * x - 2 ^ b * y = 3 * (u - v) := by linarith
  rw [hnum]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [pow_succ] at hc
    nlinarith
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, pow_succ]
    ring

/-- Actual13/53 family: a tiny2-versus1 reset may create arbitrarily deep credit.
Existence and size of the earlier gap `a` are separate from this certificate. -/
theorem tiny_edit_deep_reset_certificate {a R : ℕ} {x u : ℤ}
    (hx : 3 * x = 13 * (2 : ℤ) ^ a - 1)
    (hu : 3 * u = 4 * x - 1)
    (hprecision : (3 : ℤ) ^ (R + 2) ∣ 26 * (2 : ℤ) ^ a - 107) :
    (3 : ℤ) ^ R ∣ u - 23 := by
  obtain ⟨c, hc⟩ := hprecision
  have hpow : (3 : ℤ) ^ (R + 2) = 9 * (3 : ℤ) ^ R := by
    rw [pow_add]
    ring
  rw [hpow] at hc
  refine ⟨2 * c, ?_⟩
  nlinarith

end CollatzConjecture.TernaryReset

/- Component: TernaryResetFamily.lean -/
/-! Actual positive13/53 histories realizing deep zero-credit resets.
Concatenate after TernaryReset.lean for the coordinated check. -/

namespace CollatzConjecture.TernaryReset

open Function

theorem exists_reset_congruence (R bound : ℕ) :
    ∃ a : ℕ, bound ≤ a ∧ Nat.ModEq (3 ^ (R + 2)) (2 ^ a * 26) 107 :=
  Monks.two_power_unit_multiple (R + 2) 26 107 bound (by decide) (by decide)

/-- All parameters are actual positive odd states, and the old13/53 credit is zero. -/
theorem exists_actual_reset_family (R : ℕ) :
    ∃ a x u : ℕ, 4 ≤ a ∧ 53 < x ∧ 53 < u ∧ ¬Even x ∧ ¬Even u ∧
      3 * x + 1 = 2 ^ a * 13 ∧ 3 * u + 1 = 4 * x ∧
      x % 3 = 1 ∧ (3 : ℤ) ^ R ∣ (u : ℤ) - 23 := by
  obtain ⟨a, ha, hm⟩ := exists_reset_congruence R 4
  have hp : 16 ≤ (2 : ℕ) ^ a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have h9 : 9 ∣ 3 ^ (R + 2) := by
    refine ⟨3 ^ R, ?_⟩
    rw [pow_add]
    ring
  have hm9 := hm.of_dvd h9
  change (2 ^ a * 26) % 9 = 107 % 9 at hm9
  have hp2 : 2 ^ a % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : a ≠ 0))
  let x := (13 * 2 ^ a - 1) / 3
  have hx : 3 * x + 1 = 2 ^ a * 13 := by dsimp [x]; omega
  have hx3 : x % 3 = 1 := by dsimp [x]; omega
  have hxodd : ¬Even x := by rw [Nat.even_iff]; omega
  have hxlarge : 53 < x := by omega
  let u := (4 * x - 1) / 3
  have hu : 3 * u + 1 = 4 * x := by dsimp [u]; omega
  have huodd : ¬Even u := by rw [Nat.even_iff] at hxodd ⊢; omega
  have hularge : 53 < u := by omega
  have hprecision : (3 : ℤ) ^ (R + 2) ∣ 26 * (2 : ℤ) ^ a - 107 := by
    have hd := Nat.modEq_iff_dvd.mp hm.symm
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm ((2 : ℤ) ^ a) 26] using hd
  have hxI : 3 * (x : ℤ) = 13 * (2 : ℤ) ^ a - 1 := by
    have hc : 3 * (x : ℤ) + 1 = (2 : ℤ) ^ a * 13 := by exact_mod_cast hx
    linarith
  have huI : 3 * (u : ℤ) = 4 * (x : ℤ) - 1 := by
    have hc : 3 * (u : ℤ) + 1 = 4 * (x : ℤ) := by exact_mod_cast hu
    linarith
  exact ⟨a, x, u, ha, hxlarge, hularge, hxodd, huodd, hx, hu, hx3,
    tiny_edit_deep_reset_certificate hxI huI hprecision⟩

private theorem affineWord_append {a b : List ℕ} {x y z : ℕ}
    (ha : AffineWord a x y) (hb : AffineWord b y z) : AffineWord (a ++ b) x z := by
  induction ha with
  | nil => simpa using hb
  | cons hstep _ ih => exact .cons hstep (ih hb)

private theorem repeat_two_word (r c : ℕ) :
    AffineWord (List.replicate r 2) (1 + 4 ^ r * c) (1 + 3 ^ r * c) := by
  induction r generalizing c with
  | zero => simpa using AffineWord.nil (1 + c)
  | succ r ih =>
    have ht := ih (3 * c)
    have hend : 1 + 3 ^ r * (3 * c) = 1 + 3 ^ (r + 1) * c := by rw [pow_succ]; ring
    rw [hend] at ht
    rw [List.replicate_succ]
    refine .cons (y := 1 + 4 ^ r * (3 * c)) ?_ ht
    norm_num
    rw [pow_succ]
    ring

/-- A concrete lengthR common word into23, with all earlier states above53. -/
theorem exists_common_word_into_twenty_three (r : ℕ) :
    ∃ e c : ℕ, 3 ≤ e ∧ 0 < c ∧
      2 ^ e * 23 = 4 + 3 ^ (r + 1) * c ∧
      AffineWord (List.replicate r 2 ++ [e]) (1 + 4 ^ r * c) 23 := by
  obtain ⟨e, he, hm⟩ := Monks.two_power_unit_multiple (r + 1) 23 4 3 (by decide) (by decide)
  obtain ⟨c, hc⟩ := hm.symm.dvd'
  have hp : 8 ≤ (2 : ℕ) ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
  have heq : 2 ^ e * 23 = 4 + 3 ^ (r + 1) * c := by omega
  have hcpos : 0 < c := by
    by_contra h
    have hz : c = 0 := by omega
    simp [hz] at heq
    omega
  have ht : AffineWord [e] (1 + 3 ^ r * c) 23 := by
    refine .cons ?_ (.nil 23)
    rw [heq, pow_succ]
    ring
  exact ⟨e, c, he, hcpos, heq, affineWord_append (repeat_two_word r c) ht⟩

/-- Lifting a real integer inverse word preserves every intermediate division. -/
theorem lift_common_affineWord {w : List ℕ} {v u V d : ℕ}
    (hword : AffineWord w V v) (hdiff : u = v + 3 ^ w.length * d) :
    AffineWord w (V + 2 ^ w.sum * d) u := by
  apply affineWord_of_formula
  have hformula := affineWord_formula hword
  rw [hdiff]
  nlinarith only [hformula]

/-- A common actual inverse word amplifies the ratio of the larger root. -/
theorem common_affineWord_source_ratio {w : List ℕ} {U V u v : ℕ}
    (hU : AffineWord w U u) (hV : AffineWord w V v) (hu : v ≤ u) :
    u * V ≤ v * U := by
  have hleft := congrArg (fun n : ℕ => v * n) (affineWord_formula hU)
  have hright := congrArg (fun n : ℕ => u * n) (affineWord_formula hV)
  have hcorrection := Nat.mul_le_mul_right (wordNumerator w) hu
  have hmul : 3 ^ w.length * (u * V) ≤ 3 ^ w.length * (v * U) := by
    nlinarith only [hleft, hright, hcorrection]
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- This predicate records actual positive odd steps and excludes earlier target hits. -/
inductive FirstHitOddWord : List ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) (hx : 0 < x) (hodd : ¬Even x) : FirstHitOddWord [] x x
  | cons {a : ℕ} {w : List ℕ} {x y z : ℕ}
      (ha : 0 < a) (hstep : 2 ^ a * y = 3 * x + 1)
      (hne : x ≠ z) (htail : FirstHitOddWord w y z) : FirstHitOddWord (a :: w) x z

theorem FirstHitOddWord.toAffineWord {w : List ℕ} {x y : ℕ}
    (h : FirstHitOddWord w x y) : AffineWord w x y := by
  induction h with
  | nil => exact .nil _
  | cons _ hs _ _ ih => exact .cons hs ih

theorem FirstHitOddWord.positive_exponents {w : List ℕ} {x y : ℕ}
    (h : FirstHitOddWord w x y) : ∀ a ∈ w, 0 < a := by
  induction h with
  | nil => simp
  | cons ha _ _ _ ih => simpa using And.intro ha ih

theorem FirstHitOddWord.pos_odd {w : List ℕ} {x y : ℕ}
    (h : FirstHitOddWord w x y) : 0 < x ∧ ¬Even x := by
  cases h with
  | nil _ hx ho => exact ⟨hx, ho⟩
  | @cons a w x mid y ha hs _ _ =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have ht : 2 * (2 ^ b * mid) = 3 * x + 1 := by
      rw [pow_succ] at hs
      nlinarith only [hs]
    have ho : ¬Even x := by rw [Nat.even_iff]; omega
    refine ⟨?_, ho⟩
    by_contra hh
    have hz : x = 0 := by omega
    subst x
    simp at ho

theorem FirstHitOddWord.ordinary_iterate {w : List ℕ} {x y : ℕ}
    (h : FirstHitOddWord w x y) : collatzStep^[w.length + w.sum] x = y :=
  iterate_of_affineWord h.toAffineWord h.positive_exponents

private theorem affineWord_start_ge {w : List ℕ} {x y : ℕ}
    (hw : AffineWord w x y) (ha : ∀ a ∈ w, 2 ≤ a) (hy : 1 < y) : y ≤ x := by
  induction hw with
  | nil => exact le_rfl
  | @cons a w x mid y hstep htail ih =>
    have hm := ih (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
    have hp : 4 ≤ (2 : ℕ) ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (ha a (by simp))
    have hh := Nat.mul_le_mul_right mid hp
    omega

theorem firstHitOddWord_of_decreasing {w : List ℕ} {x y : ℕ}
    (hw : AffineWord w x y) (ha : ∀ a ∈ w, 2 ≤ a) (hy : 1 < y) (hodd : ¬Even y) :
    FirstHitOddWord w x y := by
  induction hw with
  | nil => exact .nil _ (by omega) hodd
  | @cons a w x mid y hstep htail ih =>
    have hat : ∀ b ∈ w, 2 ≤ b := fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have hm := affineWord_start_ge htail hat hy
    have hp : 4 ≤ (2 : ℕ) ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (ha a (by simp))
    have hh := Nat.mul_le_mul_right mid hp
    exact .cons (by have := ha a (by simp); omega) hstep (by omega) (ih hat hy hodd)

private theorem firstHit_prepend_above {w t : List ℕ} {x p z : ℕ}
    (hw : AffineWord w x p) (ha : ∀ a ∈ w, 2 ≤ a)
    (hp : 1 < p) (hpz : z < p) (ht : FirstHitOddWord t p z) :
    FirstHitOddWord (w ++ t) x z := by
  induction hw with
  | nil => simpa using ht
  | @cons a w x mid p hstep htail ih =>
    have hat : ∀ b ∈ w, 2 ≤ b := fun b hb => ha b (List.mem_cons_of_mem _ hb)
    have hm := affineWord_start_ge htail hat hp
    have hp2 : 4 ≤ (2 : ℕ) ^ a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (ha a (by simp))
    have hh := Nat.mul_le_mul_right mid hp2
    exact .cons (by have := ha a (by simp); omega) hstep (by omega) (ih hat hp hpz ht)

theorem firstHit_common_right_word {r e c : ℕ} (he : 3 ≤ e)
    (heq : 2 ^ e * 23 = 4 + 3 ^ (r + 1) * c) :
    FirstHitOddWord (List.replicate r 2 ++ [e, 1, 1]) (1 + 4 ^ r * c) 53 := by
  have hp2 : 8 ≤ (2 : ℕ) ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he
  have hp : 53 < 1 + 3 ^ r * c := by
    rw [pow_succ] at heq
    nlinarith
  have ht : FirstHitOddWord [e, 1, 1] (1 + 3 ^ r * c) 53 := by
    refine .cons (y := 23) (by omega) ?_ (by omega) ?_
    · rw [heq, pow_succ]
      ring
    · exact .cons (y := 35) (by decide) (by decide) (by decide)
        (.cons (y := 53) (by decide) (by decide) (by decide) (.nil 53 (by decide) (by decide)))
  exact firstHit_prepend_above (repeat_two_word r c) (by simp) (by omega) hp ht

/-- Arbitrarily long ACTUAL common words extend a tiny reset between13/53.
The two entire first-hit words differ in only their final two letters. This
asserts existence of integer histories, not positive transport mass. -/
theorem exists_deep_reset_with_common_extension (r : ℕ) :
    ∃ a e x u U V : ℕ,
      4 ≤ a ∧ 3 ≤ e ∧ 53 < x ∧ 53 < u ∧ x % 3 = 1 ∧
      3 * x + 1 = 2 ^ a * 13 ∧ 3 * u + 1 = 4 * x ∧
      (3 : ℤ) ^ (r + 1) ∣ (u : ℤ) - 23 ∧
      FirstHitOddWord (List.replicate r 2 ++ [e, 2, a]) U 13 ∧
      FirstHitOddWord (List.replicate r 2 ++ [e, 1, 1]) V 53 := by
  obtain ⟨a, x, u, ha, hxlarge, hularge, hxodd, huodd, hx, hu, hx3, hdiv⟩ :=
    exists_actual_reset_family (r + 1)
  obtain ⟨e, c, he, hc, heq, hword⟩ := exists_common_word_into_twenty_three r
  have hdivNat : 3 ^ (r + 1) ∣ u - 23 := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.ofNat_sub (by omega : 23 ≤ u)] using hdiv
  obtain ⟨d, hd⟩ := hdivNat
  have hdiff : u = 23 + 3 ^ (r + 1) * d := by omega
  let w := List.replicate r 2 ++ [e]
  let V := 1 + 4 ^ r * c
  let U := V + 2 ^ w.sum * d
  have hlen : w.length = r + 1 := by simp [w]
  have hleftCommon : AffineWord w U u := by
    apply lift_common_affineWord hword
    simpa [w] using hdiff
  have hleftTail : AffineWord [2, a] u 13 := by
    refine .cons ?_ (.cons hx.symm (.nil 13))
    norm_num
    omega
  have hleft : AffineWord (w ++ [2, a]) U 13 := affineWord_append hleftCommon hleftTail
  have hpos : ∀ b ∈ w ++ [2, a], 2 ≤ b := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · have hh := (List.mem_replicate.mp hb).2
        omega
      · have hh := List.mem_singleton.mp hb
        omega
    · have hb' : b = 2 ∨ b = a := by simpa using hb
      rcases hb' with rfl | rfl <;> omega
  refine ⟨a, e, x, u, U, V, ha, he, hxlarge, hularge, hx3, hx, hu, hdiv, ?_, ?_⟩
  · simpa only [w, List.append_assoc, List.singleton_append] using
      firstHitOddWord_of_decreasing hleft hpos (by decide : 1 < (13 : ℕ)) (by decide)
  · exact firstHit_common_right_word he heq

end CollatzConjecture.TernaryReset

/- Component: FullAlignmentDepth.lean -/
/-!
Finite full-alignment depth bound.  A grouped script records its common runs
and its actual edit directions.  The cutoff is constructed from the full
script, and its cost is bounded by the original cost, without equal-length
padding.  Arithmetic compatibility is supplied by divisibility of the
distinct actual reverse states at every common run.
-/

namespace CollatzConjecture.FullAlignmentDepth

open Finset

inductive Move where
  | substitute
  | deleteLeft
  | insertRight
  deriving DecidableEq

def Move.left : Move → ℕ
  | .substitute => 1
  | .deleteLeft => 1
  | .insertRight => 0

def Move.right : Move → ℕ
  | .substitute => 1
  | .deleteLeft => 0
  | .insertRight => 1

theorem Move.left_le_one (e : Move) : e.left ≤ 1 := by cases e <;> decide
theorem Move.right_le_one (e : Move) : e.right ≤ 1 := by cases e <;> decide

/-- The paired-depth shape of a complete edit alignment, grouped into common
runs.  Each nonterminal node has exactly one unit-cost edit. -/
inductive Alignment where
  | terminal (matchCount : ℕ)
  | next (matchCount : ℕ) (edit : Move) (tail : Alignment)

def Alignment.left : Alignment → ℕ
  | .terminal m => m
  | .next m e a => m + e.left + a.left

def Alignment.right : Alignment → ℕ
  | .terminal m => m
  | .next m e a => m + e.right + a.right

def Alignment.cost : Alignment → ℕ
  | .terminal _ => 0
  | .next _ _ a => a.cost + 1

/-- Consumed endpoint depths from an arbitrary starting pair. -/
def Alignment.finish (a : Alignment) (i j : ℕ) : ℕ := max (i + a.left) (j + a.right)

/-- Structural prefix of a grouped alignment, retaining the same edits and
allowing the final common run to stop early. -/
inductive IsPrefix : Alignment → Alignment → Prop
  | terminal {m n : ℕ} (h : m ≤ n) : IsPrefix (.terminal m) (.terminal n)
  | beforeEdit {m n : ℕ} {e : Move} {a : Alignment} (h : m ≤ n) :
      IsPrefix (.terminal m) (.next n e a)
  | next {m : ℕ} {e : Move} {a b : Alignment} (h : IsPrefix a b) :
      IsPrefix (.next m e a) (.next m e b)

/-- Stop as soon as either consumed depth reaches `L`, including cuts inside
a common run.  In particular no edits are added to pad the other word. -/
def Alignment.cut (L i j : ℕ) : Alignment → Alignment
  | .terminal m =>
      if L ≤ max i j then .terminal 0 else .terminal (min m (L - max i j))
  | .next m e a =>
      if L ≤ max i j then .terminal 0
      else if L ≤ max i j + m then .terminal (L - max i j)
      else .next m e (a.cut L (i + m + e.left) (j + m + e.right))

theorem Alignment.cut_isPrefix (a : Alignment) (L i j : ℕ) :
    IsPrefix (a.cut L i j) a := by
  induction a generalizing i j with
  | terminal m =>
    simp only [Alignment.cut]
    split_ifs
    · exact IsPrefix.terminal (Nat.zero_le _)
    · exact IsPrefix.terminal (min_le_left _ _)
  | next m e a ih =>
    simp only [Alignment.cut]
    split_ifs with h0 h1
    · exact IsPrefix.beforeEdit (Nat.zero_le _)
    · exact IsPrefix.beforeEdit (by omega)
    · exact IsPrefix.next (ih _ _)

theorem Alignment.cut_cost_le (a : Alignment) (L i j : ℕ) :
    (a.cut L i j).cost ≤ a.cost := by
  induction a generalizing i j with
  | terminal m => simp only [Alignment.cut]; split_ifs <;> simp [Alignment.cost]
  | next m e a ih =>
    simp only [Alignment.cut]
    split_ifs <;> simp only [Alignment.cost]
    · omega
    · omega
    · exact Nat.add_le_add_right (ih _ _) 1

theorem Alignment.cut_left_le (a : Alignment) (L i j : ℕ) :
    (a.cut L i j).left ≤ a.left := by
  induction a generalizing i j with
  | terminal m => simp only [Alignment.cut]; split_ifs <;> simp [Alignment.left]
  | next m e a ih =>
    simp only [Alignment.cut]
    split_ifs with h0 h1
    · simp [Alignment.left]
    · simp only [Alignment.left]; omega
    · simp only [Alignment.left]
      exact Nat.add_le_add_left (ih _ _) _

theorem Alignment.cut_right_le (a : Alignment) (L i j : ℕ) :
    (a.cut L i j).right ≤ a.right := by
  induction a generalizing i j with
  | terminal m => simp only [Alignment.cut]; split_ifs <;> simp [Alignment.right]
  | next m e a ih =>
    simp only [Alignment.cut]
    split_ifs with h0 h1
    · simp [Alignment.right]
    · simp only [Alignment.right]; omega
    · simp only [Alignment.right]
      exact Nat.add_le_add_left (ih _ _) _

/-- The cutoff really reaches the first requested depth.  Both coordinates
are at most `L`; the larger is exactly `L`. -/
theorem Alignment.cut_finish (a : Alignment) (L i j : ℕ)
    (hi : i ≤ L) (hj : j ≤ L) (hreach : L ≤ a.finish i j) :
    (a.cut L i j).finish i j = L := by
  induction a generalizing i j with
  | terminal m =>
    simp only [Alignment.cut]
    split_ifs with h0
    · simp only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_zero]
      exact le_antisymm (max_le hi hj) h0
    · have hm : L - max i j ≤ m := by
        simp only [Alignment.finish, Alignment.left, Alignment.right] at hreach
        omega
      simp only [min_eq_right hm, Alignment.finish, Alignment.left, Alignment.right]
      omega
  | next m e a ih =>
    simp only [Alignment.cut]
    split_ifs with h0 h1
    · simp only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_zero]
      exact le_antisymm (max_le hi hj) h0
    · simp only [Alignment.finish, Alignment.left, Alignment.right]
      omega
    · have hel := e.left_le_one
      have her := e.right_le_one
      have hi' : i + m + e.left ≤ L := by omega
      have hj' : j + m + e.right ≤ L := by omega
      have hr' : L ≤ a.finish (i + m + e.left) (j + m + e.right) := by
        simpa only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_assoc] using hreach
      have hh := ih (i + m + e.left) (j + m + e.right) hi' hj' hr'
      simpa only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_assoc] using hh

theorem Alignment.cut_depths (a : Alignment) (L i j : ℕ)
    (hi : i ≤ L) (hj : j ≤ L) (hreach : L ≤ a.finish i j) :
    i + (a.cut L i j).left ≤ L ∧ j + (a.cut L i j).right ≤ L := by
  have hh := a.cut_finish L i j hi hj hreach
  exact ⟨(le_max_left _ _).trans hh.le, (le_max_right _ _).trans hh.le⟩

/-- The exact common-run residue constraint from two legal reverse paths.
It is retained at unequal consumed depths. -/
def DivisibleRuns (x y : ℕ → ℕ) : ℕ → ℕ → Alignment → Prop
  | i, j, .terminal m => (3 : ℤ) ^ m ∣ (x i : ℤ) - (y j : ℤ)
  | i, j, .next m e a =>
      ((3 : ℤ) ^ m ∣ (x i : ℤ) - (y j : ℤ)) ∧
      DivisibleRuns x y (i + m + e.left) (j + m + e.right) a

/-- Two actual integer realizations of the same odd word force the required
ternary divisibility of their terminal (reverse-starting) states. -/
theorem affineWord_same_word_difference_dvd {w : List ℕ} {u v u' v' : ℕ}
    (hu : AffineWord w u' u) (hv : AffineWord w v' v) :
    (3 : ℤ) ^ w.length ∣ (u : ℤ) - (v : ℤ) := by
  have hm : Nat.ModEq (3 ^ w.length) (2 ^ w.sum * u) (2 ^ w.sum * v) := by
    rw [affineWord_formula hu, affineWord_formula hv]
    simp [Nat.ModEq, Nat.add_mod]
  have hc : Nat.Coprime (3 ^ w.length) (2 ^ w.sum) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have hmod := hm.cancel_left_of_coprime hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmod.symm.dvd

/-- Concrete same-word certificates for every common run of a grouped
alignment.  Endpoints are actual reverse states at the consumed depths. -/
def AffineRuns (x y : ℕ → ℕ) : ℕ → ℕ → Alignment → Prop
  | i, j, .terminal m =>
      ∃ w : List ℕ, w.length = m ∧
        AffineWord w (x (i + m)) (x i) ∧ AffineWord w (y (j + m)) (y j)
  | i, j, .next m e a =>
      (∃ w : List ℕ, w.length = m ∧
        AffineWord w (x (i + m)) (x i) ∧ AffineWord w (y (j + m)) (y j)) ∧
      AffineRuns x y (i + m + e.left) (j + m + e.right) a

theorem AffineRuns.toDivisible {x y : ℕ → ℕ} (a : Alignment) (i j : ℕ)
    (h : AffineRuns x y i j a) : DivisibleRuns x y i j a := by
  induction a generalizing i j with
  | terminal m =>
    obtain ⟨w, hw, hx, hy⟩ := h
    simpa only [DivisibleRuns, hw] using affineWord_same_word_difference_dvd hx hy
  | next m e a ih =>
    obtain ⟨⟨w, hw, hx, hy⟩, ht⟩ := h
    refine ⟨?_, ih _ _ ht⟩
    simpa only [hw] using affineWord_same_word_difference_dvd hx hy

theorem DivisibleRuns.cut {x y : ℕ → ℕ} (a : Alignment) (L i j : ℕ)
    (h : DivisibleRuns x y i j a) : DivisibleRuns x y i j (a.cut L i j) := by
  induction a generalizing i j with
  | terminal m =>
    simp only [Alignment.cut]
    split_ifs with h0
    · simp [DivisibleRuns]
    · exact (pow_dvd_pow (3 : ℤ) (min_le_left _ _)).trans h
  | next m e a ih =>
    obtain ⟨hm, ht⟩ := h
    simp only [Alignment.cut]
    split_ifs with h0 h1
    · simp [DivisibleRuns]
    · exact (pow_dvd_pow (3 : ℤ) (by omega : L - max i j ≤ m)).trans hm
    · exact ⟨hm, ih _ _ ht⟩

/-- Local arithmetic: a nonzero common-run difference divisible by `3^m`
requires enough height to contain that integer multiple. -/
theorem matched_run_log_bound {u v m : ℕ} {H : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (hdiv : (3 : ℤ) ^ m ∣ (u : ℤ) - (v : ℤ))
    (hU : Real.log (u : ℝ) ≤ H) (hV : Real.log (v : ℝ) ≤ H) :
    (m : ℝ) * Real.log 3 ≤ H := by
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hq
    exact hne (by exact_mod_cast (sub_eq_zero.mp hq))
  have hqa : (1 : ℤ) ≤ |q| := by have := abs_pos.mpr hq0; omega
  have hp : (0 : ℤ) ≤ (3 : ℤ) ^ m := by positivity
  have habs : (3 : ℤ) ^ m ≤ |(u : ℤ) - (v : ℤ)| := by
    rw [hq, abs_mul, abs_of_nonneg hp]
    simpa using mul_le_mul_of_nonneg_left hqa hp
  have habsR : (3 : ℝ) ^ m ≤ |(u : ℝ) - (v : ℝ)| := by exact_mod_cast habs
  have huR : (0 : ℝ) ≤ u := by positivity
  have hvR : (0 : ℝ) ≤ v := by positivity
  have hmax : |(u : ℝ) - (v : ℝ)| ≤ max (u : ℝ) (v : ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [le_max_left (u : ℝ) (v : ℝ), le_max_right (u : ℝ) (v : ℝ)]
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ m) (habsR.trans hmax)
  rw [Real.log_pow] at hl
  rcases le_total (u : ℝ) (v : ℝ) with hh | hh
  · rw [max_eq_right hh] at hl
    exact hl.trans hV
  · rw [max_eq_left hh] at hl
    exact hl.trans hU

/-- A common-run envelope at every grouped node. -/
def RunBound (A E : ℝ) : ℕ → ℕ → Alignment → Prop
  | i, j, .terminal m => (m : ℝ) ≤ (A - 1) * (max i j : ℕ) + E - 1
  | i, j, .next m e a =>
      (m : ℝ) ≤ (A - 1) * (max i j : ℕ) + E - 1 ∧
      RunBound A E (i + m + e.left) (j + m + e.right) a

private theorem run_head_bound {x y : ℕ → ℕ} {L i j m : ℕ} {C D : ℝ}
    (hC : 0 ≤ C)
    (hx : ∀ t ≤ L, 0 < x t ∧ Real.log (x t : ℝ) ≤ C * t + D)
    (hy : ∀ t ≤ L, 0 < y t ∧ Real.log (y t : ℝ) ≤ C * t + D)
    (hne : ∀ s ≤ L, ∀ t ≤ L, x s ≠ y t)
    (hi : i ≤ L) (hj : j ≤ L)
    (hd : (3 : ℤ) ^ m ∣ (x i : ℤ) - (y j : ℤ)) :
    (m : ℝ) ≤ (1 + C / Real.log 3 - 1) * (max i j : ℕ) +
      (1 + D / Real.log 3) - 1 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hib : (i : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast (le_max_left i j)
  have hjb : (j : ℝ) ≤ (max i j : ℕ) := by exact_mod_cast (le_max_right i j)
  have hU : Real.log (x i : ℝ) ≤ C * (max i j : ℕ) + D :=
    (hx i hi).2.trans (by nlinarith only [mul_le_mul_of_nonneg_left hib hC])
  have hV : Real.log (y j : ℝ) ≤ C * (max i j : ℕ) + D :=
    (hy j hj).2.trans (by nlinarith only [mul_le_mul_of_nonneg_left hjb hC])
  have hh := matched_run_log_bound (hx i hi).1 (hy j hj).1 (hne i hi j hj) hd hU hV
  have hm := (le_div_iff₀ hlog).mpr hh
  convert hm using 1; ring

/-- The common height envelope supplies the run bound on every stopped node. -/
theorem runBound_of_height {x y : ℕ → ℕ} {L i j : ℕ} (a : Alignment)
    {C D : ℝ} (hC : 0 ≤ C)
    (hx : ∀ t ≤ L, 0 < x t ∧ Real.log (x t : ℝ) ≤ C * t + D)
    (hy : ∀ t ≤ L, 0 < y t ∧ Real.log (y t : ℝ) ≤ C * t + D)
    (hne : ∀ s ≤ L, ∀ t ≤ L, x s ≠ y t)
    (hend : a.finish i j ≤ L) (hd : DivisibleRuns x y i j a) :
    RunBound (1 + C / Real.log 3) (1 + D / Real.log 3) i j a := by
  induction a generalizing i j with
  | terminal m =>
    have hi : i ≤ L := by simp only [Alignment.finish, Alignment.left, Alignment.right] at hend; omega
    have hj : j ≤ L := by simp only [Alignment.finish, Alignment.left, Alignment.right] at hend; omega
    exact run_head_bound hC hx hy hne hi hj hd
  | next m e a ih =>
    obtain ⟨hm, ht⟩ := hd
    have hi : i ≤ L := by simp only [Alignment.finish, Alignment.left, Alignment.right] at hend; omega
    have hj : j ≤ L := by simp only [Alignment.finish, Alignment.left, Alignment.right] at hend; omega
    have hfirst := run_head_bound hC hx hy hne hi hj hm
    have htail : a.finish (i + m + e.left) (j + m + e.right) ≤ L := by
      simpa only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_assoc] using hend
    exact ⟨hfirst, ih (i := i + m + e.left) (j := j + m + e.right) htail ht⟩

def geometric (A E : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => geometric A E n + E * A ^ n

theorem geometric_closed {A E : ℝ} (hA : 1 < A) (n : ℕ) :
    geometric A E n = E * (A ^ n - 1) / (A - 1) := by
  have hmul : geometric A E n * (A - 1) = E * (A ^ n - 1) := by
    induction n with
    | zero => simp [geometric]
    | succ n ih =>
      calc
        geometric A E (n + 1) * (A - 1) =
            geometric A E n * (A - 1) + E * A ^ n * (A - 1) := by rw [geometric]; ring
        _ = E * (A ^ n - 1) + E * A ^ n * (A - 1) := by rw [ih]
        _ = E * (A ^ (n + 1) - 1) := by rw [pow_succ]; ring
  exact (eq_div_iff (by linarith : A - 1 ≠ 0)).mpr hmul

theorem geometric_mono {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) :
    Monotone (geometric A E) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [geometric]
  have hh : 0 ≤ E * A ^ n := mul_nonneg hE (pow_nonneg hA _)
  linarith

/-- Every matched-run/edit stage is charged once, including the final run. -/
theorem finish_le_geometric (a : Alignment) (i j : ℕ) {A E : ℝ}
    (hA : 1 ≤ A) (_hE : 1 ≤ E) (hr : RunBound A E i j a) :
    (a.finish i j : ℝ) ≤ A ^ (a.cost + 1) * (max i j : ℕ) +
      geometric A E (a.cost + 1) := by
  induction a generalizing i j with
  | terminal m =>
    change (m : ℝ) ≤ (A - 1) * (max i j : ℕ) + E - 1 at hr
    have hnat : max (i + m) (j + m) ≤ max i j + m := by omega
    have hreal : ((max (i + m) (j + m) : ℕ) : ℝ) ≤ (max i j : ℕ) + (m : ℝ) := by
      exact_mod_cast hnat
    simp only [Alignment.finish, Alignment.left, Alignment.right, Alignment.cost,
      zero_add, geometric, pow_zero, pow_one, mul_one, zero_add]
    nlinarith only [hreal, hr]
  | next m e a ih =>
    obtain ⟨hm, ht⟩ := hr
    have hel := e.left_le_one
    have her := e.right_le_one
    have hstepNat : max (i + m + e.left) (j + m + e.right) ≤ max i j + m + 1 := by omega
    have hstepR : ((max (i + m + e.left) (j + m + e.right) : ℕ) : ℝ) ≤
        (max i j : ℕ) + (m : ℝ) + 1 := by exact_mod_cast hstepNat
    have hstep : ((max (i + m + e.left) (j + m + e.right) : ℕ) : ℝ) ≤
        A * (max i j : ℕ) + E := by nlinarith only [hm, hstepR]
    have hp : 0 ≤ A ^ (a.cost + 1) := pow_nonneg (by linarith) _
    have hb := ih (i + m + e.left) (j + m + e.right) ht
    have hmul := mul_le_mul_of_nonneg_left hstep hp
    have hend : a.finish (i + m + e.left) (j + m + e.right) =
        (Alignment.next m e a).finish i j := by
      simp only [Alignment.finish, Alignment.left, Alignment.right, Nat.add_assoc]
    rw [hend] at hb
    calc
      ((Alignment.next m e a).finish i j : ℝ) ≤
          A ^ (a.cost + 1) * (A * (max i j : ℕ) + E) + geometric A E (a.cost + 1) := by
        linarith only [hb, hmul]
      _ = A ^ ((Alignment.next m e a).cost + 1) * (max i j : ℕ) +
          geometric A E ((Alignment.next m e a).cost + 1) := by
        simp only [Alignment.cost, geometric, pow_succ]
        ring

/-- Main finite improvement: a full alignment crosses depth `L` with its
original edit budget `K`, rather than the padded budget `2*K`. -/
theorem full_alignment_depth_bound {x y : ℕ → ℕ} (a : Alignment) (L K : ℕ)
    {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hx : ∀ t ≤ L, 0 < x t ∧ Real.log (x t : ℝ) ≤ C * t + D)
    (hy : ∀ t ≤ L, 0 < y t ∧ Real.log (y t : ℝ) ≤ C * t + D)
    (hne : ∀ s ≤ L, ∀ t ≤ L, x s ≠ y t)
    (hd : DivisibleRuns x y 0 0 a)
    (hleft : L ≤ a.left) (hright : L ≤ a.right) (hcost : a.cost ≤ K) :
    let A := 1 + C / Real.log 3
    let E := 1 + D / Real.log 3
    (L : ℝ) ≤ E * (A ^ (K + 1) - 1) / (A - 1) := by
  let A := 1 + C / Real.log 3
  let E := 1 + D / Real.log 3
  let b := a.cut L 0 0
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA : 1 < A := by have := div_pos hC hlog; dsimp [A]; linarith
  have hE : 1 ≤ E := by have := div_nonneg hD hlog.le; dsimp [E]; linarith
  have hreach : L ≤ a.finish 0 0 := by
    simp only [Alignment.finish, Nat.zero_add]
    exact (le_min hleft hright).trans ((min_le_left _ _).trans (le_max_left _ _))
  have hbEnd : b.finish 0 0 = L := a.cut_finish L 0 0 (by omega) (by omega) hreach
  have hbCost : b.cost ≤ K := (a.cut_cost_le L 0 0).trans hcost
  have hbDiv : DivisibleRuns x y 0 0 b := DivisibleRuns.cut a L 0 0 hd
  have hbRun : RunBound A E 0 0 b :=
    runBound_of_height b hC.le hx hy hne hbEnd.le hbDiv
  have hb := finish_le_geometric b 0 0 hA.le hE hbRun
  simp only [hbEnd, max_self, Nat.cast_zero, mul_zero, zero_add] at hb
  have hg := geometric_mono (by linarith : 0 ≤ A) (by linarith : 0 ≤ E)
    (Nat.add_le_add_right hbCost 1)
  change (L : ℝ) ≤ E * (A ^ (K + 1) - 1) / (A - 1)
  calc
    (L : ℝ) ≤ geometric A E (K + 1) := hb.trans hg
    _ = E * (A ^ (K + 1) - 1) / (A - 1) := geometric_closed hA (K + 1)

/-- Actual-path consumer: the divisibility input is derived from explicit
integer same-word certificates, rather than supplied independently. -/
theorem full_alignment_depth_bound_of_affineRuns {x y : ℕ → ℕ}
    (a : Alignment) (L K : ℕ) {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hx : ∀ t ≤ L, 0 < x t ∧ Real.log (x t : ℝ) ≤ C * t + D)
    (hy : ∀ t ≤ L, 0 < y t ∧ Real.log (y t : ℝ) ≤ C * t + D)
    (hne : ∀ s ≤ L, ∀ t ≤ L, x s ≠ y t)
    (hactual : AffineRuns x y 0 0 a)
    (hleft : L ≤ a.left) (hright : L ≤ a.right) (hcost : a.cost ≤ K) :
    let A := 1 + C / Real.log 3
    let E := 1 + D / Real.log 3
    (L : ℝ) ≤ E * (A ^ (K + 1) - 1) / (A - 1) :=
  full_alignment_depth_bound a L K hC hD hx hy hne
    (AffineRuns.toDivisible a 0 0 hactual) hleft hright hcost

end CollatzConjecture.FullAlignmentDepth

#print axioms CollatzConjecture.FullAlignmentDepth.Alignment.cut_isPrefix
#print axioms CollatzConjecture.FullAlignmentDepth.Alignment.cut_cost_le
#print axioms CollatzConjecture.FullAlignmentDepth.Alignment.cut_finish
#print axioms CollatzConjecture.FullAlignmentDepth.Alignment.cut_depths
#print axioms CollatzConjecture.FullAlignmentDepth.affineWord_same_word_difference_dvd
#print axioms CollatzConjecture.FullAlignmentDepth.matched_run_log_bound
#print axioms CollatzConjecture.FullAlignmentDepth.finish_le_geometric
#print axioms CollatzConjecture.FullAlignmentDepth.full_alignment_depth_bound
#print axioms CollatzConjecture.FullAlignmentDepth.full_alignment_depth_bound_of_affineRuns

/- Component: ZeroCreditCounterexample.lean -/
/-!
A small actual counterexample to a cost-preserving zero-credit normal form.

The inverse histories [2,5] at 13 and [1,1] at 53 are the reversals of full
first-hit odd words from 181 and 23. Their ordinary edit distance is two.
Nevertheless no alignment may finish if edits are permitted only when the
two actual current states differ modulo three. This concerns this particular
normal form, not the existence of other branch-changing transport schemes.
-/

namespace CollatzConjecture.ZeroCreditCounterexample

/-- An exact positive odd inverse edge. The oddness of the new source makes
the specified exponent the exact forward odd-to-odd gap. -/
structure InverseEdge (e target source : ℕ) : Prop where
  gap_pos : 0 < e
  target_pos : 0 < target
  target_odd : target % 2 = 1
  source_pos : 0 < source
  source_odd : source % 2 = 1
  equation : 3 * source + 1 = 2 ^ e * target

theorem inverseEdge_unique {e target a b : ℕ}
    (ha : InverseEdge e target a) (hb : InverseEdge e target b) : a = b := by
  have h₁ := ha.equation
  have h₂ := hb.equation
  omega

theorem edge_13_17 : InverseEdge 2 13 17 := by constructor <;> norm_num
theorem edge_17_181 : InverseEdge 5 17 181 := by constructor <;> norm_num
theorem edge_53_35 : InverseEdge 1 53 35 := by constructor <;> norm_num
theorem edge_35_23 : InverseEdge 1 35 23 := by constructor <;> norm_num

/-- A full first-hit forward odd word, including exact integer edge equations
and exclusion of an earlier visit to its own target. -/
inductive FirstHitWord (target : ℕ) : ℕ → List ℕ → Prop
  | done : FirstHitWord target target []
  | step {source next e : ℕ} {w : List ℕ}
      (hne : source ≠ target) (hedge : InverseEdge e next source)
      (htail : FirstHitWord target next w) :
      FirstHitWord target source (e :: w)

theorem left_full_first_hit : FirstHitWord 13 181 [5, 2] :=
  .step (by decide) edge_17_181 (.step (by decide) edge_13_17 .done)

theorem right_full_first_hit : FirstHitWord 53 23 [1, 1] :=
  .step (by decide) edge_35_23 (.step (by decide) edge_53_35 .done)

theorem example_states_are_odd_units :
    ∀ v ∈ ([13, 17, 181, 53, 35, 23] : List ℕ),
      0 < v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 := by norm_num

/-- Ordinary unit-cost insertion/deletion/substitution distance. -/
def editDistance : List ℕ → List ℕ → ℕ
  | [], v => v.length
  | w, [] => w.length
  | e :: w, f :: v =>
      min ((if e = f then 0 else 1) + editDistance w v)
        (min (1 + editDistance w (f :: v)) (1 + editDistance (e :: w) v))
termination_by w v => w.length + v.length
decreasing_by
  all_goals simp_wf
  omega

theorem ordinary_distance_two : editDistance [2, 5] [1, 1] = 2 := by
  norm_num [editDistance]

theorem ordinary_forward_distance_two : editDistance [5, 2] [1, 1] = 2 := by
  norm_num [editDistance]

/-- An exact alignment of two inverse histories. Common operations consume
equal actual gaps. Every other operation is allowed only at zero ternary
credit, expressed without valuation conventions as different residues mod 3.
There is no edit budget or exponent cap in this relation. -/
inductive G0 : ℕ → List ℕ → ℕ → List ℕ → Prop
  | done {x y : ℕ} : G0 x [] y []
  | common {x y x' y' e : ℕ} {w v : List ℕ}
      (hleft : InverseEdge e x x') (hright : InverseEdge e y y')
      (htail : G0 x' w y' v) : G0 x (e :: w) y (e :: v)
  | changeBoth {x y x' y' e f : ℕ} {w v : List ℕ}
      (hzero : x % 3 ≠ y % 3)
      (hleft : InverseEdge e x x') (hright : InverseEdge f y y')
      (htail : G0 x' w y' v) : G0 x (e :: w) y (f :: v)
  | leftEdit {x y x' e : ℕ} {w v : List ℕ}
      (hzero : x % 3 ≠ y % 3) (hleft : InverseEdge e x x')
      (htail : G0 x' w y v) : G0 x (e :: w) y v
  | rightEdit {x y y' f : ℕ} {w v : List ℕ}
      (hzero : x % 3 ≠ y % 3) (hright : InverseEdge f y y')
      (htail : G0 x w y' v) : G0 x w y (f :: v)

def CompatibleFront : List ℕ → List ℕ → Prop
  | [], [] => True
  | e :: _, f :: _ => e = f
  | _, _ => False

/-- Equal current residues forbid every edit, so a nonterminal alignment has
to consume a common actual front gap. -/
theorem compatibleFront_of_same_residue {x y : ℕ} {w v : List ℕ}
    (hsame : x % 3 = y % 3) (h : G0 x w y v) : CompatibleFront w v := by
  cases h with
  | done => trivial
  | common _ _ _ => rfl
  | changeBoth hzero _ _ _ => exact (hzero hsame).elim
  | leftEdit hzero _ _ => exact (hzero hsame).elim
  | rightEdit hzero _ _ => exact (hzero hsame).elim

private theorem blocked_17_53 : ¬ G0 17 [5] 53 [1, 1] := by
  intro h
  have hf := compatibleFront_of_same_residue (by decide : 17 % 3 = 53 % 3) h
  norm_num [CompatibleFront] at hf

private theorem blocked_17_35 : ¬ G0 17 [5] 35 [1] := by
  intro h
  have hf := compatibleFront_of_same_residue (by decide : 17 % 3 = 35 % 3) h
  norm_num [CompatibleFront] at hf

private theorem blocked_17_23 : ¬ G0 17 [5] 23 [] := by
  intro h
  have hf := compatibleFront_of_same_residue (by decide : 17 % 3 = 23 % 3) h
  simp [CompatibleFront] at hf

private theorem blocked_13_23 : ¬ G0 13 [2, 5] 23 [] := by
  intro h
  cases h with
  | leftEdit _ hleft htail =>
    have heq := inverseEdge_unique hleft edge_13_17
    subst_vars
    exact blocked_17_23 htail

private theorem blocked_13_35 : ¬ G0 13 [2, 5] 35 [1] := by
  intro h
  cases h with
  | changeBoth _ hleft hright htail =>
    have h₁ := inverseEdge_unique hleft edge_13_17
    have h₂ := inverseEdge_unique hright edge_35_23
    subst_vars
    exact blocked_17_23 htail
  | leftEdit _ hleft htail =>
    have heq := inverseEdge_unique hleft edge_13_17
    subst_vars
    exact blocked_17_35 htail
  | rightEdit _ hright htail =>
    have heq := inverseEdge_unique hright edge_35_23
    subst_vars
    exact blocked_13_23 htail

/-- No zero-credit-only alignment exists at any cost, even though the ordinary
full-word distance is two. The proof exhausts the three possible first edits. -/
theorem no_zero_credit_alignment : ¬ G0 13 [2, 5] 53 [1, 1] := by
  intro h
  cases h with
  | changeBoth _ hleft hright htail =>
    have h₁ := inverseEdge_unique hleft edge_13_17
    have h₂ := inverseEdge_unique hright edge_53_35
    subst_vars
    exact blocked_17_35 htail
  | leftEdit _ hleft htail =>
    have heq := inverseEdge_unique hleft edge_13_17
    subst_vars
    exact blocked_17_53 htail
  | rightEdit _ hright htail =>
    have heq := inverseEdge_unique hright edge_53_35
    subst_vars
    exact blocked_13_35 htail

theorem actual_full_word_counterexample :
    FirstHitWord 13 181 [5, 2] ∧ FirstHitWord 53 23 [1, 1] ∧
      editDistance [2, 5] [1, 1] = 2 ∧ ¬ G0 13 [2, 5] 53 [1, 1] :=
  ⟨left_full_first_hit, right_full_first_hit, ordinary_distance_two, no_zero_credit_alignment⟩

end CollatzConjecture.ZeroCreditCounterexample
