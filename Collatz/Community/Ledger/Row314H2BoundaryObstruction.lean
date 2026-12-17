import Collatz.Community.Ledger.Row314H2ShadowPrice
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace CollatzConjecture.Row314H2Shadow

open ThreeHeightSixGateCertificates (value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)

private theorem registered_avoids {f : ThreeHeightSixGateCertificates.Form} {rs : List Receipt}
    (h : Registered f rs) :
    rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope 5184 4114)) = true := by
  cases h <;> decide +kernel

private theorem open_boundary_address {y : ℕ} (openRow : y % 576 = 82)
    (threePart : 81 ∣ y + 17) : y % 5184 = 4114 := by
  have two : y ≡ 4114 [MOD 64] :=
    (show y ≡ 4114 [MOD 576] from openRow).of_dvd (by decide)
  have three : y ≡ 4114 [MOD 81] := by
    apply Nat.ModEq.add_right_cancel' 17
    exact threePart.modEq_zero_nat.trans (by decide : 0 ≡ 4114 + 17 [MOD 81])
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 81)).mp ⟨two, three⟩

/-- Registered interior paths cannot end at an open boundary candidate. -/
theorem no_shield_interior_transition {x y : ℕ} (shape : 81 ∣ y + 17) :
    ¬Transition x y := by
  rintro ⟨row, f, rs, registered, r, pos, t, _, rfl⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (registered_avoids registered) r pos)
  exact avoids_at avoid t (open_boundary_address row shape)

open Row314RepriceLower (DirectImages)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)

theorem boundary_shield_iff_seed {y : ℕ} (shape : 81 ∣ y + 17) :
    Shield y ↔
      DirectImages y ∨ (Row314RebookedFootprints.Shield y ∧
        ∃ b, CheapSix b ∧ Row314CarrySix.Edge b y) := by
  constructor
  · intro hit
    cases hit with
    | seed old source =>
      exact source.elim Or.inl (fun carry => .inr ⟨old, carry⟩)
    | next _ step =>
      exact (no_shield_interior_transition shape step).elim
  · rintro (direct | ⟨old, carry⟩)
    · exact Row314CarrySixShield.direct direct
    · exact Row314CarrySixShield.Shield.seed old (.inr carry)

#print axioms no_shield_interior_transition
#print axioms boundary_shield_iff_seed
end CollatzConjecture.Row314H2Shadow

namespace CollatzConjecture.Row314H2Shadow

open ThreeHeightSixGateCertificates (value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314TwoFamilyIndependentFootprints (Shield)

private theorem carry_book_avoids {f : ThreeHeightSixGateCertificates.Form}
    {gs : List ThreeHeightSixGateCertificates.Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Avoids g.form.constant g.form.slope 644972544 258260626)) = true := by
  cases book <;> decide +kernel

private theorem no_carry_seed {b y : ℕ} (color : y % 644972544 = 258260626) :
    ¬Row314CarrySix.Edge b y := by
  rintro ⟨f, gs, book, gate, member, t, _, rfl⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (carry_book_avoids book) gate member)
  exact avoids_at avoid t color

private theorem no_direct_seed {y : ℕ} (color : y % 644972544 = 258260626) :
    ¬Row314RepriceLower.DirectImages y := by
  intro hit
  cases hit <;> exact avoids_at (by decide) _ color

/-- This boundary residue is outside every original Shield source. -/
theorem boundary_residue_not_shield {y : ℕ} (color : y % 644972544 = 258260626) :
    ¬Shield y := by
  have colorEq : y ≡ 258260626 [MOD 644972544] := color
  have phase : 81 ∣ y + 17 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact ((colorEq.of_dvd (by decide : 81 ∣ 644972544)).add_right 17).trans (by decide)
  intro hit
  cases hit with
  | seed _ source =>
    rcases source with direct | ⟨b, _, edge⟩
    · exact no_direct_seed color direct
    · exact no_carry_seed color edge
  | next _ step =>
    exact no_shield_interior_transition phase step

#print axioms boundary_residue_not_shield
end CollatzConjecture.Row314H2Shadow


namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)
open private affine_hit from Collatz.Community.Ledger.Row314H2ResetEndpoint

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem chart_cofactor_class (n k r j : ℕ) (rSmall : r < 2 ^ k) :
    ∃ v q : ℕ,
      2048 * resetInput v = 27 * chartX v + 1 ∧
      resetInput v + 1 = 2 ^ n * q ∧ q ≡ r [MOD 2 ^ k] ∧ j ≤ q := by
  let P : ℕ := 2 ^ (n + 11)
  let M : ℕ := 2 ^ ((n + 11) + k)
  let L : ℕ := 2 ^ k
  let a : ℕ := 241335238965
  let b : ℕ := 3 ^ 25
  have factor : M = P * L := by unfold M P L; rw [pow_add]
  obtain ⟨v₀, _, vHit⟩ := affine_hit a b ((n + 11) + k) (P * r) (by decide)
  let T := a + b * v₀
  let v := v₀ + M * j
  let q := r + L * (T / M + b * j)
  have baseRemainder : T % M = P * r := by
    have below : P * r < M := factor ▸ Nat.mul_lt_mul_of_pos_left rSmall (by positivity)
    exact (show T % M = (P * r) % M from vHit).trans (Nat.mod_eq_of_lt below)
  have decompose : P * r + M * (T / M) = T := by
    simpa only [baseRemainder] using Nat.mod_add_div T M
  have chartNumerator : 27 * chartX v + 1 + 2048 = P * q := calc
    _ = T + b * M * j := by unfold chartX v T a b; ring
    _ = (P * r + M * (T / M)) + b * M * j := by rw [decompose]
    _ = P * r + M * (T / M + b * j) := by ring
    _ = P * r + (P * L) * (T / M + b * j) :=
      congrArg (fun modulus => P * r + modulus * (T / M + b * j)) factor
    _ = _ := by unfold q; ring
  have qEq : q ≡ r [MOD L] := by
    unfold q Nat.ModEq
    rw [Nat.add_comm, Nat.mul_add_mod]
  have large : j ≤ q := calc
    j = (1 : ℕ) * (1 * j) := by simp
    _ ≤ L * (b * j) :=
      Nat.mul_le_mul (show 1 ≤ L from Nat.succ_le_of_lt (by positivity))
        (Nat.mul_le_mul_right _ (by decide))
    _ ≤ L * (T / M + b * j) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ q := Nat.le_add_left _ _
  have powFactor : P = 2048 * 2 ^ n := by unfold P; rw [pow_add, Nat.mul_comm]; rfl
  have numerEq : 27 * chartX v + 1 + 2048 = 2048 * (2 ^ n * q) := by
    rw [chartNumerator, powFactor, Nat.mul_assoc]
  have dvd : 2048 ∣ 27 * chartX v + 1 := by
    have whole : 2048 ∣ 27 * chartX v + 1 + 2048 := ⟨2 ^ n * q, numerEq⟩
    exact (Nat.dvd_add_iff_left (dvd_refl 2048)).mpr whole
  have chart : 2048 * resetInput v = 27 * chartX v + 1 := Nat.mul_div_cancel' dvd
  have eq : resetInput v + 1 = 2 ^ n * q := by
    apply Nat.mul_left_cancel (n := 2048) (by decide)
    rw [Nat.mul_succ, chart, numerEq]
  exact ⟨v, q, chart, eq, qEq, large⟩


/-- An explicit cofactor residue modulo 2^15 forces this boundary address. -/
theorem boundary_obstruction_cofactor (m : ℕ) :
    ∃ r < (2 : ℕ)^15, Odd r ∧
      ∀ {t q : ℕ}, t + 1 = 2 ^ (10 + 11 * m) * q →
        q ≡ r [MOD 2 ^ 15] →
          ((shortcutStep^[10 + 11 * m]) (27 * t + 2)) % 644972544 = 258260626 := by
  let p : ℕ := 3 ^ (9 + 7 * m)
  have pOdd : Odd p := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨r, small, residue⟩ := affine_hit 0 p 15 (258260626 + 17) pOdd
  have residue : p * r ≡ 258260626 + 17 [MOD 2 ^ 15] := by
    simpa only [zero_add] using residue
  have odd : Odd r := by
    have half := residue.of_dvd (show (2 : ℕ) ∣ 2 ^ 15 by decide)
    rw [Nat.odd_iff] at pOdd ⊢
    simpa only [Nat.ModEq, Nat.mul_mod p r 2, pOdd, one_mul, Nat.mod_mod,
      show (258260626 + 17) % 2 = 1 by decide] using half
  refine ⟨r, small, odd, ?_⟩
  intro t q eq same
  let y := (shortcutStep^[10 + 11 * m]) (27 * t + 2)
  have shadow : y + 17 = p * q := boundary_shadow eq
  have low : y ≡ 258260626 [MOD 2 ^ 15] := by
    apply Nat.ModEq.add_right_cancel' 17
    rw [shadow]
    exact ((Nat.ModEq.refl p).mul same).trans residue
  have ternaryDiv : (3 : ℕ)^9 ∣ p := Nat.pow_dvd_pow 3 (by omega)
  have ternary : y ≡ 258260626 [MOD 3 ^ 9] := by
    apply Nat.ModEq.add_right_cancel' 17
    rw [shadow]
    exact (dvd_mul_of_dvd_left ternaryDiv q).modEq_zero_nat.trans (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime (2 ^ 15) (3 ^ 9))).mp ⟨low, ternary⟩

theorem exists_boundary_obstruction_residue (m : ℕ) :
    ∃ v q : ℕ,
      2048 * resetInput v = 27 * chartX v + 1 ∧ Odd q ∧
      resetInput v + 1 = 2 ^ (10 + 11 * m) * q ∧
      ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 644972544 = 258260626 := by
  obtain ⟨r, small, rOdd, maps⟩ := boundary_obstruction_cofactor m
  obtain ⟨v, q, chart, eq, classHit, _⟩ :=
    chart_cofactor_class (10 + 11 * m) 15 r 0 small
  have qOdd : Odd q := by
    rw [Nat.odd_iff] at rOdd ⊢
    exact (show q % 2 = r % 2 from classHit.of_dvd (by decide)).trans rOdd
  exact ⟨v, q, chart, qOdd, eq, maps eq classHit⟩

theorem literal_boundary_obstruction :
    let v := 32984761785
    let q := 13326460335665985
    let t := resetInput v
    let y := (shortcutStep^[10]) (27 * t + 2)
    2048 * t = 27 * chartX v + 1 ∧ Odd q ∧
      t + 1 = 2^10 * q ∧ y = 262304718786913582738 ∧
      y % 644972544 = 258260626 := by
  exact ⟨by decide +kernel, ⟨6663230167832992, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms boundary_obstruction_cofactor
#print axioms exists_boundary_obstruction_residue
#print axioms literal_boundary_obstruction
end CollatzConjecture.Row314H2Shadow

namespace CollatzConjecture.Row314H2Shadow

open Function
open Row314H2ResetEndpoint (buyer chartX resetInput)
open Ray40IntervalCorePrice (old)
open private Mark from Collatz.Community.Ledger.Ray40IntervalOriginalCore

private theorem obstruction_residue_not_mark {y : ℕ} (color : y % 644972544 = 258260626) :
    ¬Mark y := by
  have address : y % 147456 = 65170 :=
    (show y ≡ 258260626 [MOD 644972544] from color).of_dvd (by decide)
  exact fun mark => mark.1.2 address

/-- An endpoint on the obstruction residue cannot be bought by the actual buyer. -/
theorem boundary_residue_not_affordable {m v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q)
    (color : ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 644972544 = 258260626) :
    old (buyer v) ≤ old ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) := by
  let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
  have phase : y % 576 = 82 :=
    (show y ≡ 258260626 [MOD 644972544] from color).of_dvd (by decide)
  exact Nat.le_of_not_gt fun cheaper =>
    (boundary_price_requires_shield_or_discount chart eq phase cheaper).elim
      (obstruction_residue_not_mark color) (boundary_residue_not_shield color)

theorem exists_open_boundary_not_affordable (m : ℕ) :
    ∃ v q : ℕ,
      2048 * resetInput v = 27 * chartX v + 1 ∧ Odd q ∧
      resetInput v + 1 = 2 ^ (10 + 11 * m) * q ∧
      let y := (shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)
      y % 576 = 82 ∧ old (buyer v) ≤ old y := by
  obtain ⟨v, q, chart, odd, eq, color⟩ := exists_boundary_obstruction_residue m
  have phase : ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 576 = 82 :=
    (show ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) ≡
        258260626 [MOD 644972544] from color).of_dvd (by decide)
  exact ⟨v, q, chart, odd, eq, phase, boundary_residue_not_affordable chart eq color⟩

theorem clock_ten_not_affordable_on_obstruction {m v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q)
    (color : ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 644972544 = 258260626) :
    old (buyer v) ≤ old ((shortcutStep^[10]) (27 * resetInput v + 2)) := by
  cases m with
  | zero => exact boundary_residue_not_affordable (m := 0) chart eq color
  | succ m =>
    exact (clock_ten_too_dear (show 16 ≤ 10 + 11 * (m + 1) by omega) chart eq).le

/-- Both arms have no affordable even unit through the valuation boundary on this chart. -/
theorem no_even_affordable_through_obstruction {m k v q : ℕ}
    (chart : 2048 * resetInput v = 27 * chartX v + 1)
    (eq : resetInput v + 1 = 2 ^ (10 + 11 * m) * q) (through : k ≤ 10 + 11 * m)
    (color : ((shortcutStep^[10 + 11 * m]) (27 * resetInput v + 2)) % 644972544 = 258260626) :
    let l := (shortcutStep^[k]) (resetInput v)
    let r := (shortcutStep^[k]) (27 * resetInput v + 2)
    (Even l ∧ l % 9 = 1 → old (buyer v) ≤ old l) ∧
    (Even r ∧ r % 9 = 1 → old (buyer v) ≤ old r) := by
  by_cases early : k < 10 + 11 * m
  · obtain ⟨left, right⟩ := no_even_unit_before_boundary (k := k) eq early
    exact ⟨fun unit => (left unit).elim, fun unit => (right unit).elim⟩
  · have boundary : k = 10 + 11 * m := by omega
    subst k
    have left := left_shadow eq (show (10 + 11 * m) ≤ 10 + 11 * m from le_rfl)
    simp only [Nat.sub_self, pow_zero, one_mul] at left
    have divPow : 9 ∣ (3 : ℕ)^(10 + 11 * m) := by
      exact Nat.pow_dvd_pow 3 (show 2 ≤ 10 + 11 * m by omega)
    have notUnit : ((shortcutStep^[10 + 11 * m]) (resetInput v)) % 9 ≠ 1 := by
      have sum : (((shortcutStep^[10 + 11 * m]) (resetInput v)) + 1) % 9 = 0 := by
        rw [left]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left divPow q)
      omega
    exact ⟨fun unit => (notUnit unit.2).elim, fun _ => boundary_residue_not_affordable chart eq color⟩

#print axioms boundary_residue_not_affordable
#print axioms exists_open_boundary_not_affordable
#print axioms clock_ten_not_affordable_on_obstruction
#print axioms no_even_affordable_through_obstruction
end CollatzConjecture.Row314H2Shadow
