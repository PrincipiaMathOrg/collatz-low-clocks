import Collatz.Community.Ledger.TriplingSparseInverseWords
import Collatz.Ledger.InverseReplayOne
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Inverse periods on the dyadic power chart

The affine word test certifies the whole shortcut path. Its repeated-word form gives
one exact ternary guard on the endpoint. A suffix ending at 89 supplies the ternary
residue shared by the upper targets and the positive reference for short paths.
-/

namespace CollatzConjecture.TriplingDyadicInversePeriods

open Function
open TriplingSparseInverseWords (odds)

/-- The constant in `2^w.length * x = 3^(odds w) * y + offset w`. -/
def offset : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3 ^ odds w + 2 * offset w

/-- The word records the input parity of each actual shortcut step. -/
def Runs : List Bool → ℕ → ℕ → Prop
  | [], y, x => y = x
  | b :: w, y, x => y % 2 = b.toNat ∧ Runs w (shortcutStep y) x

private theorem step_eq {b : Bool} {y v : ℕ} :
    (y % 2 = b.toNat ∧ shortcutStep y = v) ↔
    2 * v = (if b then 3 else 1) * y + b.toNat := by
  cases b <;> simp [shortcutStep, Nat.even_iff] <;> split <;> omega

/-- The integer affine equation forces every parity in the word. -/
theorem runs_iff_affine (w : List Bool) (y x : ℕ) :
    Runs w y x ↔ 2 ^ w.length * x = 3 ^ odds w * y + offset w := by
  induction w generalizing y with
  | nil => simpa [Runs, odds, offset] using (eq_comm (a := y) (b := x))
  | cons b w ih =>
    let s := if b then (3 : ℕ) else 1
    have hs : 3 ^ odds (b :: w) = 3 ^ odds w * s := by
      cases b <;> simp [odds, s, pow_succ]
    have hc : offset (b :: w) = 3 ^ odds w * b.toNat + 2 * offset w := by
      cases b <;> simp [offset, Bool.toNat]
    have hodd : (3 ^ odds w) % 2 = 1 := by rw [Nat.pow_mod]; simp
    have hsodd : s % 2 = 1 := by cases b <;> decide
    simp only [Runs, ih, List.length_cons, pow_succ, hs, hc]
    constructor
    · rintro ⟨hp, ht⟩
      have he := step_eq.mp ⟨hp, (rfl : shortcutStep y = shortcutStep y)⟩
      change 2 * shortcutStep y = s * y + b.toNat at he
      linear_combination 2 * ht + 3 ^ odds w * he
    · intro eq
      have hpar : (s * y + b.toNat) % 2 = 0 := by
        have h := congrArg (· % 2) eq
        have hr : 3 ^ odds w * s * y + (3 ^ odds w * b.toNat + 2 * offset w) =
            3 ^ odds w * (s * y + b.toNat) + 2 * offset w := by ring
        rw [hr, show 2 ^ w.length * 2 * x = 2 * (2 ^ w.length * x) by ring] at h
        rw [Nat.mul_mod_right, Nat.add_mod] at h
        simp only [Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod] at h
        rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at h
        exact h.symm
      have hpar' : y % 2 = b.toNat := by
        rw [Nat.add_mod, Nat.mul_mod, hsodd, one_mul, Nat.mod_mod] at hpar
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hpar ⊢ <;> omega
      have he := step_eq.mp ⟨hpar', (rfl : shortcutStep y = shortcutStep y)⟩
      change 2 * shortcutStep y = s * y + b.toNat at he
      refine ⟨hpar', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
      linear_combination eq - 3 ^ odds w * he

theorem iterate_of_runs {w : List Bool} {y x : ℕ} (h : Runs w y x) :
    shortcutStep^[w.length] y = x := by
  induction w generalizing y with
  | nil => exact h
  | cons b w ih => simpa only [List.length_cons, iterate_succ_apply] using ih h.2

private theorem odds_append (u v : List Bool) : odds (u ++ v) = odds u + odds v := by
  induction u with
  | nil => simp [odds]
  | cons b u ih => cases b <;> simp [odds, ih, Nat.add_right_comm]

private theorem offset_append (u v : List Bool) :
    offset (u ++ v) = 3 ^ odds v * offset u + 2 ^ u.length * offset v := by
  induction u with
  | nil => simp [offset]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, List.length_cons, offset, ih, odds_append,
      pow_add, pow_succ] <;> ring

private theorem runs_append {u v : List Bool} {y z x : ℕ}
    (h₁ : Runs u y z) (h₂ : Runs v z x) : Runs (u ++ v) y x := by
  induction u generalizing y with
  | nil => simpa only [List.nil_append, show y = z from h₁] using h₂
  | cons b u ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem even_block (n : ℕ) :
    odds (List.replicate n false) = 0 ∧ offset (List.replicate n false) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => simp [List.replicate_succ, odds, offset, ih]

private theorem odds_odd_block (n : ℕ) : odds (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, odds, ih]

/-- A ternary unit has exactly one gap in `1,…,6` that sends it to 4 modulo 9. -/
theorem unique_gap {x : ℕ} (hx : ¬ 3 ∣ x) :
    ∃! a : ℕ, 1 ≤ a ∧ a ≤ 6 ∧ (2 ^ a * x) % 9 = 4 := by
  have table : ∀ i : Fin 9, i.val % 3 ≠ 0 →
      ∃ a : Fin 7, (1 ≤ a.val ∧ (2 ^ a.val * i.val) % 9 = 4) ∧
        ∀ b : Fin 7, (1 ≤ b.val ∧ (2 ^ b.val * i.val) % 9 = 4) → b = a := by decide
  let i : Fin 9 := ⟨x % 9, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 3 ≠ 0 := by
    change (x % 9) % 3 ≠ 0
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), Nat.dvd_iff_mod_eq_zero] using hx
  obtain ⟨a, ha, hu⟩ := table i hi
  have he (n : ℕ) : (2 ^ n * i.val) % 9 = (2 ^ n * x) % 9 := by
    exact Nat.mul_mod_mod _ _ _
  refine ⟨a.val, ⟨ha.1, Nat.le_of_lt_succ a.isLt, (he a.val).symm.trans ha.2⟩, ?_⟩
  intro b hb
  let b' : Fin 7 := ⟨b, by omega⟩
  exact congrArg Fin.val (hu b' ⟨hb.1, (he b).trans hb.2.2⟩)

/-- Repeat the inverse gap construction, keeping the input positive and prime to 3. -/
theorem suffix_exists (h : ℕ) {x : ℕ} (hx : 0 < x) (hx3 : ¬ 3 ∣ x) :
    ∃ w y, odds w = h ∧ 0 < y ∧ ¬ 3 ∣ y ∧ Runs w y x := by
  induction h generalizing x with
  | zero => exact ⟨[], x, rfl, hx, hx3, rfl⟩
  | succ h ih =>
    obtain ⟨a, ⟨ha, -, hmod⟩, -⟩ := unique_gap hx3
    let z := (2 ^ a * x - 1) / 3
    have hz : 2 ^ a * x = 3 * z + 1 := by dsimp [z]; omega
    have hz3 : z % 3 = 1 := by omega
    obtain ⟨w, y, hw, hy, hy3, hrun⟩ := ih (x := z) (by omega)
      (by simp [Nat.dvd_iff_mod_eq_zero, hz3])
    let block := true :: List.replicate (a - 1) false
    obtain ⟨hb₁, hb₂⟩ := even_block (a - 1)
    have hbo : odds block = 1 := by simp [block, odds, hb₁]
    have hbl : block.length = a := by simp [block]; omega
    have hba : offset block = 1 := by simp [block, offset, hb₁, hb₂]
    have hb : Runs block z x := by rw [runs_iff_affine, hbl, hbo, hba, pow_one]; exact hz
    exact ⟨w ++ block, y, by rw [odds_append, hw, hbo], hy, hy3, runs_append hrun hb⟩

/-- The difference of the ternary and dyadic coefficients of an expansive word. -/
def delta (w : List Bool) : ℕ := 3 ^ odds w - 2 ^ w.length

private theorem delta_add (w : List Bool) (hexp : 2 ^ w.length < 3 ^ odds w) :
    delta w + 2 ^ w.length = 3 ^ odds w := Nat.sub_add_cancel hexp.le

private theorem odds_pos {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w) : 0 < odds w := by
  by_contra! h
  have h0 : odds w = 0 := by omega
  have hp : 0 < (2 : ℕ) ^ w.length := by positivity
  rw [h0, pow_zero] at hexp
  omega

private theorem delta_coprime {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w) :
    Nat.Coprime (delta w) 3 := by
  rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  intro hd
  have h₁ : 3 ∣ delta w + 2 ^ w.length := by
    rw [delta_add w hexp]
    exact dvd_pow_self 3 (odds_pos hexp).ne'
  have h₂ : 3 ∣ 2 ^ w.length := (Nat.dvd_add_iff_right hd).mpr h₁
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h₂)

/-- A realized suffix contributes its ternary modulus to the centered target. -/
theorem suffix_center {u w : List Bool} {y x : ℕ} (h : Runs w y x)
    (hexp : 2 ^ (u ++ w).length < 3 ^ odds (u ++ w)) :
    3 ^ odds w ∣ delta (u ++ w) * x + offset (u ++ w) := by
  have h₁ := (runs_iff_affine w y x).mp h
  have h₂ := delta_add (u ++ w) hexp
  rw [List.length_append, odds_append, pow_add, pow_add] at h₂
  have hsum : delta (u ++ w) * x + offset (u ++ w) + 3 ^ odds w * (2 ^ u.length * y) =
      3 ^ odds w * (3 ^ odds u * x + offset u) := by
    rw [offset_append]
    linear_combination x * h₂ - 2 ^ u.length * h₁
  have hd : 3 ^ odds w ∣ delta (u ++ w) * x + offset (u ++ w) + 3 ^ odds w * (2 ^ u.length * y) := by
    rw [hsum]
    exact dvd_mul_right _ _
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hd

/-- The word formed by repeating `w` exactly `N` times. -/
def repeated (w : List Bool) (N : ℕ) : List Bool := (List.replicate N w).flatten

@[simp] theorem repeated_length (w : List Bool) (N : ℕ) :
    (repeated w N).length = w.length * N := by
  induction N with
  | zero => simp [repeated]
  | succ N ih =>
    rw [show repeated w (N + 1) = w ++ repeated w N by simp [repeated, List.replicate_succ],
      List.length_append, ih, Nat.mul_succ, Nat.add_comm]

@[simp] theorem repeated_odds (w : List Bool) (N : ℕ) :
    odds (repeated w N) = odds w * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [show repeated w (N + 1) = w ++ repeated w N by simp [repeated, List.replicate_succ],
      odds_append, ih, Nat.mul_succ, Nat.add_comm]

private theorem repeated_offset {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w) (N : ℕ) :
    delta w * offset (repeated w N) + 2 ^ (w.length * N) * offset w =
      3 ^ (odds w * N) * offset w := by
  induction N with
  | zero => simp [repeated, offset]
  | succ N ih =>
    rw [show repeated w (N + 1) = w ++ repeated w N by simp [repeated, List.replicate_succ],
      offset_append, repeated_odds, Nat.mul_succ, Nat.mul_succ, pow_add, pow_add]
    linear_combination 2 ^ w.length * ih + (3 ^ (odds w * N) * offset w) * delta_add w hexp

/-- Centering removes the repeated word's constant term. -/
theorem runs_repeated_iff {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w)
    (N y x : ℕ) : Runs (repeated w N) y x ↔
    2 ^ (w.length * N) * (delta w * x + offset w) =
      3 ^ (odds w * N) * (delta w * y + offset w) := by
  rw [runs_iff_affine, repeated_length, repeated_odds]
  have hc := repeated_offset hexp N
  constructor
  · intro he
    linear_combination delta w * he + hc
  · intro he
    apply Nat.eq_of_mul_eq_mul_left (show 0 < delta w from Nat.sub_pos_of_lt hexp)
    linear_combination he - hc

/-- The ternary guard and the positive numerator give the exact repeated-word inverse. -/
theorem repeat_inverse_iff {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w) (N x : ℕ) :
    let D := delta w
    let A := offset w
    let P := 2 ^ (w.length * N)
    let Q := 3 ^ (odds w * N)
    (∃ y, 0 < y ∧ Runs (repeated w N) y x) ↔ Q ∣ D*x + A ∧ A < P*((D*x + A)/Q) := by
  dsimp only
  set D := delta w
  set A := offset w
  set P := 2 ^ (w.length * N)
  set Q := 3 ^ (odds w * N)
  have hQ : 0 < Q := by positivity
  have hD : 0 < D := Nat.sub_pos_of_lt hexp
  constructor
  · rintro ⟨y, hy, hrun⟩
    have he : P * (D*x + A) = Q * (D*y + A) := (runs_repeated_iff hexp N y x).mp hrun
    have hd : Q ∣ D*x + A := by
      apply (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
      rw [he]
      exact dvd_mul_right _ _
    refine ⟨hd, ?_⟩
    obtain ⟨q, hq⟩ := hd
    rw [hq, Nat.mul_div_cancel_left _ hQ]
    have hc : P*q = D*y + A := by
      apply Nat.eq_of_mul_eq_mul_left hQ
      rw [hq] at he
      simpa only [Nat.mul_left_comm P Q] using he
    rw [hc]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hD hy)
  · rintro ⟨⟨q, hq⟩, hpos⟩
    rw [hq, Nat.mul_div_cancel_left _ hQ] at hpos
    have hpq₀ : 2 ^ w.length ≡ 3 ^ odds w [MOD D] :=
      (Nat.modEq_iff_dvd' hexp.le).mpr (dvd_refl D)
    have hpq := hpq₀.pow N
    rw [← pow_mul, ← pow_mul] at hpq
    have hm : P*q ≡ A [MOD D] := by
      refine (hpq.mul_right q).trans ?_
      rw [← hq]
      exact Nat.modulus_mul_add_modEq_iff.mpr (Nat.ModEq.refl A)
    obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' hpos.le).mp hm.symm
    have hy' : P*q = D*y + A := by omega
    have hypos : 0 < y := by
      by_contra! h
      have hy0 : y = 0 := by omega
      simp [hy0] at hy'
      omega
    refine ⟨y, hypos, ?_⟩
    apply (runs_repeated_iff hexp N y x).mpr
    change P * (D*x + A) = Q * (D*y + A)
    rw [hq, ← hy', Nat.mul_left_comm P Q]

/-- The predecessor, when admitted by the checker, is the displayed centered inverse. -/
theorem repeat_inverse_value {w : List Bool} {N y x : ℕ}
    (hexp : 2 ^ w.length < 3 ^ odds w) (hrun : Runs (repeated w N) y x) :
    y = (2 ^ (w.length * N) * ((delta w * x + offset w) / 3 ^ (odds w * N)) -
      offset w) / delta w := by
  have he := (runs_repeated_iff hexp N y x).mp hrun
  set Q := 3 ^ (odds w * N)
  have hQ : 0 < Q := by positivity
  have hd : Q ∣ delta w * x + offset w := by
    apply (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_right _ _
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_div_cancel_left _ hQ]
  have hc : 2 ^ (w.length * N) * q = delta w*y + offset w := by
    apply Nat.eq_of_mul_eq_mul_left hQ
    rw [hq] at he
    simpa only [Nat.mul_left_comm (2 ^ (w.length * N)) Q] using he
  have hD : 0 < delta w := Nat.sub_pos_of_lt hexp
  rw [hc, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hD]

private def twoUnit (r : ℕ) : (ZMod (3 ^ r))ˣ :=
  ZMod.unitOfCoprime 2 ((show Nat.Coprime 2 3 by decide).pow_right r)

@[simp] private theorem twoUnit_val (r : ℕ) : (twoUnit r : ZMod (3 ^ r)) = 2 :=
  ZMod.coe_unitOfCoprime _ _

private theorem units_card (r : ℕ) (hr : 0 < r) :
    Fintype.card (ZMod (3 ^ r))ˣ = 2 * 3 ^ (r - 1) := by
  let : NeZero (3 ^ r : ℕ) := ⟨by positivity⟩
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_three hr]
  ring

/-- The multiplicative order of 2 at every positive ternary precision. -/
theorem orderOf_two (r : ℕ) (hr : 0 < r) :
    orderOf (2 : ZMod (3 ^ r)) = 2 * 3 ^ (r - 1) := by
  cases r with
  | zero => omega
  | succ n =>
    have h4 : orderOf ((2 : ZMod (3 ^ (n + 1))) ^ 2) = 3 ^ n := by
      convert ZMod.orderOf_one_add_prime Nat.prime_three (by decide) n using 2
      norm_num
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have hd : 3 ∣ (3 : ℕ) ^ (n + 1) := dvd_pow_self 3 (by omega)
    let f := ZMod.castHom hd (ZMod 3)
    have hm := orderOf_map_dvd f.toMonoidHom (2 : ZMod (3 ^ (n + 1)))
    have hf : f 2 = 2 := map_ofNat f 2
    change orderOf (f 2) ∣ _ at hm
    have heven : 2 ∣ orderOf (2 : ZMod (3 ^ (n + 1))) := by rwa [hf, h2] at hm
    rw [orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) heven] at h4
    obtain ⟨k, hk⟩ := heven
    rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 2)] at h4
    simpa only [Nat.add_sub_cancel, h4] using hk

private theorem two_pow_congruence {r : ℕ} (hr : 0 < r) (i j : ℕ) :
    (2 : ZMod (3 ^ r)) ^ i = 2 ^ j ↔ i ≡ j [MOD 2 * 3 ^ (r - 1)] := by
  calc
    _ ↔ twoUnit r ^ i = twoUnit r ^ j := by rw [← Units.val_inj]; simp
    _ ↔ _ := by rw [pow_eq_pow_iff_modEq, ← orderOf_units, twoUnit_val, orderOf_two r hr]

private theorem two_pow_surjects_units {r : ℕ} (hr : 0 < r) {a : ZMod (3 ^ r)}
    (ha : IsUnit a) : ∃ i : ℕ, (2 : ZMod (3 ^ r)) ^ i = a := by
  let : NeZero (3 ^ r : ℕ) := ⟨by positivity⟩
  let f (i : Fin (2 * 3 ^ (r - 1))) := twoUnit r ^ i.val
  have hf : Injective f := by
    intro i j h
    apply Fin.ext
    have he := congrArg (fun u : (ZMod (3 ^ r))ˣ => (u : ZMod (3 ^ r))) h
    have he' : (2 : ZMod (3 ^ r)) ^ i.val = 2 ^ j.val := by simpa [f] using he
    have hm := (two_pow_congruence hr i.val j.val).mp he'
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hm
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by rw [Fintype.card_fin, units_card r hr]⟩).2
  obtain ⟨i, hi⟩ := hsurj ha.unit
  exact ⟨i.val, by simpa [f] using congrArg (fun u : (ZMod (3 ^ r))ˣ => (u : ZMod (3 ^ r))) hi⟩

/-- The lower parent on the power chart. -/
def powerParent (L : ℕ) : ℕ := (16 * 2 ^ L - 2) / 3

/-- The upper target on the power chart. -/
def powerUpper (L : ℕ) : ℕ := 48 * 2 ^ L - 7

private theorem seven_le (L : ℕ) : 7 ≤ 48 * (2 : ℕ) ^ L := by
  have := Nat.one_le_two_pow (n := L)
  omega

/-- On the exponent chart, the upper target is the actual `9B-1` arm. -/
theorem chart_upper {L : ℕ} (hL : L ≡ 1 [MOD 18]) :
    powerUpper L + 1 = 9 * powerParent L := by
  have he := (two_pow_congruence (by decide : 0 < 1) L 1).mpr
    (hL.of_dvd (by decide : 2 * 3 ^ (1 - 1) ∣ 18))
  have hm : 2 ^ L ≡ 2 [MOD 3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using he
  unfold Nat.ModEq at hm
  unfold powerParent powerUpper
  omega

/-- The exact residue of `2^L` for a ternary guard of precision `r + 1`. -/
def exponentResidue (D A r : ℕ) : ZMod (3 ^ r) :=
  (((7 * (D : ℤ) - (A : ℤ)) / 3 : ℤ) : ZMod (3 ^ r)) * (16 * (D : ZMod (3 ^ r)))⁻¹

private theorem guard_coefficient {D A k : ℕ} (hk : D * 89 + A = 81 * k) :
    (7 * (D : ℤ) - (A : ℤ)) / 3 = 32 * (D : ℤ) - 27 * (k : ℤ) := by
  have hki : (D : ℤ) * 89 + A = 81 * (k : ℤ) := by exact_mod_cast hk
  omega

private theorem guard_factor_unit {D : ℕ} (hD : Nat.Coprime D 3) (r : ℕ) :
    IsUnit (16 * (D : ZMod (3 ^ r))) := by
  have hc : Nat.Coprime (16 * D) (3 ^ r) :=
    ((show Nat.Coprime 16 3 by decide).mul_left hD).pow_right r
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime _ _).mpr hc

/-- The centered endpoint guard is exactly the exponent congruence in the power chart. -/
theorem exponent_guard_iff {D A : ℕ} (hD : Nat.Coprime D 3) (hseed : 81 ∣ D * 89 + A)
    (r L : ℕ) : 3 ^ (r + 1) ∣ D * powerUpper L + A ↔
      (2 : ZMod (3 ^ r)) ^ L = exponentResidue D A r := by
  obtain ⟨k, hk⟩ := hseed
  set c := (7 * (D : ℤ) - (A : ℤ)) / 3
  have hc : c = 32 * (D : ℤ) - 27 * (k : ℤ) := guard_coefficient hk
  have hki : (D : ℤ) * 89 + A = 81 * (k : ℤ) := by exact_mod_cast hk
  have he : ((D * powerUpper L + A : ℕ) : ℤ) = 3 * (16 * (D : ℤ) * 2 ^ L - c) := by
    unfold powerUpper
    push_cast [Nat.cast_sub (seven_le L)]
    rw [hc]
    linear_combination hki
  have hiff : (3 ^ (r + 1) : ℕ) ∣ D * powerUpper L + A ↔
      (3 : ℤ) ^ r ∣ 16 * (D : ℤ) * 2 ^ L - c := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow, Nat.cast_ofNat, he, pow_succ',
      Int.mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)]
  let a := 16 * (D : ZMod (3 ^ r))
  have ha : IsUnit a := guard_factor_unit hD r
  have hcast : ((3 : ℤ) ^ r ∣ 16 * (D : ℤ) * 2 ^ L - c) ↔
      a * 2 ^ L = (c : ZMod (3 ^ r)) := by
    rw [show ((3 : ℤ) ^ r) = ((3 ^ r : ℕ) : ℤ) by simp only [Nat.cast_pow, Nat.cast_ofNat],
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hiff, hcast]
  change a * 2 ^ L = (c : ZMod (3 ^ r)) ↔ 2 ^ L = (c : ZMod (3 ^ r)) * a⁻¹
  constructor
  · intro h
    rw [← h, mul_right_comm, ZMod.mul_inv_of_unit _ ha, one_mul]
  · intro h
    rw [h, mul_left_comm, ZMod.mul_inv_of_unit _ ha, mul_one]

private theorem int_unit_of_not_dvd_three (c : ℤ) (hc : ¬ (3 : ℤ) ∣ c) (r : ℕ) :
    IsUnit (c : ZMod (3 ^ r)) := by
  have hn : ¬ (3 : ℕ) ∣ c.natAbs := fun h => hc (Int.ofNat_dvd_left.mpr h)
  have hu := (ZMod.isUnit_iff_coprime c.natAbs (3 ^ r)).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.pow_right r)
  cases c with
  | ofNat n =>
    change IsUnit (((n : ℤ) : ZMod (3 ^ r)))
    rw [Int.cast_natCast]
    simpa only [Int.natAbs_ofNat'] using hu
  | negSucc n => simpa [Int.cast_negSucc, Int.natAbs_negSucc, Nat.cast_succ] using hu.neg

private theorem exponentResidue_unit {D A : ℕ} (hD : Nat.Coprime D 3)
    (hseed : 81 ∣ D * 89 + A) (r : ℕ) : IsUnit (exponentResidue D A r) := by
  unfold exponentResidue
  obtain ⟨k, hk⟩ := hseed
  have hd : ¬ (3 : ℤ) ∣ (D : ℤ) := by
    exact_mod_cast (Nat.prime_three.coprime_iff_not_dvd.mp hD.symm)
  have hc : ¬ (3 : ℤ) ∣ (7 * (D : ℤ) - (A : ℤ)) / 3 := by
    rw [guard_coefficient hk]
    omega
  obtain ⟨u, hu⟩ := guard_factor_unit hD r
  rw [← hu, ZMod.inv_coe_unit]
  exact (int_unit_of_not_dvd_three _ hc r).mul u⁻¹.isUnit

private theorem centered_congruence {D A h x z : ℕ} (hD : Nat.Coprime D 3)
    (hx : 3 ^ h ∣ D*x + A) (hz : 3 ^ h ∣ D*z + A) : x ≡ z [MOD 3 ^ h] := by
  have hm : D*x + A ≡ D*z + A [MOD 3 ^ h] :=
    (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm
  exact Nat.ModEq.cancel_left_of_coprime (hD.symm.pow_left h) (Nat.ModEq.add_right_cancel' A hm)

/-- A centered ternary guard matching the reference at 89 cuts out one exponent class. -/
theorem exponent_progression {D A r : ℕ} (hr : 3 ≤ r) (hD : Nat.Coprime D 3)
    (hseed : 81 ∣ D * 89 + A) :
    ∃ ell : ℕ, ell ≡ 1 [MOD 18] ∧ ∀ L : ℕ,
      (3 ^ (r + 1) ∣ D * powerUpper L + A ↔ L ≡ ell [MOD 2 * 3 ^ (r - 1)]) := by
  have hr' : 0 < r := by omega
  obtain ⟨ell, hell⟩ := two_pow_surjects_units hr' (exponentResidue_unit hD hseed r)
  have hiff (L : ℕ) : 3 ^ (r + 1) ∣ D * powerUpper L + A ↔
      L ≡ ell [MOD 2 * 3 ^ (r - 1)] := by
    rw [exponent_guard_iff hD hseed r L, ← hell, two_pow_congruence hr']
  refine ⟨ell, ?_, hiff⟩
  have hd : 81 ∣ D * powerUpper ell + A :=
    (pow_dvd_pow 3 (by omega : 4 ≤ r + 1)).trans ((hiff ell).mpr (Nat.ModEq.refl ell))
  have hm : powerUpper ell ≡ 89 [MOD 81] := centered_congruence (h := 4) hD hd hseed
  have hm' : 48 * 2 ^ ell ≡ 48 * 2 [MOD 81] := by
    simpa [powerUpper, Nat.sub_add_cancel (seven_le ell)] using hm.add_right 7
  have hpow : 2 ^ ell ≡ 2 [MOD 27] := hm'.cancel_left_div_gcd (by decide : 0 < 81)
  apply (two_pow_congruence (by decide : 0 < 3) ell 1).mp
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hpow
  simpa using hcast

/-- The dyadic divisibility test is sufficient for actual realization of a word. -/
theorem runs_iterate_iff_dvd (w : List Bool) (y : ℕ) :
    Runs w y (shortcutStep^[w.length] y) ↔ 2 ^ w.length ∣ 3 ^ odds w * y + offset w := by
  constructor
  · intro h
    rw [← (runs_iff_affine _ _ _).mp h]
    exact dvd_mul_right _ _
  · rintro ⟨x, hx⟩
    have h := (runs_iff_affine w y x).mpr hx.symm
    rwa [iterate_of_runs h]

/-- The odd padding used to make a suffix expansive. -/
def prependOdds (r : ℕ) (w : List Bool) : List Bool := List.replicate r true ++ w

private theorem prependOdds_data (r : ℕ) (w : List Bool) :
    (prependOdds r w).length = r + w.length ∧ odds (prependOdds r w) = r + odds w := by
  simp [prependOdds, odds_append, odds_odd_block]

/-- Every suffix can be made expansive by choosing the least odd padding. -/
theorem least_expansive_prefix (w : List Bool) :
    ∃ r, 2 ^ (prependOdds r w).length < 3 ^ odds (prependOdds r w) ∧
      ∀ s < r, 3 ^ odds (prependOdds s w) ≤ 2 ^ (prependOdds s w).length := by
  have h : ∃ r, 2 ^ (prependOdds r w).length < 3 ^ odds (prependOdds r w) := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((2 : ℚ) ^ w.length / 3 ^ odds w)
      (by norm_num : (1 : ℚ) < 3 / 2)
    have hr' : (2 : ℚ) ^ w.length * 2 ^ r < 3 ^ odds w * 3 ^ r := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
      simpa only [mul_comm ((3 : ℚ) ^ r) ((3 : ℚ) ^ odds w)] using hr
    refine ⟨r, ?_⟩
    obtain ⟨h₁, h₂⟩ := prependOdds_data r w
    rw [h₁, h₂, add_comm r w.length, add_comm r (odds w), pow_add, pow_add]
    exact_mod_cast hr'
  exact ⟨Nat.find h, Nat.find_spec h, fun s hs => le_of_not_gt (Nat.find_min h hs)⟩

/-- Every expansive word eventually reaches the original-wallet slope, at a least positive count. -/
theorem least_repetition {w : List Bool} (hexp : 2 ^ w.length < 3 ^ odds w) :
    ∃ N, 0 < N ∧ 9 * 196609 * 2 ^ (w.length * N) < 3 ^ (odds w * N) ∧
      ∀ n < N, 3 ^ (odds w * n) ≤ 9 * 196609 * 2 ^ (w.length * n) := by
  have h : ∃ N, 9 * 196609 * 2 ^ (w.length * N) < 3 ^ (odds w * N) := by
    have hd : (1 : ℚ) < 3 ^ odds w / 2 ^ w.length := by
      rw [lt_div_iff₀ (by positivity), one_mul]
      exact_mod_cast hexp
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (9 * 196609 : ℚ) hd
    rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul, ← pow_mul] at hN
    exact ⟨N, by exact_mod_cast hN⟩
  have hN := Nat.find_spec h
  have hp : 0 < Nat.find h := by
    by_contra! hz
    have he : Nat.find h = 0 := by omega
    rw [he] at hN
    norm_num at hN
  exact ⟨Nat.find h, hp, hN, fun n hn => le_of_not_gt (Nat.find_min h hn)⟩

/-- The slope inequality pays any positive predecessor certified by this repeated word. -/
theorem paid_of_run {w : List Bool} {N L y : ℕ}
    (hprice : 9 * 196609 * 2 ^ (w.length * N) < 3 ^ (odds w * N))
    (hL : L ≡ 1 [MOD 18]) (hy : 0 < y) (hrun : Runs (repeated w N) y (powerUpper L)) :
    196609 * y < powerParent L := by
  have ha := (runs_iff_affine _ _ _).mp hrun
  rw [repeated_length, repeated_odds] at ha
  have hc : 2 ^ (w.length * N) * (9 * 196609 * y) < 2 ^ (w.length * N) * powerUpper L := by
    calc
      _ = (9 * 196609 * 2 ^ (w.length * N)) * y := by ring
      _ < 3 ^ (odds w * N) * y := Nat.mul_lt_mul_of_pos_right hprice hy
      _ ≤ _ := by rw [ha]; exact Nat.le_add_right _ _
  have ht := Nat.lt_of_mul_lt_mul_left hc
  have he := chart_upper hL
  omega

/-- Ternary replay at 89 gives the lower price for every short positive inverse. -/
theorem short_above_wallet {L h j z : ℕ} (hL : 19 ≤ L) (hj : j ≤ h)
    (hres : powerUpper L ≡ 89 [MOD 3 ^ h]) (hpath : shortcutStep^[j] z = powerUpper L) :
    powerParent L < 196609 * z := by
  let q := shortcutOddCount j z
  have hx : 89 ≤ powerUpper L := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ L by omega)
    norm_num at hp
    unfold powerUpper
    omega
  have hr : powerUpper L ≡ 89 [MOD 3 ^ q] :=
    hres.of_dvd (pow_dvd_pow 3 ((shortcutOddCount_le j z).trans hj))
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hx).mp hr.symm
  have ht' : powerUpper L = 89 + 3 ^ q * t := by omega
  obtain ⟨u, hu, hu_end, hu_count, hu_start⟩ :=
    shortcut_inverse_replay j z 89 t (by decide) (hpath.trans ht')
  have hslope := shortcutSlope_mul_le_shortcutIterate j u
  rw [shortcutSlope_eq_three_pow, hu_count, hu_end] at hslope
  have hscale : 3 ^ q ≤ 2 ^ j * 89 :=
    (Nat.le_mul_of_pos_right _ hu).trans hslope
  have hb : powerParent L < powerUpper L := by
    have := Nat.one_le_two_pow (n := L)
    unfold powerParent powerUpper
    omega
  calc
    powerParent L < powerUpper L := hb
    _ = 89 + 3 ^ q * t := ht'
    _ ≤ 89 * u + (2 ^ j * 89) * t := by
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.mul_le_mul_right t hscale)
    _ = 89 * z := by rw [hu_start]; ring
    _ ≤ 196609 * z := Nat.mul_le_mul_right z (by decide)

/-- Any sufficiently large target in the guard has positive inverse numerator. -/
theorem positive_numerator_of_large {w : List Bool} {N x : ℕ}
    (hexp : 2 ^ w.length < 3 ^ odds w) (hg : 3 ^ (odds w * N) ∣ delta w * x + offset w)
    (hx : 3 ^ (odds w * N) * offset w < x) :
    offset w < 2 ^ (w.length * N) * ((delta w * x + offset w) / 3 ^ (odds w * N)) := by
  set Q := 3 ^ (odds w * N)
  have hQ : 0 < Q := by positivity
  obtain ⟨q, hq⟩ := hg
  rw [hq, Nat.mul_div_cancel_left _ hQ]
  have hd : 0 < delta w := Nat.sub_pos_of_lt hexp
  have hle : x ≤ Q * q := by
    rw [← hq]
    exact (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)
  exact (Nat.lt_of_mul_lt_mul_left (hx.trans_le hle)).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))

/-- A whole exponent progression preserves both the original payment and the short-clock obstruction. -/
theorem paid_progression {w : List Bool} {h N : ℕ} (hh : 4 ≤ h) (hprec : h ≤ odds w * N)
    (hexp : 2 ^ w.length < 3 ^ odds w)
    (hseed : 3 ^ h ∣ delta w * 89 + offset w)
    (hprice : 9 * 196609 * 2 ^ (w.length * N) < 3 ^ (odds w * N)) :
    ∃ ell, ell ≡ 1 [MOD 18] ∧
      (∀ L, 3 ^ (odds w * N) ∣ delta w * powerUpper L + offset w ↔
        L ≡ ell [MOD 2 * 3 ^ (odds w * N - 2)]) ∧
      ∀ L, 19 ≤ L → L ≡ ell [MOD 2 * 3 ^ (odds w * N - 2)] →
        (offset w < 2 ^ (w.length * N) *
          ((delta w * powerUpper L + offset w) / 3 ^ (odds w * N))) →
        (∃ y, 0 < y ∧ Runs (repeated w N) y (powerUpper L) ∧ 196609 * y < powerParent L) ∧
        ∀ j ≤ h, ∀ z, shortcutStep^[j] z = powerUpper L → powerParent L < 196609 * z := by
  let r := odds w * N - 1
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hd := delta_coprime hexp
  have hseed' : 81 ∣ delta w * 89 + offset w := (pow_dvd_pow 3 hh).trans hseed
  obtain ⟨ell, he18, he⟩ := exponent_progression hr hd hseed'
  have hre : r + 1 = odds w * N := by dsimp [r]; omega
  have hrmod : r - 1 = odds w * N - 2 := by dsimp [r]; omega
  rw [hre, hrmod] at he
  refine ⟨ell, he18, he, ?_⟩
  intro L hL hm hpos
  have h18 : L ≡ 1 [MOD 18] := by
    apply (hm.of_dvd ?_).trans he18
    exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega : 2 ≤ odds w * N - 2))
  have hg := (he L).mpr hm
  have hres := centered_congruence hd ((pow_dvd_pow 3 hprec).trans hg) hseed
  obtain ⟨y, hy, hrun⟩ := (repeat_inverse_iff hexp N (powerUpper L)).mpr ⟨hg, hpos⟩
  exact ⟨⟨y, hy, hrun, paid_of_run hprice h18 hy hrun⟩,
    fun _ hj _ hz => short_above_wallet hL hj hres hz⟩

/-- For every clock cutoff and every lower bound on the exponent, the original-wallet
upper payment is possible, and all shortcut predecessors at the cutoff are too expensive. -/
theorem cofinal_unbounded_inverse_clocks (H M : ℕ) :
    ∃ L, M ≤ L ∧ 19 ≤ L ∧ L ≡ 1 [MOD 18] ∧
      (∃ j y, H < j ∧ 0 < y ∧ shortcutStep^[j] y = powerUpper L ∧ 196609 * y < powerParent L) ∧
      ∀ j ≤ H, ∀ z, shortcutStep^[j] z = powerUpper L → powerParent L < 196609 * z := by
  let h := max 4 H
  have hh : 4 ≤ h := le_max_left _ _
  have hH : H ≤ h := le_max_right _ _
  obtain ⟨σ, z, hz, -, -, hσ⟩ := suffix_exists h (x := 89) (by decide) (by decide)
  obtain ⟨r, hexp, -⟩ := least_expansive_prefix σ
  let w := prependOdds r σ
  obtain ⟨N, hN, hprice, -⟩ := least_repetition hexp
  have hseed : 3 ^ h ∣ delta w * 89 + offset w := by
    rw [← hz]
    exact suffix_center hσ hexp
  have hprec : h ≤ odds w * N := by
    change h ≤ odds (prependOdds r σ) * N
    rw [(prependOdds_data r σ).2, hz]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hN)
  obtain ⟨ell, hell, hguard, hall⟩ := paid_progression hh hprec hexp hseed hprice
  let P := 2 * 3 ^ (odds w * N - 2)
  let C := max (max M 19) (3 ^ (odds w * N) * offset w + 1)
  let L := ell + P * C
  have hP : 0 < P := by positivity
  have hCL : C ≤ L := (Nat.le_mul_of_pos_left _ hP).trans (Nat.le_add_left _ _)
  have hM : M ≤ L := ((le_max_left M 19).trans (le_max_left _ _)).trans hCL
  have hL : 19 ≤ L := ((le_max_right M 19).trans (le_max_left _ _)).trans hCL
  have hm : L ≡ ell [MOD P] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl ell)
  have h18 : L ≡ 1 [MOD 18] := by
    apply (hm.of_dvd ?_).trans hell
    exact Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 (by omega : 2 ≤ odds w * N - 2))
  have hx : 3 ^ (odds w * N) * offset w < powerUpper L := by
    have hcx : 3 ^ (odds w * N) * offset w + 1 ≤ L := (le_max_right _ _).trans hCL
    have hpow := Nat.lt_two_pow_self (n := L)
    unfold powerUpper
    omega
  have hp := positive_numerator_of_large hexp ((hguard L).mpr hm) hx
  obtain ⟨⟨y, hy, hrun, hpaid⟩, hshort⟩ := hall L hL hm hp
  have hpath : shortcutStep^[w.length * N] y = powerUpper L := by
    simpa only [repeated_length] using iterate_of_runs hrun
  have hlong : H < w.length * N := by
    by_contra! hs
    exact (not_lt_of_ge (hshort _ (hs.trans hH) y hpath).le) hpaid
  exact ⟨L, hM, hL, h18, ⟨w.length * N, y, hlong, hy, hpath, hpaid⟩,
    fun _ hj => hshort _ (hj.trans hH)⟩

/-- `OOOEOOEOEEO`, with `true` marking an odd input. -/
def concreteWord : List Bool := [true, true, true, false, true, true, false, true, false, false, true]

theorem concrete_suffix : Runs [true, true, false, true, false, false, true] 139 89 :=
  (runs_iff_affine _ _ _).mpr (by decide)

theorem concrete_parameters :
    2 ^ concreteWord.length = 2048 ∧ 3 ^ odds concreteWord = 2187 ∧
      offset concreteWord = 3667 ∧ delta concreteWord = 139 := by decide

/-- The first repetition count meeting the uniform slope price is 220. -/
theorem concrete_least_repetition :
    9 * 196609 * 2 ^ (concreteWord.length * 220) < 3 ^ (odds concreteWord * 220) ∧
      ∀ n < 220, 3 ^ (odds concreteWord * n) ≤ 9 * 196609 * 2 ^ (concreteWord.length * n) := by
  obtain ⟨hp, hq, -, -⟩ := concrete_parameters
  simp only [pow_mul, hp, hq]
  refine ⟨by norm_num1, ?_⟩
  intro n hn
  have h219 : (2187 : ℕ) ^ 219 ≤ 9 * 196609 * 2048 ^ 219 := by norm_num1
  let d := 219 - n
  have he : n + d = 219 := by dsimp [d]; omega
  rw [← he, pow_add, pow_add] at h219
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2048 ^ d by positivity)
  calc
    2187 ^ n * 2048 ^ d ≤ 2187 ^ n * 2187 ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
    _ ≤ 9 * 196609 * (2048 ^ n * 2048 ^ d) := h219
    _ = (9 * 196609 * 2048 ^ n) * 2048 ^ d := by ring

/-- The factor of six in the concrete centered target removes exactly one ternary digit. -/
theorem concrete_guard (L : ℕ) :
    3 ^ (odds concreteWord * 220) ∣ delta concreteWord * powerUpper L + offset concreteWord ↔
      3 ^ 1539 ∣ 1112 * 2 ^ L + 449 := by
  obtain ⟨-, -, ha, hd⟩ := concrete_parameters
  rw [ha, hd, show odds concreteWord * 220 = 1540 by decide]
  have he : 139 * powerUpper L + 3667 = 3 * (2 * (1112 * 2 ^ L + 449)) := by
    unfold powerUpper
    have := Nat.sub_add_cancel (seven_le L)
    omega
  rw [he, show (3 : ℕ) ^ 1540 = 3 * 3 ^ 1539 from pow_succ' 3 1539,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
  exact ⟨((show Nat.Coprime 3 2 by decide).pow_left 1539).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h 2⟩

private theorem positive_numerator_of_offset_lt {A P Q t : ℕ}
    (hQ : 0 < Q) (ht : 0 < t) (hAP : A < P) (hd : Q ∣ t) : A < P * (t / Q) := by
  obtain ⟨q, hq⟩ := hd
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun hz => by
    rw [hz, Nat.mul_zero] at hq
    exact (Nat.ne_of_gt ht) hq
  rw [hq, Nat.mul_div_cancel_left _ hQ]
  exact hAP.trans_le (Nat.le_mul_of_pos_right _ hqpos)

/-- The concrete guard is one exponent class and pays by the certified 2420-step word. -/
theorem concrete_certificate :
    ∃ ell, ell ≡ 1 [MOD 18] ∧
      (∀ L, 3 ^ 1539 ∣ 1112 * 2 ^ L + 449 ↔ L ≡ ell [MOD 2 * 3 ^ 1538]) ∧
      ∀ L, 19 ≤ L → 3 ^ 1539 ∣ 1112 * 2 ^ L + 449 →
        (∃ y, 0 < y ∧ Runs (repeated concreteWord 220) y (powerUpper L) ∧
          shortcutStep^[2420] y = powerUpper L ∧ 196609 * y < powerParent L) ∧
        ∀ j ≤ 4, ∀ z, shortcutStep^[j] z = powerUpper L → powerParent L < 196609 * z := by
  have hexp : 2 ^ concreteWord.length < 3 ^ odds concreteWord := by decide
  have hseed : 3 ^ 4 ∣ delta concreteWord * 89 + offset concreteWord := by decide
  obtain ⟨ell, he18, hclass, hpay⟩ := paid_progression (w := concreteWord) (N := 220)
    (by decide : 4 ≤ 4) (by decide) hexp hseed concrete_least_repetition.1
  have hmod : odds concreteWord * 220 - 2 = 1538 := by decide
  refine ⟨ell, he18, ?_, ?_⟩
  · intro L
    simpa only [hmod] using (concrete_guard L).symm.trans (hclass L)
  intro L hL hg
  have hd := (concrete_guard L).mpr hg
  have hA := concrete_parameters.2.2.1
  have hsum : 0 < delta concreteWord * powerUpper L + offset concreteWord := by
    rw [hA]
    exact (by decide : 0 < 3667).trans_le (Nat.le_add_left _ _)
  have hpow_lt : offset concreteWord < 2 ^ (concreteWord.length * 220) := by
    rw [hA, show concreteWord.length * 220 = 2420 by decide]
    exact (by norm_num : 3667 < (2 : ℕ) ^ 12).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide : 12 ≤ 2420))
  have hpos := positive_numerator_of_offset_lt (by positivity) hsum hpow_lt hd
  obtain ⟨⟨y, hy, hrun, hp⟩, hshort⟩ := hpay L hL ((hclass L).mp hd) hpos
  have hclock : concreteWord.length * 220 = 2420 := by decide
  have hit : shortcutStep^[2420] y = powerUpper L := by
    simpa only [repeated_length, hclock] using iterate_of_runs hrun
  exact ⟨⟨y, hy, hrun, hit, hp⟩, hshort⟩

#print axioms runs_iff_affine
#print axioms repeat_inverse_iff
#print axioms orderOf_two
#print axioms exponent_guard_iff
#print axioms cofinal_unbounded_inverse_clocks
#print axioms concrete_least_repetition
#print axioms concrete_certificate

end CollatzConjecture.TriplingDyadicInversePeriods
