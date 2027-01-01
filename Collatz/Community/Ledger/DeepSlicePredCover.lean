import Collatz.Community.Ledger.DeepSlicePredWitness
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

/-! A finite predecessor menu would yield a priced word at the dyadic
witness. This uses integer translation of the word and a single
congruence modulo a power of three. -/

namespace CollatzConjecture.DeepSlicePredCover

open DeepSliceOrbitChecker DeepSlicePredWitness

def denominator : List Letter → ℤ
  | [] => 1
  | .double :: w => denominator w
  | .inverse :: w => 3 * denominator w

theorem denominator_pos (w : List Letter) : 0 < denominator w := by
  induction w with
  | nil => decide
  | cons l w ih => cases l <;> simp [denominator, ih]

def affordable (w : List Letter) : Prop :=
  2 * (2 : ℤ) ^ w.length ≤ 9 * 196609 * denominator w

theorem numerator_bound {x y : ℤ} {w : List Letter} (hr : run x w = some y) :
    denominator w * y ≤ 2 ^ w.length * x := by
  induction w generalizing x with
  | nil =>
    have he : x = y := Option.some.inj hr
    simp [denominator, he]
  | cons l w ih =>
    cases l with
    | double =>
      have hp : run (2 * x) w = some y := by simpa [run, applyLetter] using hr
      calc
        _ = denominator w * y := rfl
        _ ≤ 2 ^ w.length * (2 * x) := ih hp
        _ = _ := by rw [List.length_cons, pow_succ]; ring
    | inverse =>
      cases hstep : applyLetter x .inverse with
      | none => simp [run, hstep] at hr
      | some z =>
        have hn : run z w = some y := by simpa [run, hstep] using hr
        have he := inverse_exact hstep
        calc
          _ = 3 * (denominator w * y) := by simp [denominator, mul_assoc]
          _ ≤ 3 * (2 ^ w.length * z) := mul_le_mul_of_nonneg_left (ih hn) (by decide)
          _ = 2 ^ w.length * (2 * x - 1024) := by rw [← he]; ring
          _ ≤ 2 ^ w.length * (2 * x) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          _ = _ := by rw [List.length_cons, pow_succ]; ring

theorem price_at_witness {w : List Letter} {y : ℤ}
    (hw : affordable w) (hr : run 1557607 w = some y) :
    2 * y ≤ 9 * 196609 * 1557607 := by
  have h : denominator w * (2 * y) ≤ denominator w * (9 * 196609 * 1557607) := calc
    _ = 2 * (denominator w * y) := by ring
    _ ≤ 2 * (2 ^ w.length * 1557607) :=
      mul_le_mul_of_nonneg_left (numerator_bound hr) (by decide)
    _ = (2 * 2 ^ w.length) * 1557607 := by ring
    _ ≤ (9 * 196609 * denominator w) * 1557607 :=
      mul_le_mul_of_nonneg_right hw (by decide)
    _ = _ := by ring
  exact le_of_mul_le_mul_left h (denominator_pos w)

theorem translate_letter {x y : ℤ} {l : Letter} (hr : applyLetter x l = some y)
    (j : ℕ) (a : ℤ) :
    ∃ b : ℤ, applyLetter (x + 3 ^ (j + 1) * a) l = some (y + 3 ^ j * b) := by
  cases l with
  | double =>
    have hy : 2 * x = y := Option.some.inj hr
    refine ⟨6 * a, ?_⟩
    simp only [applyLetter, Option.some.injEq, pow_succ]
    rw [← hy]
    ring
  | inverse =>
    have he := inverse_exact hr
    let s : ℤ := 3 ^ j * a
    have hx : x + 3 ^ (j + 1) * a = x + 3 * s := by
      simp only [s, pow_succ]
      ring
    refine ⟨2 * a, ?_⟩
    rw [hx]
    have hd : (2 * (x + 3 * s) - 1024) % 3 = 0 := by omega
    have hq : (2 * (x + 3 * s) - 1024) / 3 = y + 2 * s := by omega
    simp only [applyLetter, ite_eq_left hd, hq, Option.some.injEq, s]
    ring

theorem translate_word {x y : ℤ} {w : List Letter} (hr : run x w = some y)
    (k : ℕ) (a : ℤ) :
    ∃ b : ℤ, run (x + 3 ^ (w.length + k) * a) w = some (y + 3 ^ k * b) := by
  induction w generalizing x a with
  | nil =>
    have hy : x = y := Option.some.inj hr
    exact ⟨a, by simp [run, hy]⟩
  | cons l w ih =>
    cases hf : applyLetter x l with
    | none => simp [run, hf] at hr
    | some z =>
      have hz : run z w = some y := by simpa [run, hf] using hr
      obtain ⟨b, hb⟩ := translate_letter hf (w.length + k) a
      obtain ⟨c, hc⟩ := ih hz b
      have hl : (l :: w).length + k = (w.length + k) + 1 := by
        simp only [List.length_cons]
        omega
      refine ⟨c, ?_⟩
      rw [hl, run, hb]
      exact hc

private theorem word_shape (w : List Letter) :
    (∃ e, w = List.replicate e .inverse) ∨
      ∃ u e, w = u ++ [Letter.double] ++ List.replicate e .inverse := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons l w ih =>
    rcases ih with ⟨e, rfl⟩ | ⟨u, e, rfl⟩
    · cases l with
      | double => exact Or.inr ⟨[], e, rfl⟩
      | inverse => exact Or.inl ⟨e + 1, rfl⟩
    · exact Or.inr ⟨l :: u, e, rfl⟩

theorem tower_normal_form {z m : ℕ} {w : List Letter}
    (hz : 0 < z) (hm : (m + 1) % 128 = 0)
    (hw : run (1024 * (z : ℤ)) w = some (1024 * (m : ℤ))) :
    (∃ e < 7, w = List.replicate e .inverse) ∨
      ∃ u, w = u ++ List.replicate 7 .inverse := by
  have cut (e : ℕ) (h : 7 ≤ e) :
      List.replicate e Letter.inverse =
        List.replicate (e - 7) .inverse ++ List.replicate 7 .inverse := by
    conv_lhs => rw [show e = e - 7 + 7 by omega]
    exact List.replicate_add (e - 7) 7 _
  rcases word_shape w with ⟨e, rfl⟩ | ⟨p, e, rfl⟩
  · by_cases he : e < 7
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨List.replicate (e - 7) .inverse, cut e (by omega)⟩
  · by_cases he : e < 7
    · obtain ⟨t, ht, hu⟩ := run_split hw
      obtain ⟨q, hq, hl⟩ := run_split ht
      obtain ⟨r, _, hr, _⟩ := integral_run hz hq
      rw [hr] at hl
      have htwo : t = 1024 * (2 * (r : ℤ)) := by
        simp [run, applyLetter] at hl
        omega
      have hrel := tower_relation e hu
      rw [htwo] at hrel
      interval_cases e <;> norm_num [← mul_assoc] at hrel <;> omega
    · refine Or.inr ⟨(p ++ [Letter.double]) ++ List.replicate (e - 7) .inverse, ?_⟩
      rw [cut e (by omega)]
      simp only [List.append_assoc]

theorem residue_witness (k threshold : ℕ) (hk : 0 < k) :
    ∃ z : ℕ, threshold < z ∧ z % 3 ≠ 0 ∧
      ∃ a : ℤ, 1557607 = 1024 * (z : ℤ) + 3 ^ k * a := by
  have cop : Nat.Coprime 1024 (3 ^ k) := (by decide : Nat.Coprime 1024 3).pow_right k
  have bez := Nat.gcd_eq_gcd_ab 1024 (3 ^ k)
  rw [cop.gcd_eq_one] at bez
  push_cast at bez
  let u := Nat.gcdA 1024 (3 ^ k)
  let v := Nat.gcdB 1024 (3 ^ k)
  let modl : ℤ := 3 ^ k
  have hb : 1 = 1024 * u + modl * v := bez
  let raw : ℤ := 1557607 * u
  let t : ℤ := (threshold : ℤ) + 1
  let pos : ℤ := raw % modl + modl * t
  have hm : 0 < modl := by dsimp [modl]; positivity
  have hp : (threshold : ℤ) < pos := by
    have hn := Int.emod_nonneg raw (ne_of_gt hm)
    have hmul : 1 * t ≤ modl * t :=
      mul_le_mul_of_nonneg_right (by omega) (by dsimp [t]; positivity)
    dsimp [pos, t] at *
    omega
  let z := pos.toNat
  have hz : (z : ℤ) = pos := Int.toNat_of_nonneg (by omega)
  have hzp : threshold < z := by omega
  let a := 1557607 * v + 1024 * (raw / modl - t)
  have he : (1557607 : ℤ) = 1024 * (z : ℤ) + modl * a := calc
    _ = (1557607 : ℤ) * (1024 * u + modl * v) := by rw [← hb]; ring
    _ = 1024 * raw + modl * (1557607 * v) := by dsimp [raw]; ring
    _ = 1024 * (z : ℤ) + modl * a := by
      rw [hz]
      dsimp [pos, a]
      conv_lhs =>
        rw [show raw = raw % modl + modl * (raw / modl) from
          (Int.emod_add_mul_ediv raw modl).symm]
      ring
  have hunit : z % 3 ≠ 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    dsimp [modl] at he
    rw [pow_succ] at he
    have hdiv : (1557607 : ℤ) % 3 = (1024 * (z : ℤ)) % 3 := by
      rw [he]
      have hr : (3 : ℤ) ^ j * 3 * a = 3 * ((3 : ℤ) ^ j * a) := by ring
      rw [hr]
      omega
    omega
  exact ⟨z, hzp, hunit, a, he⟩

def precision : List (List Letter) → ℕ
  | [] => 5
  | w :: ws => w.length + precision ws

theorem precision_min (ws : List (List Letter)) : 5 ≤ precision ws := by
  induction ws with
  | nil => decide
  | cons w ws ih => simp only [precision]; omega

theorem precision_of_mem {w : List Letter} {ws : List (List Letter)} (hw : w ∈ ws) :
    w.length + 5 ≤ precision ws := by
  induction ws with
  | nil => simp at hw
  | cons u ws ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · have h := precision_min ws
      simp only [precision]
      omega
    · have h := ih hw
      simp only [precision]
      omega

set_option maxHeartbeats 1000000 in
/-- At every depth E at least seven, a finite menu satisfying the predecessor
price, ternary target, and dyadic target would contradict orbit avoidance. -/
theorem no_finite_menu
    (avoid : ∀ m, m % 31104 = 20479 → m ≤ 1345779292 → ∀ i, bad (T^[i] m) = false)
    (E threshold : ℕ) (hE : 7 ≤ E) (ws : List (List Letter)) :
    ¬ (∀ z : ℕ, threshold < z → z % 3 ≠ 0 →
      ∃ w ∈ ws, affordable w ∧ ∃ m : ℕ, m % 243 = 67 ∧ (m + 1) % (2 ^ E) = 0 ∧
        run (1024 * (z : ℤ)) w = some (1024 * (m : ℤ))) := by
  intro cover
  obtain ⟨z, hz, hzunit, a, ha⟩ :=
    residue_witness (precision ws) threshold (by have h := precision_min ws; omega)
  obtain ⟨w, hw, hp, m, hm3, hmE, hr⟩ := cover z hz hzunit
  have hm7 : (m + 1) % 128 = 0 := by
    have hd : 2 ^ E ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmE
    have hb : (128 : ℕ) ∣ 2 ^ E :=
      Nat.pow_dvd_pow _ hE
    exact Nat.mod_eq_zero_of_dvd (dvd_trans hb hd)
  have hprec := precision_of_mem hw
  let d := precision ws - (w.length + 5)
  have hd : precision ws = w.length + 5 + d := by dsimp [d]; omega
  rw [hd, pow_add, mul_assoc] at ha
  obtain ⟨b, hb⟩ := translate_word hr 5 (3 ^ d * a)
  rw [← ha] at hb
  have ht : target (1024 * (m : ℤ) + 3 ^ 5 * b) := by
    unfold target
    norm_num
    omega
  rcases tower_normal_form (by omega : 0 < z) hm7 hr with ⟨e, he, rfl⟩ | ⟨u, rfl⟩
  · exact no_short_word he hb ht
  · exact no_normalized_word avoid hb ht (price_at_witness hp hb)

#print axioms no_finite_menu

end CollatzConjecture.DeepSlicePredCover
