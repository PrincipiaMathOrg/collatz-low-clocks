import Collatz.Community.Ledger.DeepSliceOrbitChecker
import Collatz.Community.Ledger.DeepSlicePredSixData
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The predecessor-cover obstruction at depth six, conditional on one orbit check

Findings note n-d26a9c04b7 (part lean-c5d94db0ad5f). This file follows the landed depth-seven
files `DeepSlicePredWitness` and `DeepSlicePredCover` (witness `1557607/1024`) at the dyadic
point `beta = 22517425489277 / 2^27`. An integer `x` denotes the rational `x / 2^27`; the
definitions and the kernel-checked finite facts are in `DeepSlicePredSixData`.

* `no_normalized_word`: no legal word `U I^6` at `beta` ends at `67 mod 243` within the price
  cap, provided no slice member `m ≡ 4927 (mod 15552)`, `m ≤ 148431049928`, has a state on its
  shortcut orbit (`avoid`).
* `tower_normal_form`: a word between integers that ends at `-1 mod 64` is a pure tower `I^e`
  with `e < 6` or ends in `I^6`.
* `no_finite_menu_six`: under `avoid`, for every `E ≥ 6` no finite menu of predecessor words
  serves every large `z` prime to 3.

The hypothesis `avoid` is a computed fact of the note (9,544,178 orbits, 1,845,787,248 shortcut
steps). It is not proved here and cannot be checked on the build server; it stays an explicit
hypothesis. Nothing in this file bears on whether the slice statement itself is true. -/

namespace CollatzConjecture.DeepSlicePredSix

open DeepSliceOrbitChecker (T)

theorem T_double (n : ℕ) : T (2 * n) = n := by
  unfold T
  split <;> omega

theorem T_inv {n m : ℕ} (h : 3 * m + 1 = 2 * n) : T m = n := by
  unfold T
  split <;> omega

theorem residue_iff (m : ℕ) :
    (m % 243 = 67 ∧ (m + 1) % 64 = 0) ↔ m % 15552 = 4927 := by omega

theorem run_append (x : ℤ) (u w : List Letter) :
    run x (u ++ w) = (run x u).bind fun y => run y w := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih =>
    simp only [List.cons_append, run]
    cases applyLetter x l <;> simp [ih]

theorem run_split {x y : ℤ} {u w : List Letter}
    (h : run x (u ++ w) = some y) :
    ∃ z, run x u = some z ∧ run z w = some y := by
  rw [run_append] at h
  cases hu : run x u with
  | none => simp [hu] at h
  | some z => exact ⟨z, rfl, by simpa [hu] using h⟩

theorem run_mem_front {x y : ℤ} {w : List Letter} (h : run x w = some y) :
    y ∈ frontFrom w.length x := by
  induction w generalizing x with
  | nil => simpa [run, frontFrom] using h.symm
  | cons l w ih =>
    cases hfirst : applyLetter x l with
    | none => simp [run, hfirst] at h
    | some z =>
      simp only [List.length_cons, frontFrom, List.mem_flatMap]
      refine ⟨z, ?_, ih (by simpa [run, hfirst] using h)⟩
      exact List.mem_filterMap.mpr ⟨l, by cases l <;> simp, hfirst⟩

theorem inverse_exact {x y : ℤ} (h : applyLetter x .inverse = some y) :
    3 * y = 2 * x - 134217728 := by
  change (if (2 * x - 134217728) % 3 = 0 then some ((2 * x - 134217728) / 3) else none)
    = some y at h
  by_cases he : (2 * x - 134217728) % 3 = 0
  · rw [ite_eq_left he] at h
    have hq := Option.some.inj h
    omega
  · rw [ite_eq_right he] at h
    exact absurd h (by simp)

theorem tower_relation {x y : ℤ} (e : ℕ)
    (h : run x (List.replicate e Letter.inverse) = some y) :
    2 ^ e * (x + 134217728) = 3 ^ e * (y + 134217728) := by
  induction e generalizing x with
  | zero => simpa [run] using (Option.some.inj h)
  | succ e ih =>
    rw [List.replicate_succ, run] at h
    cases hfirst : applyLetter x .inverse with
    | none => simp [hfirst] at h
    | some z =>
      have he := inverse_exact hfirst
      have hr := ih (x := z) (by simpa [hfirst] using h)
      have hn : 2 * (x + 134217728) = 3 * (z + 134217728) := by omega
      calc
        _ = 2 ^ e * (2 * (x + 134217728)) := by ring
        _ = 3 * (2 ^ e * (z + 134217728)) := by rw [hn]; ring
        _ = 3 * (3 ^ e * (y + 134217728)) := by rw [hr]
        _ = _ := by ring

theorem tower_hits_of_target {x y : ℤ} {e : ℕ}
    (h : run x (List.replicate e Letter.inverse) = some y) (ht : target y) :
    towerRemainder x e = 0 := by
  have he := tower_relation e h
  have hd : (243 : ℤ) ∣ (y - 67 * 134217728) := Int.dvd_of_emod_eq_zero ht
  obtain ⟨k, hk⟩ := hd
  have hy : y = 67 * 134217728 + 243 * k := by omega
  unfold towerRemainder
  apply Int.emod_eq_zero_of_dvd
  refine ⟨k, ?_⟩
  rw [he, hy]
  ring

theorem front_integral :
    ∀ x ∈ frontFrom 27 22517425489277, ∃ n ∈ states, 0 < n ∧ x = 134217728 * (n : ℤ) := by
  intro x hx
  obtain ⟨hpos, hdiv⟩ := front_divisible x hx
  have h0 : 0 ≤ x / 134217728 := by omega
  have hc : ((x / 134217728).toNat : ℤ) = x / 134217728 := Int.toNat_of_nonneg h0
  have hmem : (x / 134217728).toNat ∈ states := by
    unfold states
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  refine ⟨(x / 134217728).toNat, hmem, ?_, ?_⟩
  · omega
  · omega

theorem integral_letter {n : ℕ} {l : Letter} {x : ℤ}
    (hn : 0 < n) (h : applyLetter (134217728 * (n : ℤ)) l = some x) :
    ∃ m : ℕ, 0 < m ∧ x = 134217728 * (m : ℤ) ∧ T m = n := by
  cases l with
  | double =>
    have hx : x = 2 * (134217728 * (n : ℤ)) := (Option.some.inj h).symm
    refine ⟨2 * n, by omega, ?_, T_double n⟩
    push_cast
    omega
  | inverse =>
    have he := inverse_exact h
    have h3 : 2 * (n : ℤ) - 1 = 3 * (2 * x - 89478485 * (2 * (n : ℤ) - 1)) := by
      linear_combination (-2 : ℤ) * he
    obtain ⟨w, hw⟩ : ∃ w : ℤ, 2 * (n : ℤ) - 1 = 3 * w := ⟨_, h3⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 3 * m + 1 = 2 * n := ⟨(2 * n - 1) / 3, by clear he h3; omega⟩
    have hmz : 3 * (m : ℤ) + 1 = 2 * (n : ℤ) := by exact_mod_cast hm
    have h3x : 3 * x = 3 * (134217728 * (m : ℤ)) := by
      linear_combination he - 134217728 * hmz
    have hx : x = 134217728 * (m : ℤ) := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h3x
    exact ⟨m, by clear he h3 h3x hx; omega, hx, T_inv hm⟩

theorem integral_run {n : ℕ} {w : List Letter} {y : ℤ}
    (hn : 0 < n) (h : run (134217728 * (n : ℤ)) w = some y) :
    ∃ m : ℕ, 0 < m ∧ y = 134217728 * (m : ℤ) ∧ T^[w.length] m = n := by
  induction w generalizing n with
  | nil => exact ⟨n, hn, (Option.some.inj h).symm, rfl⟩
  | cons l w ih =>
    cases hl : applyLetter (134217728 * (n : ℤ)) l with
    | none => simp [run, hl] at h
    | some x =>
      obtain ⟨c, hc, rfl, hparent⟩ := integral_letter hn hl
      obtain ⟨m, hm, hscaled, horbit⟩ := ih hc (by simpa [run, hl] using h)
      refine ⟨m, hm, hscaled, ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply', horbit, hparent]

theorem no_short_word {e : ℕ} {y : ℤ} (he : e < 6)
    (hr : run 22517425489277 (List.replicate e Letter.inverse) = some y) (ht : target y) :
    False :=
  no_small_tower e he (tower_hits_of_target hr ht)

/-- `243 ∣ 2^27 (m - 67)` forces `m ≡ 67 (mod 243)`; certificate:
`161 * 2^27 = 1 + 243 * 88926149`. -/
private theorem res243 (m : ℕ)
    (h : (134217728 * (m : ℤ) - 67 * 134217728) % 243 = 0) : m % 243 = 67 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
  have h1 : (m : ℤ) - 67 = 243 * (161 * q - 88926149 * ((m : ℤ) - 67)) := by
    linear_combination (161 : ℤ) * hq
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (m : ℤ) - 67 = 243 * w := ⟨_, h1⟩
  clear h hq h1
  omega

/-- The price cap `m ≤ floor(4.5 K beta)`. -/
private theorem cap_of_price (m : ℕ)
    (h : 2 * (134217728 * (m : ℤ)) ≤ 9 * 196609 * 22517425489277) : m ≤ 148431049928 := by
  omega

set_option maxHeartbeats 2000000 in
/-- The only orbit input needed to rule out every word with a suffix of six inverse letters.
The bound on the final numerator is the affine price cap at the dyadic point. -/
theorem no_normalized_word
    (avoid : ∀ m, m % 15552 = 4927 → m ≤ 148431049928 → ∀ i, bad (T^[i] m) = false)
    {u : List Letter} {y : ℤ}
    (hr : run 22517425489277 (u ++ List.replicate 6 Letter.inverse) = some y)
    (ht : target y) (hprice : 2 * y ≤ 9 * 196609 * 22517425489277) : False := by
  by_cases hshort : u.length < 27
  · obtain ⟨x, hu, hlast⟩ := run_split hr
    exact no_partial_tower u.length hshort x (run_mem_front hu) (tower_hits_of_target hlast ht)
  · let pre := u.take 27
    let post := u.drop 27
    have hsplit : pre ++ post = u := List.take_append_drop _ _
    have hlen : pre.length = 27 := by
      simp [pre, List.length_take, Nat.min_eq_left (by omega : 27 ≤ u.length)]
    rw [← hsplit, List.append_assoc] at hr
    obtain ⟨x, hrpre, hrpost⟩ := run_split hr
    have hmemb := run_mem_front hrpre
    rw [hlen] at hmemb
    obtain ⟨n, hn, hpos, hscaled⟩ := front_integral x hmemb
    rw [hscaled] at hrpost
    obtain ⟨m, hm, hym, hhit⟩ := integral_run hpos hrpost
    obtain ⟨z, hpost, hlast⟩ := run_split hrpost
    obtain ⟨p, hp, hzp, _⟩ := integral_run hpos hpost
    have hrel := tower_relation 6 hlast
    rw [hzp, hym] at hrel
    norm_num at hrel
    have ht2 : (m + 1) % 64 = 0 := by omega
    have ht3 : m % 243 = 67 := by
      unfold target at ht
      rw [hym] at ht
      exact res243 m ht
    have hcap : m ≤ 148431049928 := by
      rw [hym] at hprice
      exact cap_of_price m hprice
    have habs := avoid m ((residue_iff m).mp ⟨ht3, ht2⟩) hcap
      (post ++ List.replicate 6 Letter.inverse).length
    rw [hhit] at habs
    have hbad : bad n = true := by
      first
        | simpa [bad] using hn
        | exact List.contains_iff.mpr hn
        | exact List.elem_eq_true_of_mem hn
    rw [hbad] at habs
    exact absurd habs (by decide)

def denominator : List Letter → ℤ
  | [] => 1
  | .double :: w => denominator w
  | .inverse :: w => 3 * denominator w

theorem denominator_pos (w : List Letter) : 0 < denominator w := by
  induction w with
  | nil => decide
  | cons l w ih =>
    cases l with
    | double => simpa [denominator] using ih
    | inverse =>
      have h3 : denominator (Letter.inverse :: w) = 3 * denominator w := rfl
      rw [h3]
      omega

/-- The slope bound `2^a / 3^b ≤ 4.5 K` of a predecessor line, `K = 196609`. -/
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
          _ = 3 * (denominator w * y) := by
            have h3 : denominator (Letter.inverse :: w) = 3 * denominator w := rfl
            rw [h3]; ring
          _ ≤ 3 * (2 ^ w.length * z) := mul_le_mul_of_nonneg_left (ih hn) (by decide)
          _ = 2 ^ w.length * (2 * x - 134217728) := by rw [← he]; ring
          _ ≤ 2 ^ w.length * (2 * x) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          _ = _ := by rw [List.length_cons, pow_succ]; ring

theorem price_at_witness {w : List Letter} {y : ℤ}
    (hw : affordable w) (hr : run 22517425489277 w = some y) :
    2 * y ≤ 9 * 196609 * 22517425489277 := by
  have h : denominator w * (2 * y) ≤ denominator w * (9 * 196609 * 22517425489277) := calc
    _ = 2 * (denominator w * y) := by ring
    _ ≤ 2 * (2 ^ w.length * 22517425489277) :=
      mul_le_mul_of_nonneg_left (numerator_bound hr) (by decide)
    _ = (2 * 2 ^ w.length) * 22517425489277 := by ring
    _ ≤ (9 * 196609 * denominator w) * 22517425489277 :=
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
    have hv : 2 * (x + 3 ^ (j + 1) * a) = y + 3 ^ j * (6 * a) := by rw [← hy]; ring
    change some (2 * (x + 3 ^ (j + 1) * a)) = some (y + 3 ^ j * (6 * a))
    rw [hv]
  | inverse =>
    have he := inverse_exact hr
    have key : ∀ s : ℤ, applyLetter (x + 3 * s) .inverse = some (y + 2 * s) := by
      intro s
      have hd : (2 * (x + 3 * s) - 134217728) % 3 = 0 := by omega
      have hq : (2 * (x + 3 * s) - 134217728) / 3 = y + 2 * s := by omega
      change (if (2 * (x + 3 * s) - 134217728) % 3 = 0
        then some ((2 * (x + 3 * s) - 134217728) / 3) else none) = some (y + 2 * s)
      rw [ite_eq_left hd, hq]
    refine ⟨2 * a, ?_⟩
    have h1 : x + 3 ^ (j + 1) * a = x + 3 * (3 ^ j * a) := by ring
    have h2 : y + 3 ^ j * (2 * a) = y + 2 * (3 ^ j * a) := by ring
    rw [h1, h2]
    exact key _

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

/-- A word between integers that ends at `-1 mod 64` is a short pure tower or ends in `I^6`. -/
theorem tower_normal_form {z m : ℕ} {w : List Letter}
    (hz : 0 < z) (hm : (m + 1) % 64 = 0)
    (hw : run (134217728 * (z : ℤ)) w = some (134217728 * (m : ℤ))) :
    (∃ e < 6, w = List.replicate e .inverse) ∨
      ∃ u, w = u ++ List.replicate 6 .inverse := by
  have cut (e : ℕ) (h : 6 ≤ e) :
      List.replicate e Letter.inverse =
        List.replicate (e - 6) .inverse ++ List.replicate 6 .inverse := by
    conv_lhs => rw [show e = e - 6 + 6 by omega]
    exact List.replicate_add (e - 6) 6 _
  rcases word_shape w with ⟨e, rfl⟩ | ⟨p, e, rfl⟩
  · by_cases he : e < 6
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨List.replicate (e - 6) .inverse, cut e (by omega)⟩
  · by_cases he : e < 6
    · obtain ⟨t, ht, hu⟩ := run_split hw
      obtain ⟨q, hq, hl⟩ := run_split ht
      obtain ⟨r, _, hr, _⟩ := integral_run hz hq
      rw [hr] at hl
      have htwo : t = 134217728 * (2 * (r : ℤ)) := by
        have hl2 : some (2 * (134217728 * (r : ℤ))) = some t := hl
        have hl3 := Option.some.inj hl2
        omega
      have hrel := tower_relation e hu
      rw [htwo] at hrel
      interval_cases e <;> norm_num at hrel <;> omega
    · refine Or.inr ⟨(p ++ [Letter.double]) ++ List.replicate (e - 6) .inverse, ?_⟩
      rw [cut e (by omega)]
      simp only [List.append_assoc]

/-- A Bezout identity for `2^27` and `3^k`, from `2 * 2^27 - 3 * 89478485 = 1`. -/
private theorem bezout_pow (k : ℕ) : ∃ u v : ℤ, 1 = 134217728 * u + 3 ^ k * v := by
  induction k with
  | zero => exact ⟨0, 1, by norm_num⟩
  | succ k ih =>
    obtain ⟨u, v, h⟩ := ih
    refine ⟨2 * 134217728 * u - 268435455 * u + 2 * 3 ^ k * v, -89478485 * v, ?_⟩
    linear_combination h

/-- Chinese remainder step without numerals: a solution of `U ≡ C z (mod M)` above any bound. -/
private theorem lift_residue (U C M u v : ℤ) (B : ℕ) (hM : 0 < M)
    (hb : 1 = C * u + M * v) :
    ∃ z : ℕ, B < z ∧ ∃ a : ℤ, U = C * (z : ℤ) + M * a := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (U * u) % M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (U * u) / M := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg _ (ne_of_gt hM)
  have hdm : U * u = r + M * d := by
    rw [hr, hd]
    exact (Int.emod_add_mul_ediv (U * u) M).symm
  have hB : (0 : ℤ) ≤ (B : ℤ) := by positivity
  have hM1 : (B : ℤ) + 1 ≤ M * ((B : ℤ) + 1) := by
    have h1 : 0 ≤ (M - 1) * ((B : ℤ) + 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : (M - 1) * ((B : ℤ) + 1) = M * ((B : ℤ) + 1) - ((B : ℤ) + 1) := by ring
    linarith
  have hpos : (B : ℤ) < r + M * ((B : ℤ) + 1) := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = r + M * ((B : ℤ) + 1) :=
    ⟨(r + M * ((B : ℤ) + 1)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  refine ⟨z, ?_, U * v + C * (d - ((B : ℤ) + 1)), ?_⟩
  · have hlt : (B : ℤ) < (z : ℤ) := by rw [hz]; exact hpos
    exact_mod_cast hlt
  · rw [hz]
    linear_combination U * hb + C * hdm

/-- `u = 22517425489277` is prime to 3, so `u ≡ 2^27 z (mod 3)` makes `z` prime to 3. -/
private theorem unit_of_eq (z : ℕ) (X : ℤ)
    (h : (22517425489277 : ℤ) = 134217728 * (z : ℤ) + 3 * X) : z % 3 ≠ 0 := by
  intro hz
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (z : ℤ) = 3 * w := ⟨((z / 3 : ℕ) : ℤ), by clear h; omega⟩
  have h3 : (22517425489277 : ℤ) = 3 * (134217728 * w + X) := by
    linear_combination h + 134217728 * hw
  clear h hw hz
  omega

theorem residue_witness (k threshold : ℕ) (hk : 0 < k) :
    ∃ z : ℕ, threshold < z ∧ z % 3 ≠ 0 ∧
      ∃ a : ℤ, 22517425489277 = 134217728 * (z : ℤ) + 3 ^ k * a := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨u, v, hb⟩ := bezout_pow (j + 1)
  obtain ⟨z, hz, a, ha⟩ :=
    lift_residue 22517425489277 134217728 (3 ^ (j + 1)) u v threshold (by positivity) hb
  refine ⟨z, hz, ?_, a, ha⟩
  exact unit_of_eq z (3 ^ j * a) (ha.trans (by ring))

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
/-- **Depth six, conditional on the orbit check.** At every depth `E ≥ 6` a finite menu of
predecessor words satisfying the slope bound, the ternary target `67 mod 243` and the dyadic
target `-1 mod 2^E` on every large `z` prime to 3 would contradict the orbit avoidance `avoid`. -/
theorem no_finite_menu_six
    (avoid : ∀ m, m % 15552 = 4927 → m ≤ 148431049928 → ∀ i, bad (T^[i] m) = false)
    (E threshold : ℕ) (hE : 6 ≤ E) (ws : List (List Letter)) :
    ¬ (∀ z : ℕ, threshold < z → z % 3 ≠ 0 →
      ∃ w ∈ ws, affordable w ∧ ∃ m : ℕ, m % 243 = 67 ∧ (m + 1) % (2 ^ E) = 0 ∧
        run (134217728 * (z : ℤ)) w = some (134217728 * (m : ℤ))) := by
  intro cover
  obtain ⟨z, hz, hzunit, a, ha⟩ :=
    residue_witness (precision ws) threshold (by have h := precision_min ws; omega)
  obtain ⟨w, hw, hp, m, hm3, hmE, hr⟩ := cover z hz hzunit
  have hm6 : (m + 1) % 64 = 0 := by
    have hdvd : 2 ^ E ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmE
    have h64 : (2 : ℕ) ^ 6 ∣ m + 1 := dvd_trans (Nat.pow_dvd_pow 2 hE) hdvd
    norm_num at h64
    omega
  have hprec := precision_of_mem hw
  let d := precision ws - (w.length + 5)
  have hd : precision ws = w.length + 5 + d := by dsimp [d]; omega
  rw [hd, pow_add, mul_assoc] at ha
  obtain ⟨b, hb⟩ := translate_word hr 5 (3 ^ d * a)
  rw [← ha] at hb
  have ht : target (134217728 * (m : ℤ) + 3 ^ 5 * b) := by
    unfold target
    norm_num
    omega
  rcases tower_normal_form (by omega : 0 < z) hm6 hr with ⟨e, he, rfl⟩ | ⟨u, rfl⟩
  · exact no_short_word he hb ht
  · exact no_normalized_word avoid hb ht (price_at_witness hp hb)

end CollatzConjecture.DeepSlicePredSix
