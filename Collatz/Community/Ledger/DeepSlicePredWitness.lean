import Collatz.Community.Ledger.DeepSliceOrbitChecker
import Mathlib.Tactic.Ring

/-! Evaluation of predecessor words at the dyadic witness. Throughout the
file an integer numerator denotes a rational with denominator 1024. -/

namespace CollatzConjecture.DeepSlicePredWitness

open DeepSliceOrbitChecker

private theorem T_double (n : ℕ) : T (2 * n) = n := by
  unfold T
  split <;> omega

private theorem T_inv {n m : ℕ} (h : 3 * m + 1 = 2 * n) : T m = n := by
  unfold T
  split <;> omega

private theorem residue_iff (m : ℕ) :
    (m % 243 = 67 ∧ (m + 1) % 128 = 0) ↔ m % 31104 = 20479 := by omega

inductive Letter
  | double
  | inverse
  deriving DecidableEq

def applyLetter (x : ℤ) : Letter → Option ℤ
  | .double => some (2 * x)
  | .inverse => if (2 * x - 1024) % 3 = 0 then some ((2 * x - 1024) / 3) else none

def run (x : ℤ) : List Letter → Option ℤ
  | [] => some x
  | l :: w => (applyLetter x l).bind fun y => run y w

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

def children (x : ℤ) : List ℤ :=
  ([Letter.double, Letter.inverse]).filterMap (applyLetter x)

def frontFrom : ℕ → ℤ → List ℤ
  | 0, x => [x]
  | n + 1, x => (children x).flatMap (frontFrom n)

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
    3 * y = 2 * x - 1024 := by
  change (if (2 * x - 1024) % 3 = 0 then some ((2 * x - 1024) / 3) else none) = some y at h
  by_cases he : (2 * x - 1024) % 3 = 0
  · rw [ite_eq_left he] at h
    have hq := Option.some.inj h
    omega
  · simp [he] at h

theorem tower_relation {x y : ℤ} (e : ℕ)
    (h : run x (List.replicate e Letter.inverse) = some y) :
    2 ^ e * (x + 1024) = 3 ^ e * (y + 1024) := by
  induction e generalizing x with
  | zero => simpa [run] using (Option.some.inj h)
  | succ e ih =>
    rw [List.replicate_succ, run] at h
    cases hfirst : applyLetter x .inverse with
    | none => simp [hfirst] at h
    | some z =>
      have he := inverse_exact hfirst
      have hr := ih (x := z) (by simpa [hfirst] using h)
      have hn : 2 * (x + 1024) = 3 * (z + 1024) := by omega
      calc
        _ = 2 ^ e * (2 * (x + 1024)) := by rw [pow_succ]; ring
        _ = 3 * (2 ^ e * (z + 1024)) := by rw [hn]; ring
        _ = _ := by rw [hr, pow_succ]; ring

def target (y : ℤ) : Prop := (y - 67 * 1024) % 243 = 0

def towerRemainder (x : ℤ) (e : ℕ) : ℤ :=
  (2 ^ e * (x + 1024) - 68 * 1024 * 3 ^ e) % 3 ^ (e + 5)

theorem tower_hits_of_target {x y : ℤ} {e : ℕ}
    (h : run x (List.replicate e Letter.inverse) = some y) (ht : target y) :
    towerRemainder x e = 0 := by
  have he := tower_relation e h
  have hd : (243 : ℤ) ∣ (y - 67 * 1024) := Int.dvd_iff_emod_eq_zero.mpr ht
  obtain ⟨k, hk⟩ := hd
  apply Int.emod_eq_zero_of_dvd
  refine ⟨k, ?_⟩
  calc
    _ = 3 ^ e * (y - 67 * 1024) := by rw [he]; ring
    _ = (3 : ℤ) ^ (e + 5) * k := by rw [hk, pow_add]; norm_num; ring

theorem no_small_tower : ∀ e < 7, towerRemainder 1557607 e ≠ 0 := by decide +kernel

theorem no_partial_tower :
    ∀ k < 10, ∀ x ∈ frontFrom k 1557607, towerRemainder x 7 ≠ 0 := by
  decide +kernel

theorem ten_is_integral :
    ∀ x ∈ frontFrom 10 1557607, ∃ n ∈ targets, 0 < n ∧ x = 1024 * (n : ℤ) := by
  decide +kernel

theorem integral_letter {n : ℕ} {l : Letter} {x : ℤ}
    (hn : 0 < n) (h : applyLetter (1024 * (n : ℤ)) l = some x) :
    ∃ m : ℕ, 0 < m ∧ x = 1024 * (m : ℤ) ∧ T m = n := by
  cases l with
  | double =>
    have hx : x = 2 * (1024 * (n : ℤ)) := (Option.some.inj h).symm
    refine ⟨2 * n, by omega, ?_, T_double n⟩
    push_cast
    omega
  | inverse =>
    have he := inverse_exact h
    let m := (2 * n - 1) / 3
    have hm : 3 * m + 1 = 2 * n := by dsimp [m]; omega
    exact ⟨m, by omega, by omega, T_inv hm⟩

theorem integral_run {n : ℕ} {w : List Letter} {y : ℤ}
    (hn : 0 < n) (h : run (1024 * (n : ℤ)) w = some y) :
    ∃ m : ℕ, 0 < m ∧ y = 1024 * (m : ℤ) ∧ T^[w.length] m = n := by
  induction w generalizing n with
  | nil => exact ⟨n, hn, (Option.some.inj h).symm, rfl⟩
  | cons l w ih =>
    cases hl : applyLetter (1024 * (n : ℤ)) l with
    | none => simp [run, hl] at h
    | some x =>
      obtain ⟨c, hc, rfl, hparent⟩ := integral_letter hn hl
      obtain ⟨m, hm, hscaled, horbit⟩ := ih hc (by simpa [run, hl] using h)
      refine ⟨m, hm, hscaled, ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply', horbit, hparent]

theorem no_short_word {e : ℕ} {y : ℤ} (he : e < 7)
    (hr : run 1557607 (List.replicate e Letter.inverse) = some y) (ht : target y) : False :=
  no_small_tower e he (tower_hits_of_target hr ht)

set_option maxHeartbeats 2000000 in
/-- The only orbit input needed to rule out every normalized predecessor word
with a suffix of seven inverse letters. The bound on the final numerator is
the affine price cap at the witness. -/
theorem no_normalized_word
    (avoid : ∀ m, m % 31104 = 20479 → m ≤ 1345779292 → ∀ i, bad (T^[i] m) = false)
    {u : List Letter} {y : ℤ}
    (hr : run 1557607 (u ++ List.replicate 7 Letter.inverse) = some y)
    (ht : target y) (hprice : 2 * y ≤ 9 * 196609 * 1557607) : False := by
  by_cases hshort : u.length < 10
  · obtain ⟨x, hu, hlast⟩ := run_split hr
    exact no_partial_tower u.length hshort x (run_mem_front hu) (tower_hits_of_target hlast ht)
  · let pre := u.take 10
    let post := u.drop 10
    have hsplit : pre ++ post = u := List.take_append_drop _ _
    have hlen : pre.length = 10 := by
      simp [pre, List.length_take, Nat.min_eq_left (by omega : 10 ≤ u.length)]
    rw [← hsplit, List.append_assoc] at hr
    obtain ⟨x, hrpre, hrpost⟩ := run_split hr
    have hmemb := run_mem_front hrpre
    rw [hlen] at hmemb
    obtain ⟨n, hn, hpos, hscaled⟩ := ten_is_integral x hmemb
    rw [hscaled] at hrpost
    obtain ⟨m, hm, hym, hhit⟩ := integral_run hpos hrpost
    obtain ⟨z, hpost, hlast⟩ := run_split hrpost
    obtain ⟨p, hp, hzp, _⟩ := integral_run hpos hpost
    have hrel := tower_relation 7 hlast
    rw [hzp, hym] at hrel
    norm_num at hrel
    have ht2 : (m + 1) % 128 = 0 := by omega
    have ht3 : m % 243 = 67 := by
      unfold target at ht
      rw [hym] at ht
      omega
    have hcap : m ≤ 1345779292 := by
      rw [hym] at hprice
      norm_num [← mul_assoc] at hprice
      omega
    have habs := avoid m ((residue_iff m).mp ⟨ht3, ht2⟩) hcap
      (post ++ List.replicate 7 Letter.inverse).length
    rw [hhit] at habs
    have hbad : bad n = true := by simpa [bad] using hn
    simp [hbad] at habs

#print axioms no_short_word
#print axioms no_normalized_word

end CollatzConjecture.DeepSlicePredWitness
