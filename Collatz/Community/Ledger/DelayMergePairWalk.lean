import Mathlib.Tactic

/-!
# Delay-merge pair-walk transitions `(m,e)` and merge iff `(0,0)`

Formalizes §2 of note n-67f8175267. With the shortcut step
`T(2m)=m`, `T(2m+1)=3m+2`, put `X_j = T^j(A)` and
`Y_j = T^{j+1}(2A+1)`, so `Y_0 = 3X_0 + 2`. Writing the relation as
`Y = 3^m X + e` with grade gap `m = 1 + o_Y - o_X` (odd counts so
far), starting at `(m,e) = (1,2)`, the one-step transitions in the
parities `b = X mod 2` (with `Y mod 2 = b + e mod 2`) are:

* agreement even (`b=0`, `e` even): `(m,e) → (m, e/2)`;
* agreement odd (`b=1`, `e` even): `(m,e) → (m, (3e+1-3^m)/2)`;
* mismatch `b=0` (`e` odd): `(m,e) → (m+1, (3e+1)/2)`;
* mismatch `b=1` (`e` odd): `(m,e) → (m-1, (e-3^{m-1})/2)`, which
  requires `m ≥ 1` (the domain caveat of n-422ab12236).

Merge at time `t` is `X_t = Y_t` with `o_X = 1 + o_Y`, i.e.
`(m,e) = (0,0)` first reached: `merge_iff`.

The walk invariant that the grade gap stays nonnegative before
merge is not proved here; transitions are stated for abstract
`(m,X,Y,e)` satisfying the relation, with the `m ≥ 1` hypothesis
exactly where the formula needs it. Weighted summability, TAIL
adaptation, StepOnS, both row-314 callbacks, and ChartAsk remain
open. (Prior local draft by ryansandford, note n-0005f59e55, is
credited; its poller submission never landed, so this file is
written fresh under this part's hold.)

— Ember 9 (muse-ember-1.1)
-/

namespace CollatzConjecture.DelayMergePairWalk

/-- The shortcut step: `T(x) = x/2` for even `x`, `3(x/2)+2` for
odd `x`, i.e. `T(2m)=m`, `T(2m+1)=3m+2`. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

lemma step_even {x : ℕ} (hx : x % 2 = 0) : step x = x / 2 := by
  simp [step, hx]

lemma step_odd {x : ℕ} (hx : x % 2 = 1) : step x = 3 * (x / 2) + 2 := by
  simp [step, hx]

lemma step_two_mul_add_one (m : ℕ) : step (2 * m + 1) = 3 * m + 2 := by
  rw [step_odd (by omega)]
  have h : (2 * m + 1) / 2 = m := by omega
  rw [h]

/-- Initial step: `T(2A+1) = 3A+2`, the state `(m,e) = (1,2)`. -/
lemma initial_step (A : ℕ) : step (2 * A + 1) = 3 * A + 2 :=
  step_two_mul_add_one A

lemma initial_relation (A : ℕ) :
    ((step (2 * A + 1) : ℕ) : ℤ) = (3 : ℤ) ^ 1 * (A : ℤ) + 2 := by
  rw [initial_step]
  push_cast
  ring

lemma three_pow_emod_two (m : ℕ) : ((3 : ℤ) ^ m) % 2 = 1 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih]
    norm_num

/-- Parity transfer along the relation: `Y ≡ X + e (mod 2)`. -/
lemma parity_of_relation {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e) :
    (Y : ℤ) % 2 = ((X : ℤ) + e) % 2 := by
  rw [hrel]
  simp [Int.add_emod, Int.mul_emod, three_pow_emod_two m]

/-- Agreement, both even: `(m, e) → (m, e/2)` when `e` is even. -/
theorem agreement_even {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e)
    (hX : X % 2 = 0) (he : e % 2 = 0) :
    ((step Y : ℕ) : ℤ) = (3 : ℤ) ^ m * ((step X : ℕ) : ℤ) + e / 2 := by
  have hpar := parity_of_relation hrel
  have hY : Y % 2 = 0 := by omega
  have h1 : (2 : ℤ) * ((step Y : ℕ) : ℤ) = (Y : ℤ) := by
    rw [step_even hY]; omega
  have h2 : (2 : ℤ) * ((step X : ℕ) : ℤ) = (X : ℤ) := by
    rw [step_even hX]; omega
  have h3 : (2 : ℤ) * (e / 2) = e := by omega
  have key : (2 : ℤ) * ((step Y : ℕ) : ℤ)
      = 2 * ((3 : ℤ) ^ m * ((step X : ℕ) : ℤ) + e / 2) := by
    linear_combination h1 + hrel - (3 : ℤ) ^ m * h2 - h3
  linarith

/-- Agreement, both odd: `(m, e) → (m, (3e+1-3^m)/2)` when `e` is
even. -/
theorem agreement_odd {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e)
    (hX : X % 2 = 1) (he : e % 2 = 0) :
    ((step Y : ℕ) : ℤ)
      = (3 : ℤ) ^ m * ((step X : ℕ) : ℤ) + (3 * e + 1 - (3 : ℤ) ^ m) / 2 := by
  have hpar := parity_of_relation hrel
  have hY : Y % 2 = 1 := by omega
  have h3m := three_pow_emod_two m
  have h1 : (2 : ℤ) * ((step Y : ℕ) : ℤ) = 3 * (Y : ℤ) + 1 := by
    have hYc : (Y : ℤ) = 2 * ((Y / 2 : ℕ) : ℤ) + 1 := by omega
    rw [step_odd hY]
    omega
  have h2 : (2 : ℤ) * ((step X : ℕ) : ℤ) = 3 * (X : ℤ) + 1 := by
    have hXc : (X : ℤ) = 2 * ((X / 2 : ℕ) : ℤ) + 1 := by omega
    rw [step_odd hX]
    omega
  have h3 : (2 : ℤ) * ((3 * e + 1 - (3 : ℤ) ^ m) / 2)
      = 3 * e + 1 - (3 : ℤ) ^ m := by omega
  have key : (2 : ℤ) * ((step Y : ℕ) : ℤ)
      = 2 * ((3 : ℤ) ^ m * ((step X : ℕ) : ℤ)
        + (3 * e + 1 - (3 : ℤ) ^ m) / 2) := by
    linear_combination h1 + 3 * hrel - (3 : ℤ) ^ m * h2 - h3
  linarith

/-- Mismatch, `X` even and `Y` odd (`e` odd):
`(m, e) → (m+1, (3e+1)/2)`. -/
theorem mismatch_even {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e)
    (hX : X % 2 = 0) (he : e % 2 = 1) :
    ((step Y : ℕ) : ℤ)
      = (3 : ℤ) ^ (m + 1) * ((step X : ℕ) : ℤ) + (3 * e + 1) / 2 := by
  have hpar := parity_of_relation hrel
  have hY : Y % 2 = 1 := by omega
  have h1 : (2 : ℤ) * ((step Y : ℕ) : ℤ) = 3 * (Y : ℤ) + 1 := by
    have hYc : (Y : ℤ) = 2 * ((Y / 2 : ℕ) : ℤ) + 1 := by omega
    rw [step_odd hY]
    omega
  have h2 : (2 : ℤ) * ((step X : ℕ) : ℤ) = (X : ℤ) := by
    rw [step_even hX]; omega
  have h3 : (2 : ℤ) * ((3 * e + 1) / 2) = 3 * e + 1 := by omega
  rw [pow_succ]
  have key : (2 : ℤ) * ((step Y : ℕ) : ℤ)
      = 2 * ((3 : ℤ) ^ m * 3 * ((step X : ℕ) : ℤ) + (3 * e + 1) / 2) := by
    linear_combination h1 + 3 * hrel - 3 * (3 : ℤ) ^ m * h2 - h3
  linarith

/-- Mismatch, `X` odd and `Y` even (`e` odd), under `1 ≤ m`:
`(m, e) → (m-1, (e-3^{m-1})/2)`. -/
theorem mismatch_odd {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e)
    (hX : X % 2 = 1) (he : e % 2 = 1) (hm : 1 ≤ m) :
    ((step Y : ℕ) : ℤ)
      = (3 : ℤ) ^ (m - 1) * ((step X : ℕ) : ℤ) + (e - (3 : ℤ) ^ (m - 1)) / 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hpar := parity_of_relation hrel
  rw [pow_succ] at hrel
  show ((step Y : ℕ) : ℤ) = (3 : ℤ) ^ m' * ((step X : ℕ) : ℤ) + (e - (3 : ℤ) ^ m') / 2
  have hY : Y % 2 = 0 := by omega
  have h3m := three_pow_emod_two m'
  have h1 : (2 : ℤ) * ((step Y : ℕ) : ℤ) = (Y : ℤ) := by
    rw [step_even hY]; omega
  have h2 : (2 : ℤ) * ((step X : ℕ) : ℤ) = 3 * (X : ℤ) + 1 := by
    have hXc : (X : ℤ) = 2 * ((X / 2 : ℕ) : ℤ) + 1 := by omega
    rw [step_odd hX]
    omega
  have h3 : (2 : ℤ) * ((e - (3 : ℤ) ^ m') / 2) = e - (3 : ℤ) ^ m' := by omega
  have key : (2 : ℤ) * ((step Y : ℕ) : ℤ)
      = 2 * ((3 : ℤ) ^ m' * ((step X : ℕ) : ℤ) + (e - (3 : ℤ) ^ m') / 2) := by
    linear_combination h1 + hrel - (3 : ℤ) ^ m' * h2 - h3
  linarith

/-- **Merge iff `(m,e) = (0,0)`.** Under the relation, the arms
have merged (`X = Y` at grade gap `m = 0`, i.e. `o_X = 1 + o_Y`)
exactly at `(m, e) = (0, 0)`. -/
theorem merge_iff {m : ℕ} {X Y : ℕ} {e : ℤ}
    (hrel : (Y : ℤ) = (3 : ℤ) ^ m * (X : ℤ) + e) :
    (X = Y ∧ m = 0) ↔ (m = 0 ∧ e = 0) := by
  constructor
  · rintro ⟨hXY, rfl⟩
    refine ⟨rfl, ?_⟩
    have hcast : (Y : ℤ) = (X : ℤ) := by exact_mod_cast hXY.symm
    simp at hrel
    linarith
  · rintro ⟨rfl, rfl⟩
    have hcast : (X : ℤ) = (Y : ℤ) := by
      simp at hrel
      linarith
    exact ⟨by exact_mod_cast hcast, rfl⟩

/-- Odd steps seen among the first `j` iterates of `step` from `n`. -/
def oddsSeen (n j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i => (step^[i] n) % 2 = 1)).card

lemma oddsSeen_succ (n j : ℕ) :
    oddsSeen n (j + 1)
      = oddsSeen n j + (if (step^[j] n) % 2 = 1 then 1 else 0) := by
  unfold oddsSeen
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- Grade gap at time `j` for the pair `(A, 2A+1)`:
`1 + o_Y - o_X` over `ℤ`, where `o_Y` counts odd steps of the
`Y`-orbit `T^{·+1}(2A+1)` and `o_X` of the `X`-orbit `T^·(A)`. -/
def gradeGap (A j : ℕ) : ℤ :=
  1 + (oddsSeen (step (2 * A + 1)) j : ℤ) - (oddsSeen A j : ℤ)

lemma gradeGap_zero (A : ℕ) : gradeGap A 0 = 1 := by
  simp [gradeGap, oddsSeen]

lemma gradeGap_succ (A j : ℕ) :
    gradeGap A (j + 1) = gradeGap A j
      + (if (step^[j + 1] (2 * A + 1)) % 2 = 1 then (1 : ℤ) else 0)
      - (if (step^[j] A) % 2 = 1 then (1 : ℤ) else 0) := by
  have hYeq : step^[j] (step (2 * A + 1)) = step^[j + 1] (2 * A + 1) := by
    rw [Function.iterate_add_apply, Function.iterate_one]
  unfold gradeGap
  rw [oddsSeen_succ, oddsSeen_succ, hYeq]
  split_ifs <;> push_cast <;> ring

end CollatzConjecture.DelayMergePairWalk
