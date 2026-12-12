import Collatz.Ledger.ProtectedShortcutClocks

/-!
# Unequal-clock meetings of `s` and `9 * s + 2` force a small odd orbit value

Three facts about the shortcut map `T = shortcutStep`, each universal in every index.

* `orbit_product`: `2 ^ n * T^[n] x * A n x = x * B n x`, where `A n x` (`orbitOddProd`) is
  the product of the odd values among the first `n` shortcut inputs from `x` and `B n x`
  (`orbitShiftProd`) is the product of `3 * v + 1` over those same values. This is the exact
  telescoping of `2 * T n = n` on even inputs and `2 * T n = 3 * n + 1` on odd inputs.
* `meeting_bounds`: for `s > 0` and `y = 9 * s + 2`, a meeting `T^[i] s = T^[k] y` whose odd
  orbit values before the meeting are all at least `M` on both arms satisfies
  `s * 3 ^ (oc i s) * 2 ^ k * (3 * M) ^ (oc k y) <= y * 2 ^ i * 3 ^ (oc k y) * (3 * M + 1) ^ (oc k y)`
  and
  `9 * 3 ^ (oc k y) * 2 ^ i * (3 * M) ^ (oc i s) <= 2 ^ k * 3 ^ (oc i s) * (3 * M + 1) ^ (oc i s)`,
  with `oc = shortcutOddCount`. Both come from `orbit_product` and the one-sided estimates
  `3 ^ (oc n x) * A n x <= B n x` and
  `(3 * M) ^ (oc n x) * B n x <= 3 ^ (oc n x) * (3 * M + 1) ^ (oc n x) * A n x`.
* `lag_one_no_equal_clock`: `0 < y` and `T^[a + 1] x = T^[a] y` imply `T^[t] x` is not
  `T^[t] y` for any `t`, because a common clock plus a one-step lag forces a fixed point of
  `T`, and `0` is the only one.

Numerically checked before formalization: `orbit_product` for every `x < 400` and `n < 40`;
`meeting_bounds` on all 92616 coincidences `T^[i] s = T^[k] y` with `s < 400` and
`i, k <= 55`, at `M` equal to the true minimum odd orbit value and at `M = 1`;
`lag_one_no_equal_clock` on all 3150914 lag-one relations with `x, y < 500` and `a <= 69`.
-/

namespace CollatzConjecture

namespace UnequalClockSmallValue

open Function

/-! ## Access to the two imported definitions

`shortcutStep` (Collatz.Ledger.MixedResiduesMore) and `shortcutOddCount`
(Collatz.Ledger.OddMergerObstruction) are foreign definitions, so they are never unfolded
here: the `rfl` restatements below are the only access to their bodies. -/

private theorem step_eq (n : ℕ) : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem oc_zero (n : ℕ) : shortcutOddCount 0 n = 0 := rfl

private theorem oc_succ (k n : ℕ) :
    shortcutOddCount (k + 1) n
      = shortcutOddCount k (shortcutStep n) + if Even n then 0 else 1 := rfl

private theorem two_mul_step (n : ℕ) :
    2 * shortcutStep n = if Even n then n else 3 * n + 1 := by
  rw [step_eq]
  by_cases he : Even n
  · rw [if_pos he, if_pos he]
    rw [Nat.even_iff] at he
    omega
  · rw [if_neg he, if_neg he]
    rw [Nat.even_iff] at he
    omega

private theorem pos_of_not_even {n : ℕ} (h : ¬ Even n) : 0 < n := by
  rw [Nat.even_iff] at h
  omega

private theorem step_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  have h2 := two_mul_step n
  by_cases he : Even n
  · rw [if_pos he] at h2; omega
  · rw [if_neg he] at h2; omega

private theorem iterate_pos {n z : ℕ} (hz : 0 < z) : 0 < shortcutStep^[n] z := by
  induction n with
  | zero => simpa using hz
  | succ n ih => rw [iterate_succ_apply']; exact step_pos ih

private theorem step_fixed {z : ℕ} (h : shortcutStep z = z) : z = 0 := by
  have h2 := two_mul_step z
  rw [h] at h2
  by_cases he : Even z
  · rw [if_pos he] at h2; omega
  · rw [if_neg he] at h2; omega

/-! ## The two orbit products -/

/-- `A n x`: the product of the odd values among the first `n` shortcut inputs from `x`. -/
def orbitOddProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, x => (if Even x then 1 else x) * orbitOddProd n (shortcutStep x)

/-- `B n x`: the product of `3 * v + 1` over the odd values `v` among the first `n`
shortcut inputs from `x`. -/
def orbitShiftProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, x => (if Even x then 1 else 3 * x + 1) * orbitShiftProd n (shortcutStep x)

private theorem oddProd_zero (x : ℕ) : orbitOddProd 0 x = 1 := rfl

private theorem shiftProd_zero (x : ℕ) : orbitShiftProd 0 x = 1 := rfl

private theorem oddProd_succ (n x : ℕ) :
    orbitOddProd (n + 1) x
      = (if Even x then 1 else x) * orbitOddProd n (shortcutStep x) := rfl

private theorem shiftProd_succ (n x : ℕ) :
    orbitShiftProd (n + 1) x
      = (if Even x then 1 else 3 * x + 1) * orbitShiftProd n (shortcutStep x) := rfl

theorem orbitOddProd_pos (n x : ℕ) : 0 < orbitOddProd n x := by
  induction n generalizing x with
  | zero => rw [oddProd_zero]; exact Nat.one_pos
  | succ n ih =>
    rw [oddProd_succ]
    by_cases he : Even x
    · rw [if_pos he, one_mul]; exact ih (shortcutStep x)
    · rw [if_neg he]; exact Nat.mul_pos (pos_of_not_even he) (ih (shortcutStep x))

/-- The exact telescoping of the shortcut map: `2 * T n = n` on even inputs and
`2 * T n = 3 * n + 1` on odd inputs. -/
theorem orbit_product (n x : ℕ) :
    2 ^ n * shortcutStep^[n] x * orbitOddProd n x = x * orbitShiftProd n x := by
  induction n generalizing x with
  | zero => rw [oddProd_zero, shiftProd_zero]; simp
  | succ n ih =>
    have h := ih (shortcutStep x)
    have h2 := two_mul_step x
    rw [iterate_succ_apply, oddProd_succ, shiftProd_succ]
    by_cases he : Even x
    · rw [if_pos he] at h2
      rw [if_pos he, if_pos he]
      calc 2 ^ (n + 1) * shortcutStep^[n] (shortcutStep x) *
              (1 * orbitOddProd n (shortcutStep x))
          = 2 * (2 ^ n * shortcutStep^[n] (shortcutStep x) *
              orbitOddProd n (shortcutStep x)) := by ring
        _ = 2 * (shortcutStep x * orbitShiftProd n (shortcutStep x)) := by rw [h]
        _ = (2 * shortcutStep x) * orbitShiftProd n (shortcutStep x) := by ring
        _ = x * (1 * orbitShiftProd n (shortcutStep x)) := by rw [h2]; ring
    · rw [if_neg he] at h2
      rw [if_neg he, if_neg he]
      calc 2 ^ (n + 1) * shortcutStep^[n] (shortcutStep x) *
              (x * orbitOddProd n (shortcutStep x))
          = x * (2 * (2 ^ n * shortcutStep^[n] (shortcutStep x) *
              orbitOddProd n (shortcutStep x))) := by ring
        _ = x * (2 * (shortcutStep x * orbitShiftProd n (shortcutStep x))) := by rw [h]
        _ = x * ((2 * shortcutStep x) * orbitShiftProd n (shortcutStep x)) := by ring
        _ = x * ((3 * x + 1) * orbitShiftProd n (shortcutStep x)) := by rw [h2]

/-! ## The two one-sided estimates for `B / A` -/

/-- Every odd value among the first `n` shortcut inputs from `x` is at least `M`. -/
def OddFloor (M n x : ℕ) : Prop :=
  ∀ j < n, ¬ Even (shortcutStep^[j] x) → M ≤ shortcutStep^[j] x

private theorem OddFloor.head {M n x : ℕ} (h : OddFloor M (n + 1) x) (he : ¬ Even x) : M ≤ x := by
  simpa using h 0 (Nat.succ_pos n) (by simpa using he)

private theorem OddFloor.tail {M n x : ℕ} (h : OddFloor M (n + 1) x) :
    OddFloor M n (shortcutStep x) := by
  intro j hj hodd
  have hx := h (j + 1) (by omega) (by rwa [iterate_succ_apply])
  rwa [iterate_succ_apply] at hx

/-- Lower estimate: each odd factor contributes `3 * v < 3 * v + 1`. -/
theorem three_pow_mul_oddProd_le (n x : ℕ) :
    3 ^ shortcutOddCount n x * orbitOddProd n x ≤ orbitShiftProd n x := by
  induction n generalizing x with
  | zero => rw [oc_zero, oddProd_zero, shiftProd_zero]; simp
  | succ n ih =>
    have h := ih (shortcutStep x)
    rw [oc_succ, oddProd_succ, shiftProd_succ]
    by_cases he : Even x
    · rw [if_pos he, if_pos he, if_pos he, Nat.add_zero, one_mul, one_mul]
      exact h
    · rw [if_neg he, if_neg he, if_neg he]
      calc 3 ^ (shortcutOddCount n (shortcutStep x) + 1) *
              (x * orbitOddProd n (shortcutStep x))
          = (3 * x) * (3 ^ shortcutOddCount n (shortcutStep x) *
              orbitOddProd n (shortcutStep x)) := by ring
        _ ≤ (3 * x) * orbitShiftProd n (shortcutStep x) := Nat.mul_le_mul le_rfl h
        _ ≤ (3 * x + 1) * orbitShiftProd n (shortcutStep x) :=
              Nat.mul_le_mul (by omega) le_rfl

private theorem factor_le {M x : ℕ} (h : M ≤ x) : 3 * M * (3 * x + 1) ≤ 3 * (3 * M + 1) * x := by
  have h1 : 3 * M * (3 * x + 1) = 9 * (M * x) + 3 * M := by ring
  have h2 : 3 * (3 * M + 1) * x = 9 * (M * x) + 3 * x := by ring
  rw [h1, h2]
  exact Nat.add_le_add_left (by omega) _

/-- Upper estimate: `3 * v + 1 ≤ 3 * v * (3 * M + 1) / (3 * M)` for every odd value `v ≥ M`,
written without division. -/
theorem shiftProd_le_of_oddFloor {M n x : ℕ} (hf : OddFloor M n x) :
    (3 * M) ^ shortcutOddCount n x * orbitShiftProd n x
      ≤ 3 ^ shortcutOddCount n x * (3 * M + 1) ^ shortcutOddCount n x * orbitOddProd n x := by
  induction n generalizing x with
  | zero => rw [oc_zero, oddProd_zero, shiftProd_zero]; simp
  | succ n ih =>
    have h := ih hf.tail
    rw [oc_succ, oddProd_succ, shiftProd_succ]
    by_cases he : Even x
    · rw [if_pos he, if_pos he, if_pos he, Nat.add_zero, one_mul, one_mul]
      exact h
    · rw [if_neg he, if_neg he, if_neg he]
      have hMx : M ≤ x := hf.head he
      calc (3 * M) ^ (shortcutOddCount n (shortcutStep x) + 1) *
              ((3 * x + 1) * orbitShiftProd n (shortcutStep x))
          = (3 * M * (3 * x + 1)) * ((3 * M) ^ shortcutOddCount n (shortcutStep x) *
              orbitShiftProd n (shortcutStep x)) := by ring
        _ ≤ (3 * M * (3 * x + 1)) * (3 ^ shortcutOddCount n (shortcutStep x) *
              (3 * M + 1) ^ shortcutOddCount n (shortcutStep x) *
              orbitOddProd n (shortcutStep x)) := Nat.mul_le_mul le_rfl h
        _ ≤ (3 * (3 * M + 1) * x) * (3 ^ shortcutOddCount n (shortcutStep x) *
              (3 * M + 1) ^ shortcutOddCount n (shortcutStep x) *
              orbitOddProd n (shortcutStep x)) := Nat.mul_le_mul (factor_le hMx) le_rfl
        _ = 3 ^ (shortcutOddCount n (shortcutStep x) + 1) *
              (3 * M + 1) ^ (shortcutOddCount n (shortcutStep x) + 1) *
              (x * orbitOddProd n (shortcutStep x)) := by ring

/-! ## The two cancelled forms, with the orbit products removed -/

private theorem lower_of_product {n x m : ℕ} (hm : shortcutStep^[n] x = m) :
    x * 3 ^ shortcutOddCount n x ≤ 2 ^ n * m := by
  have hp : 2 ^ n * m * orbitOddProd n x = x * orbitShiftProd n x := by
    rw [← hm]; exact orbit_product n x
  refine Nat.le_of_mul_le_mul_right ?_ (orbitOddProd_pos n x)
  calc x * 3 ^ shortcutOddCount n x * orbitOddProd n x
      = x * (3 ^ shortcutOddCount n x * orbitOddProd n x) := by ring
    _ ≤ x * orbitShiftProd n x := Nat.mul_le_mul le_rfl (three_pow_mul_oddProd_le n x)
    _ = 2 ^ n * m * orbitOddProd n x := hp.symm

private theorem upper_of_product {n x m M : ℕ} (hm : shortcutStep^[n] x = m)
    (hf : OddFloor M n x) :
    (3 * M) ^ shortcutOddCount n x * (2 ^ n * m)
      ≤ x * (3 ^ shortcutOddCount n x * (3 * M + 1) ^ shortcutOddCount n x) := by
  have hp : 2 ^ n * m * orbitOddProd n x = x * orbitShiftProd n x := by
    rw [← hm]; exact orbit_product n x
  refine Nat.le_of_mul_le_mul_right ?_ (orbitOddProd_pos n x)
  calc (3 * M) ^ shortcutOddCount n x * (2 ^ n * m) * orbitOddProd n x
      = (3 * M) ^ shortcutOddCount n x * (2 ^ n * m * orbitOddProd n x) := by ring
    _ = x * ((3 * M) ^ shortcutOddCount n x * orbitShiftProd n x) := by rw [hp]; ring
    _ ≤ x * (3 ^ shortcutOddCount n x * (3 * M + 1) ^ shortcutOddCount n x *
          orbitOddProd n x) := Nat.mul_le_mul le_rfl (shiftProd_le_of_oddFloor hf)
    _ = x * (3 ^ shortcutOddCount n x * (3 * M + 1) ^ shortcutOddCount n x) *
          orbitOddProd n x := by ring

/-! ## Meeting bounds for `s` and `9 * s + 2` -/

/-- An unequal-clock meeting of `s` and `9 * s + 2` forces two integer inequalities in the
two odd counts, the two clocks and any common lower bound `M` for the odd orbit values
before the meeting. Both are universal in `i` and `k`: no cylinder, cofactor class or fixed
word is involved. -/
theorem meeting_bounds {s i k M : ℕ} (hs : 0 < s)
    (hmeet : shortcutStep^[i] s = shortcutStep^[k] (9 * s + 2))
    (hfs : OddFloor M i s) (hfy : OddFloor M k (9 * s + 2)) :
    s * 3 ^ shortcutOddCount i s * 2 ^ k * (3 * M) ^ shortcutOddCount k (9 * s + 2)
        ≤ (9 * s + 2) * 2 ^ i * 3 ^ shortcutOddCount k (9 * s + 2) *
            (3 * M + 1) ^ shortcutOddCount k (9 * s + 2)
      ∧ 9 * 3 ^ shortcutOddCount k (9 * s + 2) * 2 ^ i * (3 * M) ^ shortcutOddCount i s
        ≤ 2 ^ k * 3 ^ shortcutOddCount i s * (3 * M + 1) ^ shortcutOddCount i s := by
  obtain ⟨m, hm⟩ : ∃ m, shortcutStep^[i] s = m := ⟨_, rfl⟩
  have hm' : shortcutStep^[k] (9 * s + 2) = m := hmeet.symm.trans hm
  have s1 := lower_of_product hm
  have s2 := upper_of_product hm' hfy
  have s3 := lower_of_product hm'
  have s4 := upper_of_product hm hfs
  refine ⟨?_, ?_⟩
  · calc s * 3 ^ shortcutOddCount i s * 2 ^ k * (3 * M) ^ shortcutOddCount k (9 * s + 2)
        = (s * 3 ^ shortcutOddCount i s) *
            (2 ^ k * (3 * M) ^ shortcutOddCount k (9 * s + 2)) := by ring
      _ ≤ (2 ^ i * m) * (2 ^ k * (3 * M) ^ shortcutOddCount k (9 * s + 2)) :=
            Nat.mul_le_mul s1 le_rfl
      _ = 2 ^ i * ((3 * M) ^ shortcutOddCount k (9 * s + 2) * (2 ^ k * m)) := by ring
      _ ≤ 2 ^ i * ((9 * s + 2) * (3 ^ shortcutOddCount k (9 * s + 2) *
            (3 * M + 1) ^ shortcutOddCount k (9 * s + 2))) := Nat.mul_le_mul le_rfl s2
      _ = (9 * s + 2) * 2 ^ i * 3 ^ shortcutOddCount k (9 * s + 2) *
            (3 * M + 1) ^ shortcutOddCount k (9 * s + 2) := by ring
  · refine Nat.le_of_mul_le_mul_left ?_ hs
    calc s * (9 * 3 ^ shortcutOddCount k (9 * s + 2) * 2 ^ i *
            (3 * M) ^ shortcutOddCount i s)
        = (9 * s) * (3 ^ shortcutOddCount k (9 * s + 2) *
            (2 ^ i * (3 * M) ^ shortcutOddCount i s)) := by ring
      _ ≤ (9 * s + 2) * (3 ^ shortcutOddCount k (9 * s + 2) *
            (2 ^ i * (3 * M) ^ shortcutOddCount i s)) := Nat.mul_le_mul (by omega) le_rfl
      _ = ((9 * s + 2) * 3 ^ shortcutOddCount k (9 * s + 2)) *
            (2 ^ i * (3 * M) ^ shortcutOddCount i s) := by ring
      _ ≤ (2 ^ k * m) * (2 ^ i * (3 * M) ^ shortcutOddCount i s) := Nat.mul_le_mul s3 le_rfl
      _ = 2 ^ k * ((3 * M) ^ shortcutOddCount i s * (2 ^ i * m)) := by ring
      _ ≤ 2 ^ k * (s * (3 ^ shortcutOddCount i s *
            (3 * M + 1) ^ shortcutOddCount i s)) := Nat.mul_le_mul le_rfl s4
      _ = s * (2 ^ k * 3 ^ shortcutOddCount i s *
            (3 * M + 1) ^ shortcutOddCount i s) := by ring

/-! ## A one-step lag excludes every equal clock -/

/-- If the orbit of `x` is one shortcut step ahead of the orbit of `y` at clock `a`, then `x`
and `y` never agree at the same clock. The hypothesis `0 < y` is load-bearing: `x = y = 0`
satisfies `T^[1] 0 = T^[0] 0` and `T^[t] 0 = T^[t] 0` for every `t`. -/
theorem lag_one_no_equal_clock {x y a : ℕ} (hy : 0 < y)
    (hlag : shortcutStep^[a + 1] x = shortcutStep^[a] y) (t : ℕ) :
    shortcutStep^[t] x ≠ shortcutStep^[t] y := by
  intro hclock
  have e2 : shortcutStep^[t + (a + 1)] x = shortcutStep^[t + a] y := by
    rw [iterate_add_apply shortcutStep t (a + 1) x, iterate_add_apply shortcutStep t a y, hlag]
  have e3 : shortcutStep (shortcutStep^[t + a] x) = shortcutStep^[t + a] y :=
    (iterate_succ_apply' shortcutStep (t + a) x).symm.trans e2
  have e4 : shortcutStep^[t + a] x = shortcutStep^[t + a] y := by
    rw [show t + a = a + t by omega, iterate_add_apply shortcutStep a t x,
      iterate_add_apply shortcutStep a t y, hclock]
  rw [e4] at e3
  have hz := step_fixed e3
  have hp : 0 < shortcutStep^[t + a] y := iterate_pos hy
  omega

end UnequalClockSmallValue

end CollatzConjecture
