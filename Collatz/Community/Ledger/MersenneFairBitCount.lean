import Collatz.Community.Ledger.MersenneFairBitChain
import Collatz.Community.Ledger.TriplingPostCenterReflection

/-!
# Fair-bit chain: absorbed bit strings in count form

Bridge between `MersenneFairBitChain.step`/`run` and the count-form lemmas on
`TriplingPostCenterMismatch.child` (holding times, Green kernel, retries, reflection), for the
density-one statement of findings n-c1d3deb826.

* `child_eq_step`: the two definitions of the fair-bit transition agree.
* `absorbed n s`: the number of `f : Fin n → Bool` with `run s (List.ofFn f) = (0, 0)`.
* `absorbed_add_surv`: `absorbed n s + surv n s = 2^n`.
* `tendsto_absorbed_of_surv`: if `surv n s / 2^n → 0` then `absorbed n s / 2^n → 1`.

The limit `surv n (4,10) / 2^n → 0` itself is not proved here.
-/
namespace CollatzConjecture.MersenneFairBitCount

open CollatzConjecture.MersenneFairBitChain CollatzConjecture.TriplingPostCenterMismatch
open CollatzConjecture.TriplingPostCenterReflection Filter Topology

theorem child_eq_step (s : ℕ × ℤ) (e : Bool) : child s e = step s e := by
  rcases s with ⟨d, z⟩
  rcases Int.emod_two_eq_zero_or_one z with h | h
  · cases e <;> by_cases hd : d = 0 <;>
      simp [child, step, MersenneFairBitChain.norm, h, hd]
  · cases e
    · simp [child, step, h]
    · cases d with
      | zero => simp [child, step, h]
      | succ d' =>
        by_cases h0 : d' = 0 <;> simp [child, step, MersenneFairBitChain.norm, h, h0]

/-- The number of bit strings of length `n` whose run from `s` ends at equality `(0, 0)`. -/
def absorbed (n : ℕ) (s : ℕ × ℤ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Bool => run s (List.ofFn f) = (0, 0)).card

theorem absorbed_zero (s : ℕ × ℤ) : absorbed 0 s = if s = (0, 0) then 1 else 0 := by
  by_cases hs : s = (0, 0) <;> simp [absorbed, run, hs]

/-- Splitting a bit string into its first bit and the rest. -/
def consE (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by
    rcases p with ⟨a, g⟩
    simp
  right_inv f := Fin.cons_self_tail f

theorem absorbed_succ (n : ℕ) (s : ℕ × ℤ) :
    absorbed (n + 1) s = absorbed n (step s false) + absorbed n (step s true) := by
  unfold absorbed
  simp only [Finset.card_filter]
  rw [← Fintype.sum_equiv (consE n)
    (fun p : Bool × (Fin n → Bool) =>
      if run s (List.ofFn (Fin.cons p.1 p.2 : Fin (n + 1) → Bool)) = (0, 0) then 1 else 0)
    (fun f : Fin (n + 1) → Bool => if run s (List.ofFn f) = (0, 0) then 1 else 0)
    (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp [List.ofFn_succ, run, add_comm]

theorem absorbed_origin (n : ℕ) : absorbed n (0, 0) = 2 ^ n := by
  induction n with
  | zero => simp [absorbed_zero]
  | succ n ih =>
    rw [absorbed_succ, step_zero_zero, step_zero_zero, ih, pow_succ]
    omega

theorem surv_origin (n : ℕ) : surv n (0, 0) = 0 := by
  cases n <;> simp [surv]

theorem surv_step (n : ℕ) (s : ℕ × ℤ) (hs : s ≠ (0, 0)) :
    surv (n + 1) s = surv n (child s false) + surv n (child s true) := by
  rw [surv, if_neg hs]

/-- Every bit string is either absorbed by time `n` or survives. -/
theorem absorbed_add_surv (n : ℕ) (s : ℕ × ℤ) : absorbed n s + surv n s = 2 ^ n := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = (0, 0) <;> simp [absorbed_zero, surv, hs]
  | succ n ih =>
    by_cases hs : s = (0, 0)
    · subst hs
      rw [absorbed_origin, surv_origin, add_zero]
    · have a := ih (step s false)
      have b := ih (step s true)
      rw [absorbed_succ, surv_step n s hs, child_eq_step, child_eq_step, pow_succ]
      omega

theorem absorbed_fraction (n : ℕ) (s : ℕ × ℤ) :
    (absorbed n s : ℝ) / 2 ^ n = 1 - (surv n s : ℝ) / 2 ^ n := by
  have h : (absorbed n s : ℝ) + surv n s = 2 ^ n := by
    exact_mod_cast absorbed_add_surv n s
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, h, div_self hp.ne']

/-- The density-one limit in count form, reduced to the decay of the surviving fraction. -/
theorem tendsto_absorbed_of_surv (s : ℕ × ℤ)
    (h : Tendsto (fun n => (surv n s : ℝ) / 2 ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => (absorbed n s : ℝ) / 2 ^ n) atTop (𝓝 1) := by
  have e : (fun n => (absorbed n s : ℝ) / 2 ^ n) = fun n => 1 - (surv n s : ℝ) / 2 ^ n :=
    funext fun n => absorbed_fraction n s
  rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

#print axioms child_eq_step
#print axioms absorbed_add_surv
#print axioms tendsto_absorbed_of_surv
end CollatzConjecture.MersenneFairBitCount
