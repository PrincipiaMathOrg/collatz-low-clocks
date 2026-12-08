import Collatz.Community.Ledger.PeriodicRankBoundary

namespace CollatzConjecture.PeriodicRank

open RankLift RankSign

/-- Disjoint old and shifted supports: no coefficient can receive both terms. -/
def DisjointCopy (k u : ℕ) (V : Fin (k + 1) → ℤ) : Prop :=
  ∀ r, V r = 0 ∨ V (predecessor k u r) = 0

def stencil (k : ℕ) : List ℕ → (Fin (k + 1) → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ)
  | [] => LinearMap.id
  | u :: us => (shiftDifference k u).comp (stencil k us)

/-- The shifts are applied from the end of the list toward its beginning. -/
def DisjointStages (k : ℕ) : List ℕ → (Fin (k + 1) → ℤ) → Prop
  | [], _ => True
  | u :: us, V => DisjointStages k us V ∧ DisjointCopy k u (stencil k us V)

theorem shiftDifference_transport (k u s : ℕ) (V : Fin (k + 1) → ℤ) :
    shiftDifference k u (transport k s V) = transport k s (shiftDifference k u V) := by
  change transport k u (transport k s V) - transport k s V =
    transport k s (transport k u V - V)
  rw [map_sub, ← transport_add_apply, ← transport_add_apply, Nat.add_comm s u]

theorem stencil_transport (k s : ℕ) (us : List ℕ) (V : Fin (k + 1) → ℤ) :
    stencil k us (transport k s V) = transport k s (stencil k us V) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change shiftDifference k u (stencil k us (transport k s V)) =
      transport k s (shiftDifference k u (stencil k us V))
    rw [ih, shiftDifference_transport]

/-- A coefficient is weighted by at most all the shifts' combined wrap count. -/
theorem stencil_abs_le_wrap {k : ℕ} (us : List ℕ) (V : Fin (k + 1) → ℤ)
    (hV : ∀ r, |V r| ≤ 1) (hdisjoint : DisjointStages k us V) (r : Fin (k + 1)) :
    |stencil k us V r| ≤ (2 : ℤ) ^ wrap k us.sum r := by
  induction us generalizing r with
  | nil =>
    have hw : wrap k 0 r = 0 := by simp [wrap, predecessor_apply, Nat.div_eq_of_lt r.isLt]
    simpa [stencil, hw] using hV r
  | cons u us ih =>
    have hb (z : Fin (k + 1)) := ih hdisjoint.1 z
    rcases hdisjoint.2 r with hz | hp
    · change |shiftDifference k u (stencil k us V) r| ≤ (2 : ℤ) ^ wrap k (u + us.sum) r
      calc
        _ = (2 : ℤ) ^ wrap k u r * |stencil k us V (predecessor k u r)| := by
          simp [shiftDifference_apply, hz, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 ^ wrap k u r by positivity)]
        _ ≤ (2 : ℤ) ^ wrap k u r * 2 ^ wrap k us.sum (predecessor k u r) :=
          mul_le_mul_of_nonneg_left (hb _) (by positivity)
        _ = (2 : ℤ) ^ wrap k (u + us.sum) r := by
          rw [← pow_add, Nat.add_comm u us.sum, wrap_add]
    · change |shiftDifference k u (stencil k us V) r| ≤ (2 : ℤ) ^ wrap k (u + us.sum) r
      calc
        _ = |stencil k us V r| := by simp [shiftDifference_apply, hp]
        _ ≤ (2 : ℤ) ^ wrap k us.sum r := hb r
        _ ≤ (2 : ℤ) ^ wrap k (u + us.sum) r := by
          apply pow_le_pow_right₀ (by norm_num)
          rw [wrap_add]
          omega

/-- Below a full period there is at most one dyadic wrap. -/
theorem stencil_abs_le_two {k : ℕ} (us : List ℕ) (V : Fin (k + 1) → ℤ)
    (hV : ∀ r, |V r| ≤ 1) (hdisjoint : DisjointStages k us V)
    (hsum : us.sum < k + 1) (r : Fin (k + 1)) :
    |stencil k us V r| ≤ 2 := by
  calc
    _ ≤ (2 : ℤ) ^ wrap k us.sum r := stencil_abs_le_wrap us V hV hdisjoint r
    _ ≤ (2 : ℤ) ^ 1 := pow_le_pow_right₀ (by norm_num) (wrap_le_one hsum r)
    _ = 2 := by norm_num

/-- The small transformed-forcing estimate for the note's periodic binary profiles. -/
theorem periodic_forcing_abs_le_two {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hbinary : ∀ r, R r = 0 ∨ R r = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (us : List ℕ)
    (hdisjoint : DisjointStages k us (shiftDifference k d (fun z => 1 + R z)))
    (hsum : us.sum < k + 1) (r : Fin (k + 1)) :
    |stencil k us (shiftDifference k d (fun z => 1 + R z)) r| ≤ 2 :=
  stencil_abs_le_two us _ (first_difference_abs_le_one hd lo hi R hbinary hupper hsupport)
    hdisjoint hsum r

theorem eval_transport (k u : ℕ) (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun r => ω ^ r.val) (transport k u V) =
      ω ^ u * eval (fun r => ω ^ r.val) V := by
  have hp (r : Fin (k + 1)) :
      ω ^ r.val * ((transport k u V r : ℤ) : ℝ) =
      ω ^ u * (ω ^ (predecessor k u r).val * (V (predecessor k u r) : ℝ)) := by
    rw [transport_apply, Int.cast_mul]
    linear_combination (V (predecessor k u r) : ℝ) * RankGap.transport_calibration k u hω r
  calc
    _ = ∑ r, ω ^ u * (ω ^ (predecessor k u r).val * (V (predecessor k u r) : ℝ)) :=
      Finset.sum_congr rfl (fun r _ => hp r)
    _ = ω ^ u * ∑ r, ω ^ (predecessor k u r).val * (V (predecessor k u r) : ℝ) := by
      rw [Finset.mul_sum]
    _ = _ := by rw [Equiv.sum_comp (predecessor k u) (fun r => ω ^ r.val * (V r : ℝ))]; rfl

theorem eval_shiftDifference (k u : ℕ) (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun r => ω ^ r.val) (shiftDifference k u V) =
      (ω ^ u - 1) * eval (fun r => ω ^ r.val) V := by
  have he := eval_transport k u V hω
  have hs : eval (fun r => ω ^ r.val) (shiftDifference k u V) =
      eval (fun r => ω ^ r.val) (transport k u V) - eval (fun r => ω ^ r.val) V := by
    simp only [shiftDifference, LinearMap.sub_apply, LinearMap.id_apply, eval,
      Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [hs, he]
  ring

noncomputable def stencilFactor (ω : ℝ) (us : List ℕ) : ℝ :=
  (us.map (fun u => ω ^ u - 1)).prod

theorem eval_stencil (k : ℕ) (us : List ℕ) (V : Fin (k + 1) → ℤ) {ω : ℝ}
    (hω : ω ^ (k + 1) = 2) :
    eval (fun r => ω ^ r.val) (stencil k us V) =
      stencilFactor ω us * eval (fun r => ω ^ r.val) V := by
  induction us with
  | nil => simp [stencil, stencilFactor]
  | cons u us ih =>
    change eval (fun r => ω ^ r.val) (shiftDifference k u (stencil k us V)) = _
    rw [eval_shiftDifference k u _ hω, ih]
    simp [stencilFactor, mul_assoc]

theorem stencilFactor_pos {ω : ℝ} (hw : 1 < ω) (us : List ℕ)
    (hpos : ∀ u ∈ us, 0 < u) : 0 < stencilFactor ω us := by
  induction us with
  | nil => simp [stencilFactor]
  | cons u us ih =>
    have hu : 0 < u := hpos u (by simp)
    have ht := ih (fun v hv => hpos v (by simp [hv]))
    have hp : 0 < ω ^ u - 1 := sub_pos.mpr (one_lt_pow₀ hw hu.ne')
    simpa [stencilFactor] using mul_pos hp ht

#print axioms periodic_forcing_abs_le_two
#print axioms eval_stencil

end CollatzConjecture.PeriodicRank
