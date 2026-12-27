import Collatz.Community.Ledger.HeightOneInverseWordTail

namespace CollatzConjecture.HeightOneInverseWordPrefix

open HeightOneInverseWordTail

/-- Each chosen inverse O requires an integral predecessor of the actual shifted head. -/
def Legal : ℕ → List Bool → Prop
  | _, [] => True
  | x, false :: w => Legal (2*x-1) w
  | x, true :: w => 3 ∣ x ∧ Legal (2*(x/3)) w

/-- A lower or upper bound on the scaled weight of the original word. -/
def within (lower : Bool) (scale threshold v : ℚ) : Prop :=
  if lower then threshold ≤ scale*v else scale*v ≤ threshold

def leaf (lower : Bool) (scale threshold : ℚ) (K : ℕ) (p : List Bool) : Bool :=
  if lower then decide (threshold ≤ scale*weight p)
  else decide (scale*(weight p + (3:ℚ)^K / 2^(p.length+K-odds p)) ≤ threshold)

/-- Check a finite proof tree on the residue x modulo 3^v. Only a legal next
O is visited. A leaf applies to every tail with the stated total odd budget. -/
def cover (lower : Bool) (scale threshold : ℚ) (K : ℕ) :
    ℕ → ℕ → ℕ → List Bool → Bool
  | 0, _, _, p => leaf lower scale threshold K p
  | fuel+1, x, v, p =>
    leaf lower scale threshold K p ||
      (cover lower scale threshold K fuel (2*x-1) v (p++[false]) &&
       (decide (0<v) && (decide (x%3 ≠ 0) ||
         cover lower scale threshold K fuel (2*(x/3)) (v-1) (p++[true]))))

private theorem leaf_sound {lower scale threshold K p w} (nonneg : 0 ≤ scale)
    (ok : leaf lower scale threshold K p = true) (cap : odds (p++w) ≤ K) :
    within lower scale threshold (weight (p++w)) := by
  obtain ⟨lo, hi⟩ := weight_append_bounds p w K cap
  cases lower
  · simp [leaf] at ok
    exact (mul_le_mul_of_nonneg_left hi nonneg).trans ok
  · simp [leaf] at ok
    exact ok.trans (mul_le_mul_of_nonneg_left lo nonneg)

theorem cover_sound {lower scale threshold K} (nonneg : 0 ≤ scale) (fuel : ℕ)
    {x v : ℕ} {p : List Bool}
    (ok : cover lower scale threshold K fuel x v p = true) (pos : 0 < x)
    (z : ℕ) (w : List Bool) (enough : fuel ≤ w.length)
    (legal : Legal (x+3^v*z) w) (cap : odds (p++w) ≤ K) :
    within lower scale threshold (weight (p++w)) := by
  induction fuel generalizing x v p z w with
  | zero => exact leaf_sound nonneg ok cap
  | succ fuel ih =>
    simp only [cover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with done | ⟨even, hv, odd⟩
    · exact leaf_sound nonneg done cap
    · cases w with
      | nil => simp at enough
      | cons b w =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at enough
        cases b
        · have step : 2*(x+3^v*z)-1 = (2*x-1)+3^v*(2*z) := by
            rw [Nat.mul_add]
            have e : 2*(3^v*z) = 3^v*(2*z) := by ring
            omega
          change Legal (2*(x+3^v*z)-1) w at legal
          rw [step] at legal
          have hp : (p ++ [false]) ++ w = p ++ (false :: w) := by simp
          rw [← hp] at cap ⊢
          exact ih even (by omega) (2*z) w enough legal cap
        · obtain ⟨hx,leg⟩ := legal
          obtain ⟨v',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
          simp only [pow_succ, Nat.succ_sub_one] at hx odd leg ⊢
          have prod : 3^v'*3*z = 3*(3^v'*z) := by ring
          rw [prod] at hx leg
          have divx : 3 ∣ x := by omega
          have hmod : x%3=0 := Nat.mod_eq_zero_of_dvd divx
          rcases odd with impossible | next
          · contradiction
          have step : 2*((x+3*(3^v'*z))/3) = 2*(x/3)+3^v'*(2*z) := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0<3)]
            ring
          rw [step] at leg
          have newpos : 0 < 2*(x/3) := by omega
          have hp : (p ++ [true]) ++ w = p ++ (true :: w) := by simp
          rw [← hp] at cap ⊢
          exact ih next newpos (2*z) w enough leg cap

#print axioms cover_sound

end CollatzConjecture.HeightOneInverseWordPrefix
