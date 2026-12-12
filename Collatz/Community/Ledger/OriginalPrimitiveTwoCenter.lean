import Collatz.Community.Ledger.OriginalRowZeroPrimitiveChains

/-! # A finite positive center for two consecutive primitive returns

The ternary valuation of the centered mass at the chosen parent is 16.
The upper center reaches 1. All possible positive transferred wallet
seeds stay at most 6560, uniformly in the length of their trajectories.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoCenter
open Function
local notation "T" => shortcutStep

abbrev center : ℕ := 72776827
abbrev upperCenter : ℕ := 654991442

theorem address : 9*center-1=upperCenter ∧
    OriginalRowZeroPrimitiveChains.mass center=3^16*235 := by decide +kernel

private def bounded : ℕ→ℕ→Bool
  | 0,x => decide (x≤2)
  | k+1,x => if x≤2 then true else decide (x≤6560) && bounded k (T x)

private theorem two {x : ℕ} (a : x≤2) (k : ℕ) : T^[k] x≤2 := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have closed : ∀ u : Fin 3, T u.val≤2 := by decide
    rw [iterate_succ_apply']
    exact closed ⟨_,by omega⟩

private theorem bounded_sound {x n : ℕ} (h : bounded n x=true) (k : ℕ) :
    T^[k] x≤6560 := by
  induction n generalizing x k with
  | zero =>
    change decide (x≤2)=true at h
    exact (two (of_decide_eq_true h) k).trans (by decide)
  | succ n ih =>
    by_cases low : x≤2
    · exact (two low k).trans (by decide)
    · simp only [bounded,ite_eq_right low,Bool.and_eq_true,decide_eq_true_eq] at h
      cases k with
      | zero => exact h.1
      | succ k => rw [iterate_succ_apply]; exact ih h.2 k

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem table : ∀ s : Fin 418, bounded 92 s.val=true := by decide +kernel

theorem small_avoids {s j : ℕ} (cap : s≤417) : T^[j] s≠upperCenter := by
  have bound:=bounded_sound (table ⟨s,by omega⟩) j
  exact (bound.trans_lt (by decide : 6560<upperCenter)).ne

theorem seed_free {s j : ℕ} (_pos : 0<s) (pay : 8*196609*s≤upperCenter) :
    T^[j] s≠upperCenter := small_avoids (by change 8*196609*s≤654991442 at pay;omega)

set_option maxRecDepth 10000 in
theorem transient {d : ℕ} (dp : 0<d) : T^[d] upperCenter≠upperCenter := by
  intro h
  have first : T^[188] upperCenter=1 := by decide +kernel
  have many (i : ℕ) : T^[d*i] upperCenter=upperCenter := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,iterate_add_apply,h,ih]
  have room : 188≤d*188 := Nat.le_mul_of_pos_left _ dp
  have ret : T^[d*188-188] 1=upperCenter := by rw [←first,←iterate_add_apply,Nat.sub_add_cancel room,many]
  have cap:=two (by decide : 1≤2) (d*188-188)
  rw [ret] at cap
  exact (by decide : ¬upperCenter≤2) cap

#print axioms small_avoids
#print axioms transient
end CollatzConjecture.OriginalPrimitiveTwoCenter
