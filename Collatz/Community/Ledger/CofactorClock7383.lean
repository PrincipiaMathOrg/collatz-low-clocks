import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

namespace CollatzConjecture.CofactorClock7383
open Function FullHorizonOccupancy
/-- An affine source address shared by the two genuine candidate rows 9638 and 9641. -/
def z (t : ℕ) := 157633264952066298+2^60*t
def n (v : ℕ) := 745471+53747712*v
def y (v : ℕ) := 3141403+226492416*v
def tail (t : ℕ) := 71554737915284742589098782+3^56*t

private theorem lift (N s j X d : ℕ) (div : 2^j ∣ s) (endAt : shortcutStep^[j] N=X)
    (slope : shortcutSlope j N*(s/2^j)=d)
    (clean : (List.range (j+1)).all (fun i => decide (2^i ≤ shortcutSlope i N))=true)
    (t : ℕ) : shortcutStep^[j] (N+s*t)=X+d*t ∧ ∀ i ≤ j, N+s*t ≤ shortcutStep^[i] (N+s*t) := by
  have rhs : N+s*t=N+2^j*((s/2^j)*t) := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' div]
  constructor
  · rw [rhs,shortcutIterate_add_pow,endAt,← Nat.mul_assoc,slope]
  · intro i hi
    have mod : Nat.ModEq (2^j) (N+s*t) N := by rw [rhs];exact Nat.add_mul_mod_self_left _ _ _
    apply prefix_no_drop (mod.of_dvd (pow_dvd_pow 2 hi))
    exact of_decide_eq_true (List.all_eq_true.mp clean i (List.mem_range.mpr (by omega)))

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem parent_arm (t : ℕ) : shortcutStep^[73] (n (z t))=tail t ∧
    ∀ i ≤ 73, n (z t) ≤ shortcutStep^[i] (n (z t)) := by
  rw [show n (z t)=8472427326263353190555647+(53747712*2^60)*t by unfold n z;ring]
  exact lift _ _ 73 _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) _
theorem helper_arm (t : ℕ) : shortcutStep^[83] (y (z t))=tail t ∧
    ∀ i ≤ 83, y (z t) ≤ shortcutStep^[i] (y (z t)) := by
  rw [show y (z t)=35702739020961620029337371+(226492416*2^60)*t by unfold y z;ring]
  exact lift _ _ 83 _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) _

private theorem pull_live {Y X j : ℕ} (pos : 0 < Y) (join : shortcutStep^[j] Y=X)
    (safe : ∀ i ≤ j, Y ≤ shortcutStep^[i] Y) (alive : Live X) : Live Y := by
  have le : Y ≤ X := join ▸ safe j le_rfl
  have lg := (Nat.le_log2 alive.1.ne').2 ((Nat.log2_self_le pos.ne').trans le)
  refine ⟨pos,?_⟩
  intro i hi
  by_cases short : i ≤ j
  · exact safe i short
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
  rw [hw,add_comm j w,iterate_add_apply,join]
  exact le.trans (alive.2 w (by omega))

theorem joint (t : ℕ) (alive : Live (tail t)) : Live (n (z t)) ∧ Live (y (z t)) :=
  ⟨pull_live (by unfold n;omega) (parent_arm t).1 (parent_arm t).2 alive,
    pull_live (by unfold y;omega) (helper_arm t).1 (helper_arm t).2 alive⟩

theorem odd_stride : Odd (3^56 : ℕ) := by decide
theorem favorable (t : ℕ) : (91+6561*z t)%4=1 := by unfold z;omega
#print axioms parent_arm
#print axioms helper_arm
#print axioms joint
end CollatzConjecture.CofactorClock7383
