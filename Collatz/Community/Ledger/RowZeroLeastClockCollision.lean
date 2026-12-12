import Collatz.Community.Ledger.RegistryRowZeroWordCount

/-! A least-clock witness and its length-59 word do not determine the
row-zero parent. The inverse replay uses a proved arithmetic cap. -/
namespace CollatzConjecture.RowZeroLeastClockCollision

open Function Finset RegistryRowZeroWordCount FullHorizonOccupancy

private def cap (M : ℕ) : ℕ → ℕ
  | 0 => M
  | i+1 => (3*cap M i+1)/2

private def starts (M : ℕ) : ℕ → ℕ → List ℕ
  | 0, v => if 0 < v ∧ v ≤ M then [v] else []
  | i+1, v => if v ≤ cap M (i+1) then
      starts M i (2*v) ++ (if v%3=2 then starts M i ((2*v-1)/3) else [])
    else []

private theorem step_preimage (x v : ℕ) :
    shortcutStep x = v ↔ x=2*v ∨ (v%3=2 ∧ x=(2*v-1)/3) := by
  constructor
  · intro h
    rw [shortcutStep] at h
    split at h
    · rename_i even
      rw [Nat.even_iff] at even
      left
      omega
    · rename_i nEven
      rw [Nat.even_iff] at nEven
      right
      constructor <;> omega
  · rintro (rfl | ⟨rem, rfl⟩)
    · rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    · rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega

private theorem reach_cap (M x i : ℕ) (hx : x ≤ M) :
    shortcutStep^[i] x ≤ cap M i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply', cap, shortcutStep]
    split <;> omega

private theorem starts_spec (M i v z : ℕ) :
    z ∈ starts M i v ↔ 0 < z ∧ z ≤ M ∧ shortcutStep^[i] z = v := by
  induction i generalizing v with
  | zero =>
    by_cases h : 0 < v ∧ v ≤ M
    · simp [starts,h]
      omega
    · simp [starts,h]
      omega
  | succ i ih =>
    by_cases h : v ≤ cap M (i+1)
    · rw [starts,ite_eq_left h,List.mem_append,ih,iterate_succ_apply',step_preimage]
      by_cases hm : v%3=2
      · rw [ite_eq_left hm,ih]
        tauto
      · rw [ite_eq_right hm]
        simp [hm]
    · rw [starts,ite_eq_right h]
      refine ⟨fun empty => False.elim (List.not_mem_nil empty), ?_⟩
      rintro ⟨_, hz, rfl⟩
      exact False.elim (h (reach_cap M z (i+1) hz))

private def liveCheck (x : ℕ) : Bool :=
  (List.range (x.log2+2)).all fun i => decide (x ≤ shortcutStep^[i] x)

private theorem checked_live {x : ℕ} (p : 0 < x) (h : liveCheck x = true) : Live x := by
  refine ⟨p,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

private theorem checked_row {D : ℕ} (lo : 2^75 ≤ D) (hi : D < 2^76)
    (bound : 154 ≤ D) (phase : D%144=10) (live : liveCheck (4*D-1) = true) :
    D ∈ rowZeroBand 75 := by
  classical
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,bound,phase,checked_live (by omega) live⟩

private def minCheck (D j y : ℕ) : Bool :=
  ((List.range j).all fun i => (starts (D/196609) i (9*D-1)).isEmpty) &&
  decide (starts (D/196609) j (9*D-1)=[y])

private theorem checked_unique {D j y : ℕ} (h : minCheck D j y = true)
    (z i : ℕ) (zp : 0 < z) (cost : 196609*z ≤ D) (ij : i ≤ j)
    (hit : shortcutStep^[i] z = 9*D-1) : i=j ∧ z=y := by
  have limits : z ≤ D/196609 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have mem := (starts_spec (D/196609) i (9*D-1) z).mpr ⟨zp,limits,hit⟩
  have split := Bool.and_eq_true_iff.mp h
  by_cases e : i=j
  · subst i
    have single := of_decide_eq_true split.2
    rw [single] at mem
    exact ⟨rfl,List.mem_singleton.mp mem⟩
  · have empty := List.all_eq_true.mp split.1 i (List.mem_range.mpr (by omega))
    cases eq : starts (D/196609) i (9*D-1) with
    | nil => simp [eq] at mem
    | cons hd tl => simp [eq] at empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The two original parents occupy the same dyadic band. The two
distinct least clocks have exactly the same affordable start. -/
theorem witness :
    let B : ℕ := 62899105613239971467290
    let C : ℕ := 67168136707107332811994
    let y : ℕ := 303041933778906751
    B ∈ rowZeroBand 75 ∧ C ∈ rowZeroBand 75 ∧ B ≠ C ∧
    0 < y ∧ y < 2^59 ∧ 196609*y ≤ B ∧ 196609*y ≤ C ∧
    shortcutStep^[60] y = 9*B-1 ∧ shortcutStep^[71] y = 9*C-1 ∧
    (∀ z j, 0 < z → 196609*z ≤ B → j ≤ 60 → shortcutStep^[j] z = 9*B-1 → j=60 ∧ z=y) ∧
    (∀ z j, 0 < z → 196609*z ≤ C → j ≤ 71 → shortcutStep^[j] z = 9*C-1 → j=71 ∧ z=y) := by
  dsimp only
  exact ⟨checked_row (by decide) (by decide) (by decide) (by decide) (by decide),
    checked_row (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    checked_unique (by decide),checked_unique (by decide)⟩

#print axioms witness
end CollatzConjecture.RowZeroLeastClockCollision
