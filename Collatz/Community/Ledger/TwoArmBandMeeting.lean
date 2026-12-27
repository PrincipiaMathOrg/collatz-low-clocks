import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.OneFamilyComponentMinimum

/-! Unpaid two-arm meetings in a finite height band at the original sparse rank.
This extends Ryan Sandford's paid forward-band reduction. The first-arrival
cardinality argument below is adapted from his TriplingForwardBandResidual.
The invariant-label transport is Mali's OneFamilyComponentMinimum.joined_label.
-/

namespace CollatzConjecture.TwoArmBandMeeting

open Function

/-- The initial orbit segment, stopped at the first state above the band. -/
def segment (M : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, x => if x ≤ M then [x] else []
  | t + 1, x => if x ≤ M then x :: segment M f t (f x) else []

def Arrival (M : ℕ) (f : ℕ → ℕ) (x z j : ℕ) : Prop :=
  (∀ i ≤ j, f^[i] x ≤ M) ∧ f^[j] x = z

theorem mem_segment (M : ℕ) (f : ℕ → ℕ) (t x z : ℕ) :
    z ∈ segment M f t x ↔ ∃ j ≤ t, Arrival M f x z j := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x ≤ M <;> simp [segment, Arrival, hx, eq_comm]
  | succ t ih =>
    by_cases hx : x ≤ M
    · simp only [segment, ite_eq_left hx, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, hj, bounds, hit⟩)
        · exact ⟨0, by omega, by simpa [Arrival] using hx⟩
        · refine ⟨j+1, by omega, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simpa using hx
            | succ i => simpa only [Function.iterate_succ_apply] using bounds i (by omega)
          · simpa only [Function.iterate_succ_apply] using hit
      · rintro ⟨j, hj, bounds, hit⟩
        cases j with
        | zero => exact Or.inl (by simpa using hit.symm)
        | succ j =>
          refine Or.inr ⟨j, by omega, ?_, ?_⟩
          · intro i hi
            simpa only [Function.iterate_succ_apply] using bounds (i+1) (by omega)
          · simpa only [Function.iterate_succ_apply] using hit
    · simp only [segment, ite_eq_right hx, List.not_mem_nil, false_iff]
      rintro ⟨j, _, bounds, _⟩
      exact hx (by simpa using bounds 0 (Nat.zero_le _))

private theorem first_arrival_le (M : ℕ) (f : ℕ → ℕ) (x z : ℕ)
    (h : ∃ j, Arrival M f x z j) : ∃ j ≤ M, Arrival M f x z j := by
  classical
  let j := Nat.find h
  have hj : Arrival M f x z j := Nat.find_spec h
  let v : Fin (j+1) → Fin (M+1) := fun i =>
    ⟨f^[i.val] x, by have hle := hj.1 i.val (by omega); omega⟩
  have short {i k : Fin (j+1)} (ik : i.val < k.val) (eq : v i = v k) : False := by
    have same : f^[i.val] x = f^[k.val] x := congrArg Fin.val eq
    let t := j - k.val
    have jEq : t+k.val = j := by have b := k.isLt; omega
    have lt : t+i.val < j := by omega
    have orbit : f^[t+i.val] x = f^[j] x := by
      rw [iterate_add_apply, same, ← iterate_add_apply, jEq]
    have hit : Arrival M f x z (t+i.val) :=
      ⟨fun i' hi' => hj.1 i' (by omega), orbit.trans hj.2⟩
    exact (not_lt_of_ge (Nat.find_min' h hit)) lt
  have inj : Injective v := by
    intro i k eq
    apply Fin.ext
    rcases lt_trichotomy i.val k.val with ik | e | ki
    · exact False.elim (short ik eq)
    · exact e
    · exact False.elim (short ki eq.symm)
  have card := Fintype.card_le_of_injective v inj
  simp only [Fintype.card_fin] at card
  exact ⟨j, by omega, hj⟩

def meetBand (M x y : ℕ) : Bool :=
  let right := segment M shortcutStep M y
  (segment M shortcutStep M x).any fun z => decide (z ∈ right)

theorem meetBand_iff (M x y : ℕ) : meetBand M x y = true ↔
    ∃ z i j, Arrival M shortcutStep x z i ∧ Arrival M shortcutStep y z j := by
  simp only [meetBand, List.any_eq_true, decide_eq_true_eq, mem_segment]
  constructor
  · rintro ⟨z, ⟨i, _, hi⟩, j, _, hj⟩
    exact ⟨z,i,j,hi,hj⟩
  · rintro ⟨z,i,j,hi,hj⟩
    exact ⟨z, first_arrival_le _ _ _ _ ⟨i,hi⟩, first_arrival_le _ _ _ _ ⟨j,hj⟩⟩

def Residual (B : ℕ) : Prop :=
  TriplingForwardBandResidual.ResidualBand B ∧ meetBand (B^2) B (9*B-1) = false

theorem outside_step : OneFamilyResidual.StepOn (fun B => ¬ Residual B) := by
  intro P hp B pos sparse off below
  by_cases old : TriplingForwardBandResidual.ResidualBand B
  · have meeting : meetBand (B^2) B (9*B-1) = true := by
      cases e : meetBand (B^2) B (9*B-1) with
      | false => exact False.elim (off ⟨old,e⟩)
      | true => rfl
    obtain ⟨z,i,j,hi,hj⟩ := (meetBand_iff ..).mp meeting
    exact OneFamilyComponentMinimum.joined_label hp ⟨i,j,hi.2.trans hj.2.symm⟩
  · exact TriplingForwardBandResidual.outside_band_step P hp B pos sparse old below

theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_step

/-- At any parent the remaining obligation is exactly the previous one together
with disjointness of the two in-band orbit segments, at all independent clocks. -/
theorem residual_iff (B : ℕ) : Residual B ↔
    TriplingForwardBandResidual.ResidualBand B ∧
    ¬ ∃ z i j, Arrival (B^2) shortcutStep B z i ∧ Arrival (B^2) shortcutStep (9*B-1) z j := by
  unfold Residual
  rw [← meetBand_iff]
  cases meetBand (B^2) B (9*B-1) <;> simp

/-- A payment after an in-band arrival pays the original arm. -/
theorem forwardBand_of_arrival {B M x z i : ℕ} (arrived : Arrival M shortcutStep x z i)
    (tail : TriplingForwardBandResidual.forwardBand B M z = true) :
    TriplingForwardBandResidual.forwardBand B M x = true := by
  obtain ⟨j, bound, paid⟩ := (TriplingForwardBandResidual.forwardBand_iff ..).mp tail
  apply (TriplingForwardBandResidual.forwardBand_iff ..).mpr
  refine ⟨j+i, ?_, ?_⟩
  · intro k hk
    by_cases early : k ≤ i
    · exact arrived.1 _ early
    · have split : k = (k-i)+i := by omega
      rw [split, Function.iterate_add_apply, arrived.2]
      exact bound _ (by omega)
  · rw [Function.iterate_add_apply, arrived.2]
    exact paid

/-- At a newly discharged old residual parent, the common tail itself cannot
reach a funded positive label inside the band. -/
theorem unpaid_common_tail {B z i j : ℕ} (old : TriplingForwardBandResidual.ResidualBand B)
    (lo : Arrival (B^2) shortcutStep B z i) (hi : Arrival (B^2) shortcutStep (9*B-1) z j) :
    TriplingForwardBandResidual.forwardBand B (B^2) z = false := by
  cases e : TriplingForwardBandResidual.forwardBand B (B^2) z with
  | false => rfl
  | true =>
    have both : TriplingForwardBandResidual.bandPair B = true := by
      unfold TriplingForwardBandResidual.bandPair
      simp only [forwardBand_of_arrival lo e, forwardBand_of_arrival hi e, Bool.true_and]
    exact Bool.noConfusion (old.2.symm.trans both)

theorem bandPair_false_of_lt_wallet (B : ℕ) (hB : B < 196609) :
    TriplingForwardBandResidual.bandPair B = false := by
  have noWallet : TriplingForwardBandResidual.forwardBand B (B^2) B = false := by
    cases e : TriplingForwardBandResidual.forwardBand B (B^2) B with
    | false => rfl
    | true =>
      obtain ⟨j, _, pos, fee⟩ := (TriplingForwardBandResidual.forwardBand_iff ..).mp e
      omega
  unfold TriplingForwardBandResidual.bandPair
  simp only [noWallet, Bool.false_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The first paper request (source 615) gives an actual strict witness.
The wallet admits no positive label here. The arms meet at 29, after 4 and 31 steps. -/
theorem strict_on_sparse :
    TriplingMersenneSupport.S 154 ∧ TriplingForwardBandResidual.ResidualBand 154 ∧ ¬ Residual 154 := by
  let r : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩
  have row : TriplingMersenneSupport.paperRequests[0]? = some r := rfl
  have hs : TriplingMersenneSupport.S 154 :=
    TriplingOneFamilySparseRequests.sparse_of_request (List.mem_of_getElem? row) (t := 0)
      (by decide) (by decide) (by decide)
  have old : TriplingFullHorizonResidual.Residual4 154 := by
    change TriplingFullHorizonResidual.test4 1 = false
    decide
  have meeting : meetBand (154^2) 154 (9*154-1) = true := by
    apply (meetBand_iff ..).mpr
    refine ⟨29,4,31,⟨?_,by decide⟩,⟨?_,by decide⟩⟩
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      interval_cases i <;> decide
  refine ⟨hs, ⟨old, ?_⟩, fun h => ?_⟩
  · exact bandPair_false_of_lt_wallet 154 (by decide)
  · exact Bool.noConfusion (h.2.symm.trans meeting)

#print axioms meetBand_iff
#print axioms outside_step
#print axioms collatz_iff_residual
#print axioms strict_on_sparse
end CollatzConjecture.TwoArmBandMeeting
