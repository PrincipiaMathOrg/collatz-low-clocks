import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyRetainedSource

/-! Finite forward tests on the two original Sparse arms at the same buyer.
The tests may use different witness clocks and can demand extra price savings. -/

namespace CollatzConjecture.OneFamilySparseForwardWindow

open OneFamilyChainEndToEnd (V label_iterate)
open OneFamilyRetainedSource (ForwardPaid)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

/-- The height parameter is explicit so the clock can also be used on an octave. -/
def clock (H : ℕ) : ℕ := 4 * ((H + 6) / 3)

/-- Scan clocks zero through the supplied fuel, including both endpoints. -/
def scan (B gain : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0 < x ∧ 2^gain * (196609*x) ≤ B)
  | j+1, x => decide (0 < x ∧ 2^gain * (196609*x) ≤ B) ||
      scan B gain j (shortcutStep x)

theorem scan_iff (B gain j x : ℕ) :
    scan B gain j x = true ↔
      ∃ i ≤ j, 0 < shortcutStep^[i] x ∧ 2^gain * (196609 * shortcutStep^[i] x) ≤ B := by
  induction j generalizing x with
  | zero =>
    simp [scan]
  | succ j ih =>
    rw [scan, Bool.or_eq_true_iff, decide_eq_true_eq, ih]
    constructor
    · rintro (now | ⟨i, hi, future⟩)
      · exact ⟨0, Nat.zero_le _, now⟩
      · exact ⟨i+1, Nat.succ_le_succ hi, by simpa only [Function.iterate_succ_apply] using future⟩
    · rintro ⟨i, hi, paid⟩
      cases i with
      | zero => exact Or.inl paid
      | succ i =>
        exact Or.inr ⟨i, Nat.le_of_succ_le_succ hi, by
          simpa only [Function.iterate_succ_apply] using paid⟩

theorem forwardPaid_of_scans {B g l h : ℕ}
    (lower : scan B g l B = true) (upper : scan B g h (9*B-1) = true) : ForwardPaid B := by
  obtain ⟨i, _, ip, ic⟩ := (scan_iff ..).mp lower
  obtain ⟨j, _, jp, jc⟩ := (scan_iff ..).mp upper
  have smaller (x : ℕ) : x ≤ 2^g*x := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 2))
  exact ⟨i, j, ip, (smaller _).trans ic, jp, (smaller _).trans jc⟩

/-- Both labels are determined by the original interval at this very buyer. -/
theorem labels_of_forwardPaid {B : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B) (paid : ForwardPaid B) :
    (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) := by
  obtain ⟨i, j, ip, ic, jp, jc⟩ := paid
  have floorPrice : B ≤ V B := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have anchor (x : ℕ) (pos : 0 < x) (cost : 196609*x ≤ B) : P x ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel := Nat.size)
      OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
      inv below pos (cost.trans floorPrice)
  exact ⟨(label_iterate inv i B).trans (anchor _ ip ic),
    (label_iterate inv j (9*B-1)).trans (anchor _ jp jc)⟩

/-- The two endpoint scans share the original budget B; their witnesses are independent. -/
def Remaining (height gain : ℕ → ℕ) (B : ℕ) : Prop :=
  Residual4 B ∧
    (scan B (gain B) (clock (height B)) B = false ∨
     scan B (gain B) (clock (height B)) (9*B-1) = false)

theorem stepOn_iff (height gain : ℕ → ℕ) :
    StepOn Residual4 ↔ StepOn (Remaining height gain) := by
  constructor
  · intro all P inv B pos sparse rem below
    exact all P inv B pos sparse rem.1 below
  · intro rest P inv B pos sparse r4 below
    cases lo : scan B (gain B) (clock (height B)) B with
    | false => exact rest P inv B pos sparse ⟨r4, Or.inl lo⟩ below
    | true =>
      cases hi : scan B (gain B) (clock (height B)) (9*B-1) with
      | false => exact rest P inv B pos sparse ⟨r4, Or.inr hi⟩ below
      | true =>
        obtain ⟨l, h⟩ := labels_of_forwardPaid inv below (forwardPaid_of_scans lo hi)
        exact l.trans h.symm

theorem original_iff (height gain : ℕ → ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (Remaining height gain) :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans (stepOn_iff height gain)

theorem octave_iff :
    (∀ n, 0 < n → ReachesOne n) ↔ StepOn (Remaining Nat.log2 (fun _ => 0)) :=
  original_iff _ _

open TriplingMersenneSupport (paperRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay parent sparse sparse_of_request)

private def controlRay : RequestRay := ⟨771999,497664,83376010,53747712⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem control_mem : controlRay ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  let c := chunks[184]'(by decide +kernel)
  refine ⟨c, List.getElem_mem (by decide +kernel : 184 < chunks.length), ?_⟩
  apply List.mem_of_getElem? (i := 34)
  dsimp only [c]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- A genuine original Sparse buyer passes both new scans while satisfying the old residual. -/
theorem strict_control :
    TriplingMersenneSupport.S 137123722 ∧ Residual4 137123722 ∧
    ¬ Remaining Nat.log2 (fun _ => 0) 137123722 := by
  refine ⟨?_, ?_, ?_⟩
  · change sparse Nat.size paperRequests (parent controlRay 1) = true
    apply sparse_of_request control_mem (by decide)
    · decide
    · decide +kernel
  · change TriplingFullHorizonResidual.test4 (137123722/144) = false
    decide +kernel
  · intro rem
    have lo : scan 137123722 0 (clock (Nat.log2 137123722)) 137123722 = true := by decide +kernel
    have hi : scan 137123722 0 (clock (Nat.log2 137123722)) (9*137123722-1) = true := by decide +kernel
    rcases rem.2 with h | h
    · exact Bool.noConfusion (lo.symm.trans h)
    · exact Bool.noConfusion (hi.symm.trans h)

end CollatzConjecture.OneFamilySparseForwardWindow
