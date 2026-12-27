import Collatz.Community.Ledger.DeadGatesCallback
import Collatz.Community.Ledger.SparseMeetLocalization

/-! # A needed gate means an earlier failure (n-266366593e, Theorem 3)

Let `B` be a sparse parent whose callback holds although the arms do not meet and are not both
funded, so that the callback at `B` really uses a gate edge. Then

* `live_gate_of_gate_needed`: some earlier sparse `c < B` is not dead at `B`; in particular `c` does
  not meet `9c - 1`;
* `earlier_failure_of_gate_needed`: there is a sparse `c < B` with `¬ Meet c (9c - 1)`, all earlier
  sparse parents meeting, and `¬ Callback c`: the callback already fails strictly below `B`.

* `first_failure_no_gate`: at the least sparse parent where the callback fails, hence at the first
  open parent of Step on `S`, no gate edge helps: all earlier gates are dead.

So gate edges never pay a parent that direct meetings and the size lever leave unpaid before the
first failure. A strength statement; no link is proved. -/

namespace CollatzConjecture.GateNeededEarlierFailure

open OriginalWalletGraph DeadGatesCallback SparseMeetLocalization

theorem live_gate_of_gate_needed {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (cb : Callback B) (nm : ¬ Meet B (9*B-1)) (nf : ¬ (Funded B B ∧ Funded B (9*B-1))) :
    ∃ c, 0 < c ∧ TriplingMersenneSupport.S c ∧ c < B ∧ ¬ Dead B c := by
  by_contra hno
  have hd : AllDead B := by
    intro c pc sc lt
    by_contra nd
    exact hno ⟨c, pc, sc, lt, nd⟩
  rcases (callback_iff_meet_or_funded hB hd).mp cb with m | f
  · exact nm m
  · exact nf f

/-- The least sparse parent without a meeting, below a given one. -/
theorem least_non_meeting {c : ℕ} (pc : 0 < c) (sc : TriplingMersenneSupport.S c)
    (nm : ¬ Meet c (9*c-1)) :
    ∃ d, 0 < d ∧ TriplingMersenneSupport.S d ∧ d ≤ c ∧ ¬ Meet d (9*d-1) ∧ EarlierMeets d := by
  classical
  have ex : ∃ d, 0 < d ∧ TriplingMersenneSupport.S d ∧ ¬ Meet d (9*d-1) := ⟨c, pc, sc, nm⟩
  have spec := Nat.find_spec ex
  refine ⟨Nat.find ex, spec.1, spec.2.1, Nat.find_min' ex ⟨pc, sc, nm⟩, spec.2.2, ?_⟩
  intro e pe se lt
  by_contra ne
  exact absurd (Nat.find_min' ex ⟨pe, se, ne⟩) (by omega)

theorem earlier_failure_of_gate_needed {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (cb : Callback B) (nm : ¬ Meet B (9*B-1)) (nf : ¬ (Funded B B ∧ Funded B (9*B-1))) :
    ∃ d, 0 < d ∧ TriplingMersenneSupport.S d ∧ d < B ∧ ¬ Meet d (9*d-1) ∧ EarlierMeets d ∧
      ¬ Callback d := by
  obtain ⟨c, pc, sc, lt, nd⟩ := live_gate_of_gate_needed hB cb nm nf
  have ncm : ¬ Meet c (9*c-1) := fun m => nd (Or.inl m)
  obtain ⟨d, pd, sd, le, ndm, em⟩ := least_non_meeting pc sc ncm
  exact ⟨d, pd, sd, by omega, ndm, em, (least_failure sd em ndm).1⟩

/-- At a sparse parent below which every sparse callback holds, all earlier gates are dead: they
all meet. -/
theorem first_failure_no_gate {B : ℕ}
    (prior : ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → Callback c) :
    EarlierMeets B := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro pc sc lt
    exact (callback_iff_meet sc (fun e pe se le => ih e le pe se (by omega))).mp
      (prior c pc sc lt)

/-- Hence at such a parent the callback is the plain meeting. -/
theorem callback_iff_meet_of_prior {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (prior : ∀ c, 0 < c → TriplingMersenneSupport.S c → c < B → Callback c) :
    Callback B ↔ Meet B (9*B-1) :=
  callback_iff_meet hB (first_failure_no_gate prior)

#print axioms earlier_failure_of_gate_needed
#print axioms first_failure_no_gate
#print axioms callback_iff_meet_of_prior

end CollatzConjecture.GateNeededEarlierFailure
