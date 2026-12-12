import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.SecondaryComparisonForms
import Collatz.Community.Ledger.TriplingProfile214UniformCofactor
import Collatz.Community.Ledger.OneFamilyStepBridge
import Mathlib
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# A distinct earlier sparse gate on the failed-cofactor progression

The new physical parent is `(3B+10)/4`. Row 189 transfers full literal
source survival from the target's request source after nine ordinary
shortcuts. The original sparse Below pays its comparison whenever this source is live.
-/
namespace CollatzConjecture.FailedCofactorAlternatePurchase

open Function
open TriplingOneFamilySparseRequests (RequestRay drops source parent sparse_iff sparse_of_request)
open TriplingMersenneSupport (S initialRequests paperRequests chunks)
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

def target (t : ℕ) : ℕ := 47019283786+61917364224*t
def alternate (t : ℕ) : ℕ := 35264462842+46438023168*t
def targetSource (t : ℕ) : ℕ := 4408057855+5804752896*t
def alternateSource (t : ℕ) : ℕ := 3095919919+4076863488*t

private def rowOne : RequestRay := ⟨12799,6912,136522,73728⟩
private def rowAlternate : RequestRay := ⟨118063,82944,1344826,944784⟩

private theorem no_drop_iff (n x k : ℕ) :
    drops n k x=false ↔ ∀ i≤ k, 0< shortcutStep^[i] x → n≤ shortcutStep^[i] x := by
  induction k generalizing x with
  | zero =>
    simp only [drops,decide_eq_false_iff_not,Nat.le_zero,forall_eq,iterate_zero_apply]
    omega
  | succ k ih =>
    rw [drops,Bool.or_eq_false_iff,decide_eq_false_iff_not,ih]
    constructor
    · rintro ⟨now,later⟩ i hi pos
      cases i with
      | zero => simp only [iterate_zero_apply] at pos ⊢; omega
      | succ i =>
        rw [iterate_succ_apply] at pos ⊢
        exact later i (by omega) pos
    · intro all
      refine ⟨?_,?_⟩
      · intro ⟨pos,lt⟩
        have low : n≤ x := all 0 (by omega) pos
        omega
      · intro i hi pos
        exact all (i+1) (by omega) (by rwa [iterate_succ_apply])

/-- The canonical row-one request witnesses sparse target membership at
every parameter where its full literal source survives. -/
theorem target_sparse_of_live {t : ℕ}
    (live : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) :
    S (target t) := by
  have mem : rowOne∈paperRequests := List.mem_of_getElem?
    (by decide : paperRequests[1]?=some rowOne)
  have hs : source rowOne (637738+839808*t)=targetSource t := by
    unfold source rowOne targetSource
    ring
  have hp : parent rowOne (637738+839808*t)=target t := by
    unfold parent rowOne target
    ring
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (target t)=true
  rw [←hp]
  refine sparse_of_request mem (by decide) ?_ ?_
  · rw [hp]
    unfold target
    omega
  · rw [hs]
    exact live

private theorem alternate_prefix {j : ℕ} (hj : j≤ 9) (t : ℕ) :
    alternateSource t≤ shortcutStep^[j] (alternateSource t) := by
  have flags : (2:ℕ)^j ∣ 4076863488 ∧
      3095919919≤ shortcutStep^[j] 3095919919 ∧
      4076863488≤ shortcutSlope j 3095919919*(4076863488/2^j) := by
    interval_cases j <;> decide
  obtain ⟨v,sv⟩ := flags.1
  have len : 4076863488/2^j=v := by rw [sv,Nat.mul_div_cancel_left _ (by positivity)]
  rw [len] at flags
  rw [show alternateSource t=3095919919+2^j*(v*t) by unfold alternateSource; rw [sv];ring,
    shortcutIterate_add_pow]
  simp only [←Nat.mul_assoc,←sv]
  exact Nat.add_le_add flags.2.1 (Nat.mul_le_mul_right _ flags.2.2)

theorem alternate_source_orbit (t : ℕ) :
    shortcutStep^[9] (alternateSource t)=targetSource t := by
  rw [show alternateSource t=3095919919+2^9*(7962624*t) by unfold alternateSource;ring,
    shortcutIterate_add_pow,show shortcutStep^[9] 3095919919=4408057855 by decide,
    show shortcutSlope 9 3095919919=729 by decide]
  unfold targetSource
  ring

private theorem alternate_survives {t : ℕ}
    (live : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) :
    drops (alternateSource t) (Nat.size (alternateSource t)) (alternateSource t)=false := by
  have small : alternateSource t≤ targetSource t := by unfold alternateSource targetSource;omega
  apply (no_drop_iff ..).mpr
  intro i hi pos
  by_cases initial : i≤ 9
  · exact alternate_prefix initial t
  · rw [show i=(i-9)+9 by omega,iterate_add_apply,alternate_source_orbit] at pos ⊢
    have horizon : i-9≤ Nat.size (targetSource t) :=
      (Nat.sub_le i 9).trans (hi.trans (Nat.size_le_size small))
    exact small.trans ((no_drop_iff ..).mp live _ horizon pos)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem alternate_mem : rowAlternate∈paperRequests := by
  let c := chunks[2]'(by decide)
  have hc : c∈chunks := List.getElem_mem _
  have hr : (readRows c.1 c.2.1 (unpack c.2.2))[59]?=some rowAlternate := by decide
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_of_getElem? hr⟩)

/-- Native row 189 inherits full survival from the target source. -/
theorem alternate_sparse_of_target_live {t : ℕ}
    (live : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) :
    S (alternate t) := by
  have hs : source rowAlternate (37324+49152*t)=alternateSource t := by
    unfold source rowAlternate alternateSource
    ring
  have hp : parent rowAlternate (37324+49152*t)=alternate t := by
    unfold parent rowAlternate alternate
    ring
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (alternate t)=true
  rw [←hp]
  refine sparse_of_request alternate_mem (by decide) ?_ ?_
  · rw [hp]
    unfold alternate
    omega
  · rw [hs]
    exact alternate_survives live

theorem alternate_price (t : ℕ) : alternate t< target t := by
  unfold alternate target
  omega

theorem lower_merger (t : ℕ) :
    shortcutStep^[4] (alternate t)=shortcutStep^[6] (target t) := by
  rw [show alternate t=35264462842+2^4*(2902376448*t) by unfold alternate;ring,
    shortcutIterate_add_pow,show shortcutStep^[4] 35264462842=6612086783 by decide,
    show shortcutSlope 4 35264462842=3 by decide,
    show target t=47019283786+2^6*(967458816*t) by unfold target;ring,
    shortcutIterate_add_pow,show shortcutStep^[6] 47019283786=6612086783 by decide,
    show shortcutSlope 6 47019283786=9 by decide]
  ring

/-- The unchanged original sparse Below pays the alternate gate on the explicit live source. -/
theorem paid_alternate_of_target_live {P : ℕ→Prop} {t : ℕ}
    (live : drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (target t)) :
    P (alternate t) ↔ P (9*alternate t-1) :=
  OneFamilyStepBridge.q_of_sparse_below (target_sparse_of_live live) (alternate_sparse_of_target_live live) (alternate_price t) below

#print axioms target_sparse_of_live
#print axioms alternate_sparse_of_target_live
#print axioms lower_merger
#print axioms paid_alternate_of_target_live

end CollatzConjecture.FailedCofactorAlternatePurchase


namespace CollatzConjecture.FailedCofactorAlternatePurchase

open Function
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)

/-- The shorter of the two terminal inputs is approximately 0.1335 B.
Both inputs are obtained from the actual physical upper arms. -/
def terminal (t : ℕ) : ℕ := 6276316751+8264970432*t

theorem upper_endpoints (t : ℕ) :
    shortcutStep^[14] (9*target t-1)=terminal t ∧
    shortcutStep^[8] (9*alternate t-1)=16*terminal t-1 := by
  constructor
  · rw [show 9*target t-1=(9*47019283786-1)+2^14*(34012224*t) by unfold target;omega,
      shortcutIterate_add_pow, show shortcutStep^[14] (9*47019283786-1)=6276316751 by decide,
      show shortcutSlope 14 (9*47019283786-1)=243 by decide]
    unfold terminal
    ring
  · rw [show 9*alternate t-1=(9*35264462842-1)+2^8*(1632586752*t) by unfold alternate;omega,
      shortcutIterate_add_pow, show shortcutStep^[8] (9*35264462842-1)=100421068015 by decide,
      show shortcutSlope 8 (9*35264462842-1)=81 by decide]
    unfold terminal
    omega

/-- At the original rank, the parent comparison is exactly a fixed
multiplier comparison on the shorter physical terminal. -/
theorem callback_iff_terminal_of_source {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (live : TriplingOneFamilySparseRequests.drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) (below : TriplingAgreementBelowWith V P (target t)) :
    (P (target t) ↔ P (9*target t-1)) ↔ (P (terminal t) ↔ P (16*terminal t-1)) := by
  have lower := (label_iterate inv 6 (target t)).trans
    ((lower_merger t) ▸ (label_iterate inv 4 (alternate t))).symm
  have ends := upper_endpoints t
  have paid := paid_alternate_of_target_live live below
  have l : P (target t) ↔ P (16*terminal t-1) :=
    lower.trans (paid.trans (ends.2 ▸ label_iterate inv 8 (9*alternate t-1)))
  have r : P (9*target t-1) ↔ P (terminal t) :=
    ends.1 ▸ label_iterate inv 14 (9*target t-1)
  exact (iff_congr l r).trans ⟨Iff.symm,Iff.symm⟩

/-- The remaining comparison can also be expressed as a single secondary
gate. Its nonadmissible residue is stated explicitly. -/
theorem callback_iff_secondary_of_source {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (live : TriplingOneFamilySparseRequests.drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) (below : TriplingAgreementBelowWith V P (target t)) :
    (4*terminal t)%9=5 ∧ 4*terminal t< target t ∧
      ((P (target t) ↔ P (9*target t-1)) ↔
        (P (4*terminal t) ↔ P (9*(4*terminal t)-1))) := by
  refine ⟨by unfold terminal;omega, by unfold terminal target;omega,?_⟩
  have shift := TowerForkConstantCase.odd_shift 4 (terminal t) (by unfold terminal;omega)
  have right : P (16*terminal t-1) ↔ P (3^(2+2)*terminal t-1) := by
    exact shift ▸ label_iterate inv 4 (2^4*terminal t-1)
  have gate := SecondaryComparisonForms.Q_of_dyadic inv
    (m:=terminal t) (n:=2) (g:=4*terminal t) (by unfold terminal;omega) (by rfl)
  exact (callback_iff_terminal_of_source inv live below).trans
    ((iff_congr Iff.rfl right).trans gate.symm)

/-- Independent forward endpoints can use the original paid interval. -/
def terminalPaid (t : ℕ) : Prop :=
  ∃ i j : ℕ,
    (shortcutStep^[i] (terminal t)=shortcutStep^[j] (16*terminal t-1)) ∨
    (0< shortcutStep^[i] (terminal t) ∧ 196609*shortcutStep^[i] (terminal t)≤ target t ∧
     0< shortcutStep^[j] (16*terminal t-1) ∧ 196609*shortcutStep^[j] (16*terminal t-1)≤ target t)

theorem callback_of_paid_of_source {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (live : TriplingOneFamilySparseRequests.drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false) (below : TriplingAgreementBelowWith V P (target t))
    (hit : terminalPaid t) : P (target t) ↔ P (9*target t-1) := by
  apply (callback_iff_terminal_of_source inv live below).mpr
  obtain ⟨i,j,meeting|⟨lp,lc,rp,rc⟩⟩ := hit
  · exact (label_iterate inv i _).trans (meeting ▸ (label_iterate inv j _).symm)
  · have left := OneFamilyStepBridge.labels_of_sparse_below inv (target_sparse_of_live live) below lp lc
    have right := OneFamilyStepBridge.labels_of_sparse_below inv (target_sparse_of_live live) below rp rc
    exact (label_iterate inv i _).trans (left.trans (right.symm.trans (label_iterate inv j _).symm))

/-- The full progression at its own physical Below is equivalent to
the secondary obligation just on its remaining unpaid terminal pairs. -/
theorem source_progression_iff_remaining (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t, TriplingOneFamilySparseRequests.drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false → TriplingAgreementBelowWith V P (target t) →
      (P (target t) ↔ P (9*target t-1))) ↔
    (∀ t, TriplingOneFamilySparseRequests.drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false → TriplingAgreementBelowWith V P (target t) → ¬terminalPaid t →
      (P (terminal t) ↔ P (16*terminal t-1))) := by
  classical
  constructor
  · intro h t live below _
    exact (callback_iff_terminal_of_source inv live below).mp (h t live below)
  · intro h t live below
    by_cases paid : terminalPaid t
    · exact callback_of_paid_of_source inv live below paid
    · exact (callback_iff_terminal_of_source inv live below).mpr (h t live below paid)

set_option maxRecDepth 12000 in
theorem first_terminal_payment : terminalPaid 0 := by
  exact ⟨72,78,Or.inr (by decide)⟩

set_option maxRecDepth 12000 in
theorem first_live_callback :
    S (target 0) ∧ ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (target 0) → (P (target 0) ↔ P (9*target 0-1)) := by
  have source : TriplingOneFamilySparseRequests.drops (targetSource 0) (Nat.size (targetSource 0)) (targetSource 0)=false := by decide
  exact ⟨target_sparse_of_live source,fun _ inv below => callback_of_paid_of_source inv source below first_terminal_payment⟩

#print axioms callback_iff_secondary_of_source
#print axioms source_progression_iff_remaining
#print axioms first_terminal_payment

end CollatzConjecture.FailedCofactorAlternatePurchase


namespace CollatzConjecture.FailedCofactorAlternatePurchase

open Function
open PhysicalBinaryRank (Tower)
open TriplingOneFamilySparseRequests (Q)
open TriplingProfile214MersennePurchase (iterate_label)

/-- The common odd ternary unit of the two actual physical arms. -/
def twinCofactor (t : ℕ) : ℕ := 538093+708588*t

private theorem twin_target_form (t : ℕ) :
    TriplingProfile214MersennePurchase.parent (82+108*t)=target t := by
  unfold TriplingProfile214MersennePurchase.parent target
  ring

/-- Both physical arms enter their towers at the same ordinary shortcut clock.
This uses the original chart and no additional purchase. -/
theorem twin_tower_landings (t : ℕ) :
    shortcutStep^[18] (target t)=3^13*twinCofactor t-1 ∧
    shortcutStep^[18] (9*target t-1)=3^10*twinCofactor t-1 := by
  have hp : 1≤ twinCofactor t := by unfold twinCofactor; omega
  have hp5 : 1≤ 3^5*twinCofactor t := by unfold twinCofactor; omega
  have p5 :
      shortcutStep^[5] (target t)=2^13*twinCofactor t-1 := by
    rw [←twin_target_form,TriplingProfile214MersennePurchase.parent_orbit]
    unfold twinCofactor
    omega
  have p13 :
      shortcutStep^[13] (9*target t-1)=2^5*(3^5*twinCofactor t)-1 := by
    rw [←twin_target_form,TriplingProfile214MersennePurchase.parent_right_orbit]
    unfold twinCofactor
    omega
  constructor
  · rw [show (18:ℕ)=13+5 from rfl,iterate_add_apply,p5,
      TowerForkConstantCase.odd_shift 13 _ hp]
  · rw [show (18:ℕ)=5+13 from rfl,iterate_add_apply,p13,
      TowerForkConstantCase.odd_shift 5 _ hp5]
    rw [show (3:ℕ)^10=3^5*3^5 from rfl, Nat.mul_assoc]

/-- The two genuine, unpaid canonical queries lie inside the unchanged original
binary window. They have odd ternary-unit cofactor and crest phase one. -/
theorem twin_tower_window (t : ℕ) :
    Odd (twinCofactor t) ∧ (twinCofactor t)%3≠0 ∧
    (3^8*twinCofactor t)%4=1 ∧ (3^10*twinCofactor t)%4=1 ∧
    2*(2^8*twinCofactor t)≤ target t ∧ 2*(2^10*twinCofactor t)≤ target t ∧
    ¬(196609*(8*(2^8*twinCofactor t)-1)≤ target t) ∧
    ¬(196609*(8*(2^10*twinCofactor t)-1)≤ target t) := by
  rw [Nat.odd_iff]
  unfold twinCofactor target
  norm_num
  omega

private theorem twin_middle {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) : P (3^11*twinCofactor t-1) ↔ P (3^12*twinCofactor t-1) := by
  let x := 3^11*twinCofactor t-1
  have phase : x%4=2 := by dsimp [x,twinCofactor]; omega
  have eq : 3*x+2=3^12*twinCofactor t-1 := by
    dsimp [x,twinCofactor]
    omega
  have merge := TriplingProfile214UniformCofactor.crest_meeting x phase
  rw [eq] at merge
  exact (iterate_label inv 2 x _ merge).trans (iterate_label inv 2 _ _ rfl).symm

private theorem agreement_logic {A B C D : Prop} (mid : B ↔ C) :
    (D ↔ A) ↔ ((A ↔ B) ↔ (C ↔ D)) := by
  classical
  tauto

/-- The actual callback is the agreement of the truth values of the two
canonical tower comparisons. Their middle pair is an ordinary merger. -/
theorem callback_iff_twin_tower_agreement {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (target t) ↔ (Tower P 8 (twinCofactor t) ↔ Tower P 10 (twinCofactor t)) := by
  obtain ⟨lo,hi⟩ := twin_tower_landings t
  have left := iterate_label inv 18 _ _ lo
  have right := iterate_label inv 18 _ _ hi
  have middle := twin_middle inv t
  exact (iff_congr left right).trans (agreement_logic middle)

private theorem matching_logic {A B : Prop} :
    (A ↔ B) ↔ ((A ∧ B) ∨ (¬A ∧ ¬B)) := by
  classical
  tauto

/-- Either pair of matching outcomes proves the callback, including simultaneous
failure of both individual comparisons. -/
theorem callback_iff_matching_twin_outcomes {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (target t) ↔
      ((Tower P 8 (twinCofactor t) ∧ Tower P 10 (twinCofactor t)) ∨
       (¬Tower P 8 (twinCofactor t) ∧ ¬Tower P 10 (twinCofactor t))) := by
  exact (callback_iff_twin_tower_agreement inv t).trans matching_logic

#print axioms twin_tower_landings
#print axioms twin_tower_window
#print axioms callback_iff_twin_tower_agreement
#print axioms callback_iff_matching_twin_outcomes

end CollatzConjecture.FailedCofactorAlternatePurchase
