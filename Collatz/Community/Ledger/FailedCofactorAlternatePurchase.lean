import Collatz.Community.Ledger.FailedCofactorRequestTransfer
import Collatz.Community.Ledger.FailedCofactorTableScan
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-!
# Transfer from the actual original sparse parent

The separately checked request table excludes every matching ray except
the first two. Row zero drops at clock 15, so the already certified
row-one source supplies the original-rank alternate comparison.
-/
namespace CollatzConjecture.FailedCofactorAlternatePurchase

open Function
open TriplingOneFamilySparseRequests (RequestRay drops source parent sparse_iff)
open TriplingMersenneSupport (S paperRequests)
open private no_drop_iff from Collatz.Community.Ledger.FailedCofactorRequestTransfer

private def rowZero : RequestRay := ⟨615,576,154,144⟩
private def rowOne : RequestRay := ⟨12799,6912,136522,73728⟩

private theorem target_form (t : ℕ) :
    TriplingProfile214MersennePurchase.parent (82+108*t)=target t := by
  unfold TriplingProfile214MersennePurchase.parent target
  ring

/-- The target's row-zero source drops at clock 15. Its only surviving
possible witness in the native request table is canonical row one. -/
theorem target_live {t : ℕ} (live : S (target t)) :
    drops (targetSource t) (Nat.size (targetSource t)) (targetSource t)=false := by
  change TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (target t)=true at live
  obtain ⟨r,mem,k,_,hp,_,survives⟩ := sparse_iff.mp live
  have native := FailedCofactorTableScan.target_rays mem (by simpa only [target] using hp)
  change r=rowZero ∨ r=rowOne at native
  rcases native with hz|ho
  · subst r
    have yform : source rowZero k=4*target t-1 := by
      simp only [source,parent,rowZero,target] at hp ⊢
      omega
    have tgtp : 0 < target t := by unfold target; omega
    have pair : shortcutStep^[2] (4*target t-1)=9*target t-1 := by
      simpa only [show (2:ℕ)^2=4 by decide,show (3:ℕ)^2=9 by decide] using
        adaptive_odd_shift 2 (target t) tgtp
    have trace : shortcutStep^[15] (source rowZero k)=4184211167+5509980288*t := by
      rw [yform,show (15:ℕ)=13+2 by decide,iterate_add_apply,pair,←target_form]
      rw [TriplingProfile214MersennePurchase.parent_right_orbit]
      ring
    have fuel : 15 ≤ Nat.size (source rowZero k) := by
      have large : (2:ℕ)^14 ≤ source rowZero k := by rw [yform]; unfold target; omega
      have bound := Nat.lt_size.mpr large
      omega
    have fail := (no_drop_iff ..).mp survives 15 fuel (by rw [trace]; omega)
    rw [trace,yform] at fail
    unfold target at fail
    omega
  · subst r
    have hf : source rowOne k=targetSource t := by
      simp only [source,parent,rowOne,target,targetSource] at hp ⊢
      omega
    simpa only [hf] using survives


/-- The checked row-one survival transfers to the earlier native gate. -/
theorem alternate_sparse {t : ℕ} (live : S (target t)) : S (alternate t) :=
  alternate_sparse_of_target_live (target_live live)

/-- The unchanged original sparse Below pays the alternate gate. -/
theorem paid_alternate {P : ℕ→Prop} {t : ℕ} (live : S (target t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (target t)) :
    P (alternate t) ↔ P (9*alternate t-1) :=
  paid_alternate_of_target_live (target_live live) below

#print axioms target_live
#print axioms alternate_sparse
#print axioms paid_alternate

end CollatzConjecture.FailedCofactorAlternatePurchase

namespace CollatzConjecture.FailedCofactorAlternatePurchase

open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q drops)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open PhysicalBinaryRank (Tower)

/-- The two directions refer to the full original paper request table. -/
theorem target_sparse_iff_source_survives (t : ℕ) :
    S (target t) ↔ drops (targetSource t) (Nat.size (targetSource t)) (targetSource t) = false :=
  ⟨target_live,target_sparse_of_live⟩

/-- On the whole actual sparse progression, the distinct affordable purchase
reduces the callback exactly to the two terminals. -/
theorem failed_progression_export {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (live : S (target t)) (below : TriplingAgreementBelowWith V P (target t)) :
    S (alternate t) ∧ alternate t < target t ∧ Q P (alternate t) ∧
      (Q P (target t) ↔ (P (terminal t) ↔ P (16*terminal t-1))) ∧
      (terminalPaid t → Q P (target t)) := by
  have src := target_live live
  exact ⟨alternate_sparse_of_target_live src,alternate_price t,paid_alternate_of_target_live src below,
    callback_iff_terminal_of_source inv src below, callback_of_paid_of_source inv src below⟩

/-- Restricting to the actual fourth residual, exactly one comparison of
the two tower outcomes remains after removing paid terminal pairs. -/
theorem residual_progression_iff_twin_test {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t, S (target t) → Residual4 (target t) → TriplingAgreementBelowWith V P (target t) →
      Q P (target t)) ↔
    (∀ t, S (target t) → Residual4 (target t) → TriplingAgreementBelowWith V P (target t) →
      ¬terminalPaid t → (Tower P 8 (twinCofactor t) ↔ Tower P 10 (twinCofactor t))) := by
  constructor
  · intro full t hs hr hb _
    exact (callback_iff_twin_tower_agreement inv t).mp (full t hs hr hb)
  · intro rest t hs hr hb
    by_cases hit : terminalPaid t
    · exact callback_of_paid_of_source inv (target_live hs) hb hit
    · exact (callback_iff_twin_tower_agreement inv t).mpr (rest t hs hr hb hit)

#print axioms target_sparse_iff_source_survives
#print axioms failed_progression_export
#print axioms residual_progression_iff_twin_test

end CollatzConjecture.FailedCofactorAlternatePurchase
