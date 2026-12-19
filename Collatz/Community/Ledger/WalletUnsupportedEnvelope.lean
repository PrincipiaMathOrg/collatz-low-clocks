import Collatz.Community.Ledger.WalletUnsupportedTerminalRank
import Collatz.Community.Ledger.WalletOwnerSearchWindow
import Collatz.Community.Ledger.WalletLeastCommonTariff
import Collatz.Community.Ledger.TriplingReceiverUnionGraph
namespace CollatzConjecture.WalletUnsupportedEnvelope
open WalletUnsupportedTerminalRank (Supported mark)
open WalletOwnerSearchWindow (Eligible)
open Row314CommonRank (parent)
open Row314CostedPointed (oldWeight)
open Row314TariffBottom (Protected)
open Row314SmallerTransfers (Meets)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

theorem free {b : ℕ} {W : ℕ → ℕ} (m : Meets b (9*b-1)) : Supported W b :=
  fun _ inv _=>meet_labels inv m

theorem at_minimum {W : ℕ → ℕ} {b : ℕ} (floor : ∀ c,0<c → W b≤W c) :
    Supported W b ↔ Meets b (9*b-1) :=by
  refine ⟨?_,free⟩
  intro supported
  let C (x : ℕ) := Relation.EqvGen (fun a d=>d=shortcutStep a) b x
  have inv (x : ℕ) : C x ↔ C (shortcutStep x) :=by
    have move : Relation.EqvGen (fun a d=>d=shortcutStep a) x (shortcutStep x) := .rel _ _ rfl
    exact ⟨fun p=>.trans _ _ _ p move,fun p=>.trans _ _ _ p (.symm _ _ move)⟩
  have join : C (9*b-1) := (supported C inv (fun c cp _ lt=>False.elim ((floor c cp).not_gt lt))).mp (.refl _)
  exact (TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep _ _).mp join

theorem necessary {s c : ℕ} {f : ℕ → ℕ} {F Keep Extra : ℕ → Prop} (hit : mark s f F Keep Extra c) :
    ∃ h,Eligible c h ∧ ¬Meets (parent h) (9*parent h-1) :=by
  obtain ⟨one,h,g,res,branch,site,_⟩:=hit
  exact ⟨h,⟨one,g,branch,res.1.2.1,res.1.2.2.1,site⟩,fun m=>res.2 (free m)⟩

theorem witness {s M c h : ℕ} (room : M≤82*s) (eligible : Eligible c h)
    (apart : ¬Meets (parent h) (9*parent h-1)) (div : parent h∣M) :
    mark s (WalletLeastCommonTariff.fee s M) (fun _=>True) (fun _=>True) (fun _=>False) c :=by
  obtain ⟨one,g,r,skip,six,site⟩:=eligible
  have lp : 0<ThreeRow224Closed.scale :=by decide
  let W:=oldWeight s (WalletLeastCommonTariff.fee s M)
  have floor (y : ℕ) (yp : 0<y) : W (parent h)≤W y :=by
    change Row314TariffBottom.weight _ _ _ (parent h) ≤ _
    rw [WalletLeastCommonTariff.at_owner _ g r skip div]
    exact WalletLeastCommonTariff.minimum room lp yp
  have unsupported : ¬Supported W (parent h) :=fun yes=>apart ((at_minimum floor).mp yes)
  have unpaid : ¬Row314CommonRank.Paid W h :=fun yes=>unsupported (fun _ inv below=>Row314CommonRank.pay inv yes below)
  exact ⟨one,h,g,⟨⟨Or.inr ⟨r,True.intro⟩,skip,six,unpaid,by simp⟩,unsupported⟩,
    r,site,floor c (by have :=one.1;omega)⟩

theorem exact (c : ℕ) :
    (∃ s f,Protected s f ∧ (∀ b,0<f b) ∧ mark s f (fun _=>True) (fun _=>True) (fun _=>False) c) ↔
      ∃ h,Eligible c h ∧ ¬Meets (parent h) (9*parent h-1) :=by
  constructor
  · rintro ⟨_,_,_,_,hit⟩;exact necessary hit
  · rintro ⟨h,eligible,apart⟩
    have mp : 0<parent h :=by unfold parent;omega
    have room : parent h≤82*parent h :=by omega
    exact ⟨_,_,WalletLeastCommonTariff.tariff mp room,WalletLeastCommonTariff.positive mp room,
      witness room eligible apart (dvd_refl _)⟩

theorem counterexample {s c : ℕ} {f : ℕ → ℕ} {F Keep Extra : ℕ → Prop} (hit : mark s f F Keep Extra c) :
    ∃ h,Eligible c h ∧ (¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1)) :=by
  classical
  obtain ⟨h,e,apart⟩:=necessary hit
  refine ⟨h,e,?_⟩
  by_contra! both
  obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut _).mp both.1
  obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut _).mp both.2
  exact apart ⟨i,j,lo.trans hi.symm⟩
#print axioms at_minimum
#print axioms necessary
#print axioms exact
#print axioms counterexample
end CollatzConjecture.WalletUnsupportedEnvelope
