import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.WalletUnsupportedTerminalRank
open Row314CommonRank (Guard parent Below Paid)
open Row314CostedPointed (oldWeight terminal cap K)
open Row314OwnTwoLift (OwnOne subsetWeight)
open Row314CostlyTerminalLift (Costly Callback)
open Row314TariffBottom (Protected Purchases)
open ThreeRow224Closed (scale)
open ThreeLowPairRank (Q)
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def Supported (W : ℕ → ℕ) (b : ℕ) : Prop := ∀ P : ℕ → Prop,
  (∀ n,P n ↔ P (shortcutStep n)) → Below W P b → Q P b
def residual (s : ℕ) (f : ℕ → ℕ) (F Keep Extra : ℕ → Prop) (h : ℕ) : Prop :=
  Row314CostedPointed.Residual s f F Keep Extra h ∧ ¬Supported (oldWeight s f) (parent h)
noncomputable abbrev mark (s : ℕ) (f : ℕ → ℕ) (F Keep Extra : ℕ → Prop) :=
  Costly (oldWeight s f) (residual s f F Keep Extra) terminal
noncomputable local instance (s : ℕ) (f : ℕ → ℕ) (F Keep Extra : ℕ → Prop) :
    DecidablePred (mark s f F Keep Extra) := fun c=>Classical.propDecidable _
noncomputable abbrev weight (s : ℕ) (f : ℕ → ℕ) (F Keep Extra : ℕ → Prop) :=
  subsetWeight (mark s f F Keep Extra) scale f (Row314TariffBottom.ceiling s) K

def Remaining (s : ℕ) (f : ℕ → ℕ) (F Keep Extra P : ℕ → Prop) : Prop :=
  ∀ h,Guard h → Callback (residual s f F Keep Extra) (mark s f F Keep Extra) h →
    ¬Paid (weight s f F Keep Extra) h → Below (weight s f F Keep Extra) P (parent h) → Q P (parent h)

theorem criterion {s : ℕ} {f : ℕ → ℕ} {F Keep Extra P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (tariff : Protected s f) (pos : ∀ b,0<f b)
    (pay : Purchases (oldWeight s f) F Keep Extra P) :
    (∀ n,0<n → n%9=1 → Q P n) ↔ Remaining s f F Keep Extra P :=by
  classical
  have prior (h : ℕ) (guard : Guard h) (outside : ¬residual s f F Keep Extra h)
      (buy : Below (oldWeight s f) P (parent h)) : Q P (parent h) :=by
    by_cases settled : Supported (oldWeight s f) (parent h)
    · exact settled P inv buy
    · exact oldPaid inv tariff pay guard (fun hi=>outside ⟨hi,settled⟩) buy
  have bridge := Row314CostlyTerminalLift.criterion
    (remaining:=residual s f F Keep Extra) (terminal:=terminal)
    (L:=scale) (fee:=f) (C:=Row314TariffBottom.ceiling s) (D:=cap) (K:=K)
    inv (by decide +kernel) (Nat.lt_of_lt_of_le (pos 0) (tariff.bounded 0))
    (Nat.lt_succ_self cap) tariff.bounded (fun h _=>pos (parent h))
    (ThreeRow224Closed.row224 inv) prior
    (fun _ g r=>Row314CostedPointed.classify g r.1) (fun _ _ _ branch buy=>five inv branch buy)
  constructor
  · intro all h guard active _ below
    exact bridge.mp all h guard active below
  · intro callbacks
    apply bridge.mpr
    intro h guard active below
    by_cases paid : Paid (weight s f F Keep Extra) h
    · exact Row314CommonRank.pay inv paid below
    · exact callbacks h guard active paid below

theorem open_steps {s : ℕ} {f : ℕ → ℕ} {F Keep Extra : ℕ → Prop}
    (tariff : Protected s f) (pos : ∀ b,0<f b)
    (pay : Purchases (oldWeight s f) F Keep Extra ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining s f F Keep Extra ReachesOne :=by
  apply Iff.trans (show (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n : ℕ,0<n → ReachesOne n from
    ⟨fun b=>collatz_of_open_steps b.1 b.2,open_steps_of_collatz⟩)
  apply Iff.trans ?_ (criterion invariant tariff pos pay)
  exact ⟨fun all b bp _=>⟨fun _=>all (9*b-1) (by omega),fun _=>all b bp⟩,
    fun all=>EvenCoverCert.collatz_iff_low0.mpr (fun k=>all (10+288*k) (by omega) (by omega))⟩

theorem contained {s : ℕ} {f : ℕ → ℕ} {F Keep Extra : ℕ → Prop} {c : ℕ}
    (hit : mark s f F Keep Extra c) : Row314CostedPointed.Discounted s f F Keep Extra c :=by
  obtain ⟨one,h,g,res,branch,site,bill⟩:=hit
  exact ⟨one,h,g,res.1,branch,site,bill⟩

#print axioms criterion
#print axioms open_steps
#print axioms contained
end CollatzConjecture.WalletUnsupportedTerminalRank
