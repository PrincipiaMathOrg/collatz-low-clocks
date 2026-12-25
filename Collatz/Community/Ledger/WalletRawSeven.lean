import Collatz.Community.Ledger.WalletRawOwnerShapes
import Collatz.Community.Ledger.WalletReversibleOwnerAudit
namespace CollatzConjecture.WalletRawSeven
open WalletRawOwnerShapes (Line solved)
open WalletReversibleOwner (Row Move)
open AffineMergeChecker (Aff)
private def paths : List (List Move × List Move) := [([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step])]
private def receipt (w : Line) (p : List Move × List Move) : Row :=
  ⟨w.index,⟨w.a,w.s⟩,⟨w.b,w.m⟩,1,p.1,p.2⟩
private theorem check : solved.all (fun w=>paths.any (fun p=>WalletReversibleOwner.check (receipt w p)))=true :=by
  decide +kernel

theorem seven {w : Line} (mem : w∈solved) (u : ℕ) :
    ∃ l r, 0<l ∧ l<w.b+w.m*u ∧ 0<r ∧ r<w.b+w.m*u ∧
    ∀ P : ℕ→Prop,(∀ x,P x ↔ P (shortcutStep x)) →
      (P (w.a+w.s*u) ↔ P l) ∧ (P (9*(w.a+w.s*u)-1) ↔ P r) :=by
  obtain ⟨p,_,good⟩:=List.any_eq_true.mp (List.all_eq_true.mp check w mem)
  simpa only [receipt,Aff.eval,one_mul] using WalletReversibleOwner.representatives good u
#print axioms seven
end CollatzConjecture.WalletRawSeven
