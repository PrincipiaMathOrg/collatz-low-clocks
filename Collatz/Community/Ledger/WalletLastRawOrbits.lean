import Collatz.Community.Ledger.WalletReversibleOwnerAudit
namespace CollatzConjecture.WalletLastRawOrbits
open WalletReversibleOwner (Move Row)
open AffineMergeChecker (Aff)
def phases : List (ℕ×ℕ) := [(36194,65536),(1073,8192),(28497,32768),(72721,131072),(401,8192),(10658,32768),(942,16384),(7978,8192),(27452,32768)]
private def paths : List (List Move × List Move) := [([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]),
([],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step])]
private def receipt (r : ℕ×ℕ) (p : List Move × List Move) : Row :=
  ⟨4864,⟨33529906+35831808*r.1,35831808*r.2⟩,⟨37721170+40310784*r.1,40310784*r.2⟩,1,p.1,p.2⟩
private theorem check : phases.all (fun r=>decide (r.1<r.2) &&
    paths.any (fun p=>WalletReversibleOwner.check (receipt r p)))=true :=by decide +kernel

theorem nine {u : ℕ} {r : ℕ×ℕ} (mem : r∈phases) (hit : u%r.2=r.1%r.2) :
    ∃ l v, 0<l ∧ l<37721170+40310784*u ∧ 0<v ∧ v<37721170+40310784*u ∧
      ∀ P : ℕ→Prop,(∀ x,P x ↔ P (shortcutStep x)) →
        (P (33529906+35831808*u) ↔ P l) ∧ (P (9*(33529906+35831808*u)-1) ↔ P v) :=by
  obtain ⟨small,paths⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r mem)
  obtain ⟨p,_,good⟩:=List.any_eq_true.mp paths
  have idx : u=r.1+r.2*(u/r.2) :=by
    nth_rw 1 [←Nat.mod_add_div u r.2]
    rw [hit,Nat.mod_eq_of_lt (of_decide_eq_true small)]
  have own : (receipt r p).owner.eval (u/r.2)=33529906+35831808*u :=by
    conv_rhs=>rw [idx]
    dsimp [receipt,Aff.eval];ring
  have term : (receipt r p).terminal.eval (u/r.2)=37721170+40310784*u :=by
    conv_rhs=>rw [idx]
    dsimp [receipt,Aff.eval];ring
  have reps:=WalletReversibleOwner.representatives good (u/r.2)
  rw [own,term] at reps
  simpa only [receipt,one_mul] using reps
#print axioms nine
end CollatzConjecture.WalletLastRawOrbits
