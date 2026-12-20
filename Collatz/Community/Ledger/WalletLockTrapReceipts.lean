import Collatz.Community.Ledger.WalletReversibleOwnerAudit
namespace CollatzConjecture.WalletLockTrapReceipts
open AffineMergeChecker (Aff)
open WalletReversibleOwner (Move Row)
structure Chart where
  o : Aff
  g : Aff
  phases : List (ℕ×ℕ)
def c398 : Chart := ⟨⟨4123017010,5159780352⟩,⟨916226002,1146617856⟩,[(1872,16384),(473,8192),(140,256),(11943,16384),(1160,8192),(38446216,134217728),(5350536,16777216)]⟩
def c4273 : Chart := ⟨⟨357580594,573308928⟩,⟨376710418,603979776⟩,[(4516,16384),(117,8192),(192,256),(13235,16384),(6300,8192),(985892,1179648),(19585180,134217728),(6936732,16777216)]⟩
def charts : List Chart := [c398,c4273]
private def paths : List (List Move) := [[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]]
private def receipt (e : Chart) (r : ℕ×ℕ) (p : List Move) : Row :=
  ⟨0,e.o.at_ r.1 r.2,e.g.at_ r.1 r.2,1,List.replicate 7 .step,p⟩
private theorem checked : charts.all (fun e=>e.phases.all (fun r=>
    decide (r.1<r.2) && paths.any (fun p=>WalletReversibleOwner.check (receipt e r p))))=true :=by decide +kernel

theorem pay {e : Chart} (mem : e∈charts) {r : ℕ×ℕ} (phase : r∈e.phases)
    (t : ℕ) (hit : t%r.2=r.1%r.2) :
    ∃ l u,0<l ∧ l<e.g.eval t ∧ 0<u ∧ u<e.g.eval t ∧
      ∀ P : ℕ→Prop,(∀ x,P x ↔ P (shortcutStep x)) →
      (P (e.o.eval t) ↔ P l) ∧ (P (9*e.o.eval t-1) ↔ P u) :=by
  obtain ⟨less,hitp⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked e mem) r phase)
  obtain ⟨p,_,good⟩:=List.any_eq_true.mp hitp
  have idx : t=r.1+r.2*(t/r.2) :=by
    nth_rw 1 [←Nat.mod_add_div t r.2];rw [hit,Nat.mod_eq_of_lt (of_decide_eq_true less)]
  simpa only [receipt,Aff.eval_at,←idx,one_mul] using WalletReversibleOwner.representatives good (t/r.2)
#print axioms pay
end CollatzConjecture.WalletLockTrapReceipts
