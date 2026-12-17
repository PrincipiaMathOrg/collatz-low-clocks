import Collatz.Community.Ledger.WalletIndependentMeet
import Collatz.Community.Ledger.WalletPhysicalMerge
namespace CollatzConjecture.WalletActualIndependent
open WalletPairedWords (Arm val)
open WalletIndependentMeet (Async)
open WalletPhysicalMerge (Raw Chart)
def RawAsync (B : ℕ→ℕ) (d s m : ℕ) :=∃ K H,∀ n,K ≤ n →
    ∃ i ≤ H,∃ j ≤ H,let t:=s+2^d*m*n
      shortcutStep^[i] (B t)=shortcutStep^[j] (9*B t-1)
theorem normalize {B c} (p q : Arm) (chart : Chart B c p.base p.slope q.base q.slope) (d s m : ℕ) :
    RawAsync B d s m ↔ Async p q d s m :=by
  constructor
  · rintro ⟨K,H,run⟩;refine ⟨K,H,?_⟩;intro n high
    obtain ⟨i,il,j,jl,h⟩:=run n high
    refine ⟨i,il,j,jl,?_⟩
    let x:=s+2^d*m*n
    have moved :=congrArg (shortcutStep^[c]) h
    have switch (a z : ℕ) : shortcutStep^[c] (shortcutStep^[a] z)=shortcutStep^[a] (shortcutStep^[c] z):=by
      rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm c a]
    rw [switch,switch,(chart x).1,(chart x).2] at moved;exact moved
  · rintro ⟨K,H,run⟩;refine ⟨K,H+c,?_⟩;intro n high
    obtain ⟨i,il,j,jl,meet⟩:=run n high
    refine ⟨i+c,Nat.add_le_add_right il c,j+c,Nat.add_le_add_right jl c,?_⟩;dsimp only
    rw [Function.iterate_add_apply,Function.iterate_add_apply,(chart _).1,(chart _).2];exact meet
theorem equiv {B c} (p q : Arm) (chart : Chart B c p.base p.slope q.base q.slope) (d s m : ℕ) (mo : Odd m) :
    RawAsync B d s m ↔ Raw B d s m:=
  (normalize p q chart ..).trans ((WalletIndependentMeet.synch mo).trans (WalletPhysicalMerge.raw_iff chart ..).symm)
private def wl : Arm:=⟨107,729,by decide⟩
private def wh : Arm:=⟨935,6561,by decide⟩
private def rl : Arm:=⟨40125677255,31381059609,by decide +kernel⟩
private def rh : Arm:=⟨120377031761,94143178827,by decide +kernel⟩
theorem whole {m : ℕ} (odd : Odd m) (q : ℕ) :
    RawAsync WalletWholeH1.b 10 q m ↔ q%1024=35 ∨ q%1024=89:=
  (equiv wl wh WalletPhysicalMerge.whole_chart _ _ _ odd).trans (WalletPhysicalMerge.whole odd q)
theorem ray {m : ℕ} (odd : Odd m) (R : ℕ) : RawAsync WalletRayFortyTwoForms.B 6 R m ↔ R%64=13:=
  (equiv rl rh WalletPhysicalMerge.ray_chart _ _ _ odd).trans (WalletPhysicalMerge.ray odd R)
theorem whole_before {m d : ℕ} (odd : Odd m) (early : d ≤ 9) (q : ℕ) : ¬RawAsync WalletWholeH1.b d q m:=
  fun h=>WalletPhysicalMerge.whole_before odd early _ ((equiv wl wh WalletPhysicalMerge.whole_chart _ _ _ odd).mp h)
theorem ray_before {m d : ℕ} (odd : Odd m) (early : d ≤ 5) (R : ℕ) : ¬RawAsync WalletRayFortyTwoForms.B d R m:=
  fun h=>WalletPhysicalMerge.ray_before odd early _ ((equiv rl rh WalletPhysicalMerge.ray_chart _ _ _ odd).mp h)
#print axioms ray_before
#print axioms whole
end CollatzConjecture.WalletActualIndependent
