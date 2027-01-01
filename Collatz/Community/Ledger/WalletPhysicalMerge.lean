import Collatz.Community.Ledger.WalletMergeTable
import Collatz.Community.Ledger.WalletRayFortyTwoForms
namespace CollatzConjecture.WalletPhysicalMerge
open WalletMergeClasses (atDepth bounded propagate)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
def Raw (B : ℕ→ℕ) (d s m : ℕ) := ∃ K H,∀ x,K ≤ x → ∃ j ≤ H,
    shortcutStep^[j] (B (s+2^d*m*x))=shortcutStep^[j] (9*B (s+2^d*m*x)-1)
def Chart (B : ℕ→ℕ) (c u a v b : ℕ) :=∀ t,shortcutStep^[c] (B t)=u+a*t ∧ shortcutStep^[c] (9*B t-1)=v+b*t
theorem raw_iff {B c u a v b} (chart : Chart B c u a v b) (d s m : ℕ) : Raw B d s m ↔ bounded u a v b d s m:=by
  constructor
  · rintro ⟨K,H,run⟩;refine ⟨K,H,?_⟩;intro x le
    obtain ⟨j,lim,eq⟩:=run x le
    have win:=propagate (lim.trans (Nat.le_add_right H c)) eq
    rw [Function.iterate_add_apply (m:=H) (n:=c),Function.iterate_add_apply (m:=H) (n:=c),(chart _).1,(chart _).2] at win
    exact ⟨H,le_rfl,win⟩
  · rintro ⟨K,H,run⟩;refine ⟨K,H+c,?_⟩;intro x le
    obtain ⟨j,lim,eq⟩:=run x le
    refine ⟨j+c,Nat.add_le_add_right lim c,?_⟩
    rw [Function.iterate_add_apply (m:=j) (n:=c),Function.iterate_add_apply (m:=j) (n:=c),(chart _).1,(chart _).2];exact eq
theorem whole_chart : Chart WalletWholeH1.b 6 107 729 935 6561 := fun q=>baseSix q
theorem ray_chart : Chart WalletRayFortyTwoForms.B 30 40125677255 31381059609 120377031761 94143178827 :=by
  intro R
  obtain ⟨l,h⟩:=WalletRayFortyTwoForms.raw R
  exact ⟨l,h.trans (by dsimp only [WalletRayFortyTwoForms.n];omega)⟩
theorem whole {m : ℕ} (odd : Odd m) (q : ℕ) : Raw WalletWholeH1.b 10 q m ↔ q%1024=35 ∨ q%1024=89 :=
  (raw_iff whole_chart ..).trans ((WalletMergeClasses.exact (by decide) (by decide) odd).trans (WalletMergeTable.whole_ten q))
theorem ray {m : ℕ} (odd : Odd m) (R : ℕ) : Raw WalletRayFortyTwoForms.B 6 R m ↔ R%64=13 :=
  (raw_iff ray_chart ..).trans ((WalletMergeClasses.exact (by decide) (by decide) odd).trans (WalletMergeTable.ray_six R))
theorem whole_before {d m : ℕ} (odd : Odd m) (early : d ≤ 9) (q : ℕ) : ¬Raw WalletWholeH1.b d q m :=
  fun win=>WalletMergeTable.obstruct (by decide) (by decide) odd early (WalletMergeTable.whole_nine q) ((raw_iff whole_chart ..).mp win)
theorem ray_before {d m : ℕ} (odd : Odd m) (early : d ≤ 5) (R : ℕ) : ¬Raw WalletRayFortyTwoForms.B d R m :=
  fun win=>WalletMergeTable.obstruct (by decide) (by decide) odd early (WalletMergeTable.ray_five R) ((raw_iff ray_chart ..).mp win)
theorem contact {B c u a v b d s} (chart : Chart B c u a v b) (ok : atDepth u a v b d s) :
    shortcutStep^[d+c] (B s)=shortcutStep^[d+c] (9*B s-1) :=by
  rw [Function.iterate_add_apply (m:=d) (n:=c),Function.iterate_add_apply (m:=d) (n:=c),(chart _).1,(chart _).2];exact ok.1
#print axioms whole_before
#print axioms ray
end CollatzConjecture.WalletPhysicalMerge
