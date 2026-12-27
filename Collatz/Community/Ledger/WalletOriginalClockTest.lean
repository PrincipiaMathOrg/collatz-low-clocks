import Collatz.Community.Ledger.WalletPurePointwise
import Collatz.Community.Ledger.WalletRayFortyTwoForms
namespace CollatzConjecture.WalletOriginalClockTest
open WalletPairedWords (Arm)
open WalletPointwiseClocks (Tag)
open private baseSix from Collatz.Community.Ledger.WalletWholeH1
def wholeL : Arm:=⟨107,729,by decide⟩
def wholeU : Arm:=⟨935,6561,by decide⟩
def rayL : Arm:=⟨40125677255,31381059609,by decide⟩
def rayU : Arm:=⟨120377031761,94143178827,by decide⟩
def Hits (f : ℕ→ℕ) (H D t : ℕ) := ∃ i≤H,∃ j≤H,i ≤ j+D ∧ j ≤ i+D ∧ shortcutStep^[i] (f t)=shortcutStep^[j] (9*f t-1)
theorem whole {h D t : ℕ} (big : 2^((h+6)+D) ≤ t) :
    Hits WalletWholeH1.b (h+6) D t ↔ Tag wholeL wholeU h t :=by
  have rel : WalletPureClockBarrier.Related wholeL wholeU :=⟨729,0,2,by decide,by decide,by decide⟩
  apply WalletPurePointwise.chart (p:=wholeL) (q:=wholeU) (K:=1) (fun n=>(baseSix n).1) (fun n=>(baseSix n).2) rel (by decide) (by decide) (by decide)
  simpa using big
theorem ray {h D t : ℕ} (big : 2*2^((h+30)+D) ≤ t) :
    Hits WalletRayFortyTwoForms.B (h+30) D t ↔ Tag rayL rayU h t :=by
  have rel : WalletPureClockBarrier.Related rayL rayU :=⟨31381059609,0,1,by decide,by decide,by decide⟩
  have upper (n : ℕ) : shortcutStep^[30] (9*WalletRayFortyTwoForms.B n-1)=WalletPairedWords.val rayU n :=by
    rw [(WalletRayFortyTwoForms.raw n).2];dsimp [WalletRayFortyTwoForms.n,WalletPairedWords.val,rayU];omega
  exact WalletPurePointwise.chart (p:=rayL) (q:=rayU) (K:=2) (fun n=>(WalletRayFortyTwoForms.raw n).1) upper rel (by decide) (by decide) (by decide) big
#print axioms whole
#print axioms ray
end CollatzConjecture.WalletOriginalClockTest
