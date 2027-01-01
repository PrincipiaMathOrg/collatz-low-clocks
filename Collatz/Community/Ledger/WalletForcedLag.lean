import Collatz.Community.Ledger.WalletUnequalClocks
import Collatz.Community.Ledger.WalletSixAligned
namespace CollatzConjecture.WalletForcedLag
open WalletPairedWords (Arm val)
open WalletUnequalClocks (Contact)
open Lower16DutyEndpoints (b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletSixAligned (source top mid tail)
def MeetsAt (f g : ℕ→ℕ) (i j t : ℕ) :=shortcutStep^[i] (f t)=shortcutStep^[j] (g t)
private theorem forward (x i a b : ℕ) : shortcutStep^[a+b] (shortcutStep^[i] x)=shortcutStep^[i+b] (shortcutStep^[a] x):=by
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,show a+b+i=i+b+a by omega]
theorem off_phase {f g : ℕ→ℕ} {a b i j : ℕ} (p q : Arm)
    (left : ∀ t,shortcutStep^[a] (f t)=val p t) (right : ∀ t,shortcutStep^[b] (g t)=val q t)
    (wrong : i+b≠j+a) : Set.Finite {t|MeetsAt f g i j t}:=by
  apply (WalletUnequalClocks.finite (p:=p) (q:=q) wrong).subset
  intro t hit
  have dyn:=congrArg (shortcutStep^[a+b]) (show shortcutStep^[i] (f t)=shortcutStep^[j] (g t) from hit)
  have l:= (forward (f t) i a b).trans (congrArg (shortcutStep^[i+b]) (left t))
  have r : shortcutStep^[a+b] (shortcutStep^[j] (g t))=shortcutStep^[j+a] (val q t):=by
    rw [show a+b=b+a by omega]
    exact (forward (g t) j b a).trans (congrArg (shortcutStep^[j+a]) (right t))
  exact l.symm.trans (dyn.trans r)
def raw (a : Fin 6) (t : ℕ) :=([b t,9*b t-1,donor t,9*donor t-1,other t,9*other t-1]:List ℕ)[a.val]'(by simpa using a.isLt)
def normal (a : Fin 6) : Arm:=([source,top,top,mid,mid,tail]:List Arm)[a.val]'(by simpa using a.isLt)
def offset (a : Fin 6) :=([50,50,69,69,66,66]:List ℕ)[a.val]'(by simpa using a.isLt)
theorem interface (a : Fin 6) (t : ℕ) : shortcutStep^[offset a] (raw a t)=val (normal a) t:=by
  obtain ⟨l,h,dl,dh,fl,fh⟩:=WalletSixAligned.shape t
  fin_cases a
  · exact l
  · exact h
  · exact dl
  · exact dh
  · exact fl
  · exact fh
theorem six (a b : Fin 6) (i j : ℕ) (wrong : i+offset b≠j+offset a) :
    Set.Finite {t|MeetsAt (raw a) (raw b) i j t}:=
  off_phase _ _ (interface a) (interface b) wrong
#print axioms six
end CollatzConjecture.WalletForcedLag
