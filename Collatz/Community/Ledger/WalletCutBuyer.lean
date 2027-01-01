import Collatz.Community.Ledger.WalletPersistentCut
import Collatz.Community.Ledger.RayComponentReduction
namespace CollatzConjecture.WalletCutBuyer
open WalletPersistentCut
open RayComponentCore (Label Edge child evalAt)
open NativeUpperPathAPI (Form value Q)
variable {V : Type}

def step (bit : Bool) (state : V→Label) (u : V) :=child bit.toNat (state u)
abbrev Family (a b : V) (paid : V→V→Prop) (s : V→Label) :=
  ∀ (bits : ℕ→Bool) (cut : V→Prop),cut a → ¬cut b →
    (∀ i j,paid i j → (cut i ↔ cut j)) →
    ∃ n i j,cut i ∧ ¬cut j ∧ atClock step s bits n i=atClock step s bits n j

theorem criterion (a b : V) (paid : V→V→Prop) (s : V→Label) :
    (∃ n,All step (Joined paid id a b) n s) ↔ Family a b paid s :=
  WalletPersistentCut.criterion step id (fun bit _ _ _ e=>congrArg (child bit.toNat) e) paid a b s

theorem semantics (s : V→Label) (a b : V) (paid : V→V→Prop) (h : Family a b paid s)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (fund : ∀ i j,paid i j → (P (evalAt (s i) t) ↔ P (evalAt (s j) t))) :
    P (evalAt (s a) t) ↔ P (evalAt (s b) t) :=by
  obtain ⟨n,closed⟩:=(criterion a b paid s).mpr h
  clear h
  induction n generalizing s t with
  | zero=>
    change Path paid (fun i j=>s i=s j) a b at closed
    induction closed with
    | rel i j e=>
      rcases e with tag|eq
      · exact fund _ _ tag
      · rw [eq]
    | refl i=>rfl
    | symm i j _ ih=>exact ih.symm
    | trans i j k _ _ ih jh=>exact ih.trans jh
  | succ n ih=>
    let bit:=decide (t%2=1)
    have eq : bit.toNat+2*(t/2)=t :=by
      dsimp [bit];by_cases x:t%2=1 <;> simp [x,Bool.toNat] <;> omega
    have pull (i : V) : P (evalAt (s i) t) ↔ P (evalAt (step bit s i) (t/2)) :=by
      simpa only [step,eq] using (RayComponentCore.child_sound inv (s i) bit.toNat (t/2))
    exact (pull a).trans ((ih _ (t/2) (fun i j e=>(pull i).symm.trans ((fund _ _ e).trans (pull j))) (closed bit)).trans (pull b).symm)

def Edges (es : List Edge) (x y : Label) :=(x,y)∈es

theorem original_comparisons (b : Form) (H : List Form) (positive : 0<b.a)
    (hp : ∀ f∈H,0<f.a)
    (h : Family (RayComponentCore.link b).1 (RayComponentCore.link b).2
      (Edges (H.map RayComponentCore.link)) id)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ)
    (fund : ∀ f∈H,Q P (value f t)) : Q P (value b t) :=by
  apply (RayComponentCore.link_iff inv positive t).mpr
  apply semantics id _ _ _ h inv t
  intro i j mem
  obtain ⟨f,hf,eq⟩:=List.mem_map.mp mem
  have good:=(RayComponentCore.link_iff inv (hp f hf) t).mp (fund f hf)
  rw [eq] at good
  exact good
#print axioms criterion
#print axioms semantics
#print axioms original_comparisons
end CollatzConjecture.WalletCutBuyer
