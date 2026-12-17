import Collatz.Community.Ledger.WalletGraphClockDemand
namespace CollatzConjecture.WalletGraphPhysicalClocks
open RayComponentCore WalletGraphClockDemand
open NativeUpperPathAPI (Form value upper)
local notation "T" => shortcutStep

def span (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if s%2=0 then span (s/2) n+1 else 0

private theorem odd_scale (a s n : ℕ) : span ((2*a+1)*s) n=span s n :=by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    by_cases e : s%2=0
    · have se : s=2*(s/2) :=by omega
      have even : ((2*a+1)*s)%2=0 :=by rw [se];simp [Nat.mul_left_comm]
      have half : (2*a+1)*s/2=(2*a+1)*(s/2) :=by
        calc (2*a+1)*s/2=(2*a+1)*(2*(s/2))/2 :=congrArg (fun y=>(2*a+1)*y/2) se
             _ = _ :=by rw [Nat.mul_left_comm (2*a+1) 2];omega
      simp only [span,e,even,ite_true,half,ih]
    · have odd : ((2*a+1)*s)%2 ≠ 0 :=by simp [Nat.mul_mod,Nat.add_mod,show s%2=1 by omega]
      simp [span,e,odd]

private theorem eval_advance (a : Label) (t : ℕ) (even : a.2%2=0) :
    evalAt (advance a) t=T (evalAt a t) :=by
  rw [advance,ite_eq_left even]
  have scale : a.2*t=2*(a.2/2*t) :=by
    rw [←Nat.mul_assoc,show 2*(a.2/2)=a.2 by omega]
  unfold shortcutStep evalAt
  simp only [Nat.even_iff]
  rw [scale]
  split <;> split <;> simp only [Nat.mul_assoc] <;> omega

theorem norm_eval (a : Label) (n z : ℕ) :
    evalAt (norm a n) z = T^[span a.2 n] (evalAt a z) :=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>
    change evalAt (norm (advance a) n) z=_
    rw [ih]
    by_cases even : a.2%2=0
    · have sf : span (advance a).2 n=span (a.2/2) n :=by
        rw [advance,ite_eq_left even]
        split
        · rfl
        · exact odd_scale 1 _ _
      rw [sf,eval_advance a z even,span,ite_eq_left even,Function.iterate_succ_apply]
    · have noop : advance a=a :=by simp [advance,even]
      have st : ∀ k,span a.2 k=0 :=by intro k;cases k <;> simp [span,even]
      simp only [noop,st]

def clock (f : Form) :=span f.s f.e
def Seen (x m : ℕ) := T^[m] x=T^[m] (9*x-1)

theorem link_clock (f : Form) (pos : 0<f.a) (m z : ℕ) :
    At m z (link f) ↔ Seen (value f z) (m+clock f) :=by
  have high : clock (upper f)=clock f :=odd_scale 4 _ _
  unfold At Seen
  simp only [link,vertex,norm_eval]
  change (T^[m] (T^[clock f] (value f z))=T^[m] (T^[clock (upper f)] (value (upper f) z))) ↔ _
  rw [high,NativeUpperPathAPI.upper_value pos]
  simp only [Function.iterate_add_apply]

theorem physical {forms : List Form} {b : Form} (bp : 0<b.a) (fp : ∀ f∈forms,0<f.a)
    {fuel m z : ℕ} (ok : verify fuel (link b) (forms.map link)=true) (bound : fuel ≤ m)
    (fund : ∀ f∈forms,Seen (value f z) (m+clock f)) : Seen (value b z) (m+clock b) :=by
  apply (link_clock b bp m z).mp
  apply necessity ok bound
  intro e he
  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
  exact (link_clock f (fp f hf) m z).mpr (fund f hf)

private theorem seen_later {x n : ℕ} (h : Seen x n) (k : ℕ) : Seen x (k+n) :=by
  unfold Seen at *
  simp only [Function.iterate_add_apply,h]

theorem persistent_donor {forms : List Form} {b : Form} (bp : 0<b.a) (fp : ∀ f∈forms,0<f.a)
    {fuel z : ℕ} (ok : verify fuel (link b) (forms.map link)=true)
    (root : ∀ n,¬Seen (value b z) n) : ∃ f∈forms,∀ n,¬Seen (value f z) n :=by
  by_contra! paid
  have common : ∃ n,∀ f∈forms,Seen (value f z) n :=by
    clear ok fp
    induction forms with
    | nil=>exact ⟨0,by simp⟩
    | cons f fs ih=>
      obtain ⟨i,hi⟩:=paid f (by simp)
      obtain ⟨j,hj⟩:=ih (fun f hf=>paid f (by simp [hf]))
      refine ⟨j+i,?_⟩
      intro g mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact seen_later hi j
      · simpa [Nat.add_comm] using seen_later (hj g mem) i
  obtain ⟨n,hn⟩:=common
  apply root ((fuel+n)+clock b)
  apply physical bp fp ok (by omega)
  intro f hf
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seen_later (hn f hf) (fuel+clock f)

#print axioms physical
#print axioms persistent_donor
end CollatzConjecture.WalletGraphPhysicalClocks
