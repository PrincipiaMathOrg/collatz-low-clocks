import Collatz.Community.Ledger.TowerDyadicSkew

namespace CollatzConjecture.TowerDyadicPhysical
open TowerDyadicSkew Function

def index (t : ℕ) := 13+81*t
def unit (t : ℕ) := crest (index t)/81
def parent (t : ℕ) := 144*(16*unit t/144+1)+91

private theorem residues (t : ℕ) : 2^(27+162*t)%243=80 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 27+162*(t+1)=(27+162*t)+162 by omega,pow_add,Nat.mul_mod,ih,
      show 2^162%243=1 by decide +kernel]

theorem location (t : ℕ) :
    81*unit t=crest (index t) ∧ unit t%3=1 ∧
    (∃ k, crest (index t)=1+1024*k) ∧
    parent t%144=91 ∧ 16*unit t ≤ parent t ∧ parent t<32*unit t := by
  have exp : exponent (index t)=27+162*t := by unfold exponent index;omega
  have c : crest (index t)=2^(27+162*t)+1 := by rw [crest,exp]
  have mod:=residues t
  have rank : 81*unit t=crest (index t) ∧ unit t%3=1 := by unfold unit;rw [c];omega
  have ten : 10≤27+162*t := by omega
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le ten
  have min:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 27≤27+162*t by omega)
  have val : (2:ℕ)^27=134217728 := by decide
  rw [val] at min
  refine ⟨rank.1,rank.2,⟨2^k,?_⟩,?_,?_,?_⟩
  · rw [c,e,pow_add];omega
  · unfold parent;omega
  · unfold parent;omega
  · unfold parent;omega

theorem unbounded (K : ℕ) :
    ∃ t, K ≤ index t ∧ parent t%144=91 ∧ 16*unit t ≤ parent t ∧ parent t<32*unit t ∧
      ∀ i j : ℕ, 2<shortcutStep^[i] (81*unit t-1) →
        (shortcutStep^[i] (81*unit t-1)=shortcutStep^[j] (3*(81*unit t)-1) ∨
         shortcutStep^[i] (81*unit t-1)=shortcutStep^[j] (9*(81*unit t)-1)) →
        i+K<j := by
  obtain ⟨form,_,_,bot,lo,hi⟩:=location K
  have t : K ≤ index K := by unfold index;omega
  refine ⟨K,t,bot,lo,hi,?_⟩
  rw [form]
  intro i j above hit
  have h:=both (index K) i j (by unfold index;omega) above hit
  omega

#print axioms location
#print axioms unbounded
end CollatzConjecture.TowerDyadicPhysical
