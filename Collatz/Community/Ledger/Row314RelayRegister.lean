import Collatz.Community.Ledger.Row314RelayChain
import Collatz.Community.Ledger.Row314RelayLow
import Collatz.Community.Ledger.Row314RelayPins

/-!
A list of signed progressions with distinct residues.
A certificate supplies the list length, disjointness, and the directed
budget at the actual buyer of each retained position.
-/
namespace CollatzConjecture.Row314RelayRegister
open Row314CriticalTransfer (Inv)
open Row314RelayArrows (Active Below Arrow)
open Row314RelayLattice (F AtE)
open Row314RelayBeam (One price)
open Row314RelayChain (Cell Pay)
open Row314RelayPins (Given Enough paidAt Earlier Remaining)
open ThreeHeightSixGateCertificates (Form value)

set_option maxRecDepth 42000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M t v u : ℕ} {s r : Bool} {cs : List Cell} {c d : Cell}

def tag (M : ℕ) (c : Cell) := c.1.constant%M
def good (M : ℕ) (c : Cell) : Bool :=
  decide (c.1.constant%4≠0 ∧ c.1.slope%4=0 ∧ c.1.slope%M=0 ∧ 0< c.1.slope)

def Separate (M : ℕ) (cs : List Cell) :=
  cs.all (good M)=true ∧ (cs.map (tag M)).Nodup

instance (M : ℕ) (cs : List Cell) : Decidable (Separate M cs) := by
  unfold Separate
  infer_instance

def Row (cs : List Cell) (u : ℕ) (s : Bool) :=
  ∃ c ∈ cs, ∃ t, u=value c.1 t ∧ s=c.2

theorem law : Given (Row cs) P ↔ Pay P cs := by
  constructor
  · intro h c m t
    exact h _ _ ⟨c,m,t,rfl,rfl⟩
  rintro h u s ⟨c,m,t,rfl,rfl⟩
  exact h c m t

theorem distinct (a : (cs.map (tag M)).Nodup) (p : c∈cs) (q : d∈cs)
    (f : tag M c=tag M d) : c=d := by
  induction cs with
  | nil => simp at p
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at a
    rcases List.mem_cons.mp p with rfl|k <;> rcases List.mem_cons.mp q with h|l
    · exact h.symm
    · exact False.elim (a.1 (List.mem_map.mpr ⟨d,l,f.symm⟩))
    · subst d
      exact False.elim (a.1 (List.mem_map.mpr ⟨c,k,f⟩))
    exact ih a.2 k l

theorem saved (a : Separate M cs) (p : c∈cs) (t : ℕ) :
    value c.1 t%M=tag M c ∧ value c.1 t%4≠0 ∧ 0< c.1.slope := by
  obtain ⟨k,r,m,f⟩:=of_decide_eq_true (List.all_eq_true.mp a.1 c p)
  unfold value tag
  refine ⟨?_,?_,f⟩
  · rw [Nat.add_mod,Nat.mul_mod,m,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  rwa [Nat.add_mod,Nat.mul_mod,r,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]

theorem unique (a : Separate M cs) (p : c∈cs) (q : d∈cs)
    (h : value c.1 t=value d.1 v) : c=d ∧ t=v := by
  have x:=saved a p t
  have y:=saved a q v
  have e:=distinct a.2 p q (x.1.symm.trans ((congrArg (·%M) h).trans y.1))
  subst d
  unfold value at h
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left x.2.2 (Nat.add_left_cancel h)⟩

theorem enough (a : Separate M cs)
    (full : ∀ P : ℕ → Prop, Inv P → Pay P cs → ∀ u, AtE P u) :
    Enough (Row cs) where
  canon := by
    rintro u s ⟨c,p,t,rfl,_⟩
    exact (saved a p t).2.1
  same := by
    rintro u s r ⟨c,p,t,rfl,rfl⟩ ⟨d,q,v,l,rfl⟩
    exact congrArg Prod.snd (unique a p q l).1
  full := fun _ i h => full _ i (law.mp h)

def seeds : List Cell :=
  [(⟨1627,4722366482869645213696⟩,false),(⟨1957,4722366482869645213696⟩,true)]

theorem start (i : Inv P) (h : Pay P seeds) : Row314RelayElevate.Stable P 27 := by
  apply Row314RelayLow.stable i
  have a : ((⟨1627,4722366482869645213696⟩ : Form),false) ∈ seeds := by
    unfold seeds
    exact List.mem_cons.mpr (.inl rfl)
  have b : ((⟨1957,4722366482869645213696⟩ : Form),true) ∈ seeds := by
    unfold seeds
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))
  exact ⟨fun t => h _ a t,fun t => h _ b t⟩

#print axioms law
#print axioms distinct
#print axioms saved
#print axioms unique
#print axioms enough
#print axioms start
end CollatzConjecture.Row314RelayRegister
