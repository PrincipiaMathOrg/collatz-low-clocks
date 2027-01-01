import Collatz.Ledger.PowerMovingBoth

/-!
# Uniform blocks of strict savings at every left shift

The same K accommodates arbitrary positive starts and arbitrary choices
of which of the two arm lengths to increase. A strict transfer at shift k
also pays at the physical caller of index 3^k times the parameter.
-/

namespace CollatzConjecture.PowerMovingLeft
open PowerMovingIndex (Fits Band scale Often Echo)
open PowerUniformRotation (Base Dense)
open PowerLeftFocus (Prior cost toll strict_iff)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open PowerTradedRank (rank)
open PowerCofactorJoins (left)
set_option maxHeartbeats 6000000
set_option maxRecDepth 58000

def Credit (k u v : ℕ) :=
  0<u ∧ u<v ∧ ∀ P : ℕ → Prop, Inv P → (Ask k P u ↔ Ask k P v)

variable {u v s p k J N a r : ℕ} {P : ℕ → Prop}

theorem strict (c : Credit k u v) : cost k v<toll k v := by
  apply (strict_iff k (lt_trans c.1 c.2.1)).mpr
  intro P i l
  exact (c.2.2 P i).mp (l _ c.1 c.2.1)

theorem physical (c : Credit k u v) (i : Inv P) (l : Below rank P (left (3^k*v))) :
    Q P (left (3^k*v)) := by
  have a : 0<3^k := by positivity
  have b:=PowerLeftDifference.left_prior (Nat.mul_pos a (lt_trans c.1 c.2.1)) l
  apply (c.2.2 P i).mp
  simpa only [Ask,PowerLeftWalk.edge,pow_zero,one_mul] using
    b _ (Nat.mul_pos a c.1) (Nat.mul_lt_mul_of_pos_left c.2.1 a)

def Gate (p N z J : ℕ) :=
  Band (Base 1) p N z J ∧ Band (Base 2) p N z J

theorem gates (p N : ℕ) : Dense (Gate p N) :=
  PowerMovingIndex.both
    (PowerMovingIndex.band (U:=Base 1) (fun d => PowerUniformRotation.plus (by decide : 0<1) d) p N)
    (PowerMovingIndex.band (U:=Base 2) (fun d => PowerUniformRotation.plus (by decide : 0<2) d) p N)

theorem chooseGate {e : ℕ} (h : e<2) (g : Gate p N a J) :
    Band (Base (2^e)) p N a J := by
  rcases (by omega : e=0 ∨ e=1) with rfl|rfl
  · exact g.1
  exact g.2

def Saving (k p u : ℕ) (w : Bool) (N r : ℕ) :=
  ∀ j, j<N → Credit k (chooseLine k p u w r) (chooseLine k p u w (r+(j+1)))

theorem save {w : Bool} (q : 0<u) (h : Echo (Ask k) (chooseLine k p u w) N r) :
    Saving k p u w N r := by
  intro j l
  refine ⟨?_,h j l⟩
  unfold chooseLine
  split <;> exact lower _ _ _ _ _ q

theorem uniform (p : ℕ → ℕ) (M N : ℕ) (pos : ∀ i, 0<p i) :
    ∃ K, ∀ k u : ℕ → ℕ, ∀ w : ℕ → Bool, (∀ i, Fits (42+k i) (p i)) →
      (∀ i, 0<u i) → Often K (fun r => ∀ i, i<M → Saving (k i) (p i) (u i) (w i) N r) := by
  obtain ⟨K,J,w⟩:=PowerUniformRotation.together (G:=fun i => Gate (p i) N) (d:=p) M
    (fun i _ => gates (p i) N) (fun i _ => pos i)
  refine ⟨K,fun k u b f l => ?_⟩
  choose e a h o g using fun i => both (f i) (l i) (b i)
  intro H
  obtain ⟨r,x,y,z⟩:=PowerUniformRotation.after w a (fun i _ => o i) H
  exact ⟨r,x,y,fun t i B => save (l i)
    (PowerMovingIndex.transfer (g i) (chooseGate (h i) (z t i B)))⟩

theorem pair (k p N : ℕ) (f : Fits (42+k) p) :
    ∃ K, ∀ u v, 0<u → 0<v → Often K (fun r =>
      Saving k p u false N r ∧ Saving k p v true N r) := by
  obtain ⟨K,g⟩:=uniform (fun _ => p) 2 N (fun _ => f.1)
  refine ⟨K,fun u v a b => ?_⟩
  have h:=g (fun _ => k) (fun i => if i=0 then u else v) (fun i => decide (i≠0))
    (fun _ => f) (by intro i;split <;> assumption)
  exact h.map fun _ l => ⟨l 0 (by decide),l 1 (by decide)⟩

theorem prices (k N : ℕ) :
    ∃ K, ∀ u v, 0<u → 0<v → Often K (fun r => ∀ j, j<N →
      let x := line (40+k) 1 (3^(41+k)) u (r+(j+1))
      let y := line (42+k) 5 (3^(41+k)) v (r+(j+1))
      cost k x<toll k x ∧ cost k y<toll k y) := by
  obtain ⟨K,g⟩:=pair k (3^(41+k)) N (PowerMovingIndex.common (by omega))
  exact ⟨K,fun u v a b => (g u v a b).map fun _ l j h =>
    ⟨strict (l.1 j h),strict (l.2 j h)⟩⟩

#print axioms strict
#print axioms physical
#print axioms gates
#print axioms uniform
#print axioms pair
#print axioms prices
end CollatzConjecture.PowerMovingLeft
