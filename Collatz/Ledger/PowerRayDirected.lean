import Collatz.Ledger.PowerRayAdjacent

/-!
# Moving in one direction along the positive tower

If a label moves up by one level on every coefficient at a fixed
depth, it moves upwards on all later coefficients. A pair of short
unconditional mergers lets us change the parity of the exponent
of two after waiting at most eight levels.
-/
namespace CollatzConjecture.PowerRayDirected
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period)
open PowerRayUnit (Fits)
open PowerRayLift (F meet)
open PowerRayCollapse (a2)
set_option maxRecDepth 72000
set_option maxHeartbeats 9400000

variable {P : ℕ → Prop} {x y s k n i j d a b : ℕ}

def A (P : ℕ → Prop) (s x : ℕ) := P (1+3^s*x)
def Up (P : ℕ → Prop) (s : ℕ) := ∀ x, A P s x → A P (s+1) x

theorem move (h : Up P s) (l : s ≤ i) (b : i ≤ j) (x : ℕ) :
    A P i x → A P j x := by
  induction j, b using Nat.le_induction with
  | base => exact id
  | succ j le ih =>
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (l.trans le)
    have f:=h (3^u*x)
    unfold A at *
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add,
      show s+1+u=s+u+1 by omega] at f
    exact fun z=>f (ih z)

theorem short (inv : Inv P) (t : x%32=3 ∨ x%32=21) :
    P (2+x) ↔ P (1+x) := by
  rcases t with r|r
  · have q:=meet inv ⟨5,32⟩ ⟨4,32⟩ 3 (x/32) (by decide) (by decide) (by decide +kernel)
    unfold ThreeHeightSixGateCertificates.value at q
    dsimp only at q
    rwa [show 5+32*(x/32)=2+x by omega,show 4+32*(x/32)=1+x by omega] at q
  have q:=meet inv ⟨23,32⟩ ⟨22,32⟩ 5 (x/32) (by decide) (by decide) (by decide +kernel)
  unfold ThreeHeightSixGateCertificates.value at q
  dsimp only at q
  rwa [show 23+32*(x/32)=2+x by omega,show 22+32*(x/32)=1+x by omega] at q

theorem select (o : x%2=1) :
    ∃ d < 8, (3^d*x)%32=3 ∨ (3^d*x)%32=21 := by
  have c : ∀ v : Fin 32, v.val%2=1 → ∃ d : Fin 8,
      (3^d.val*v.val)%32=3 ∨ (3^d.val*v.val)%32=21 := by decide +kernel
  obtain ⟨d,e⟩:=c ⟨x%32,by omega⟩ (by dsimp;omega)
  refine ⟨d.val,d.isLt,?_⟩
  dsimp only at e
  rwa [Nat.mul_mod_mod] at e

theorem transfer (inv : Inv P) (o : x%2=1) (i : ℕ) :
    ∃ j, i ≤ j ∧ j+1 ≤ i+8 ∧ (A P j (2*x) ↔ A P (j+1) x) := by
  obtain ⟨d,l,a⟩:=select (PowerRayUnit.odd x (i+1) o)
  let j:=i+d
  rw [←Nat.mul_assoc,←pow_add,show d+(i+1)=j+1 by unfold j;omega] at a
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  have e:=a2 inv (3^j*x)
  rw [show 2*(3^j*x)=3^j*(2*x) by ring,show 3*(3^j*x)=3^(j+1)*x by ring] at e
  exact e.trans (short inv a)

theorem switch (inv : Inv P) (h : Up P s) (o : x%2=1) (l : s ≤ i) :
    (A P i x → A P (i+8) (2*x)) ∧ (A P i (2*x) → A P (i+8) x) := by
  obtain ⟨j,u,v,g⟩:=transfer inv o i
  exact ⟨fun e=>move h (by omega : s ≤ j) (by omega) _ (g.mpr (move h l (by omega) _ e)),
    fun e=>move h (by omega : s ≤ j+1) v _ (g.mp (move h l u _ e))⟩

theorem binary (inv : Inv P) (h : Up P s) (o : x%2=1) (l : s ≤ i)
    (e : A P i x) (b : 2*(i+8) ≤ k) : P (1+2^k*x) := by
  let r:=k/2
  have j : i+8 ≤ r := by unfold r;omega
  by_cases a : k%2=0
  · rw [show 2^k=4^r by
          calc
            _ = (2:ℕ)^(2*r) := by rw [show 2*r=k by unfold r;omega]
            _ = _ := by rw [pow_mul];rfl, PowerRayUniversal.transport inv]
    exact move h l (by omega : i ≤ r) x e
  rw [show 2^k*x=4^r*(2*x) by
        calc
          _ = (2:ℕ)^(2*r+1)*x := by rw [show 2*r+1=k by unfold r;omega]
          _ = _ := by rw [pow_succ,pow_mul];ring,
        PowerRayUniversal.transport inv]
  exact move h (by omega : s ≤ i+8) j _ ((switch inv h o l).1 e)

#print axioms move
#print axioms short
#print axioms select
#print axioms transfer
#print axioms switch
#print axioms binary
end CollatzConjecture.PowerRayDirected
