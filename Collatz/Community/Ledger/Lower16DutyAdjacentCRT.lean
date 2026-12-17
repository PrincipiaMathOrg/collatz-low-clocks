import Collatz.Community.Ledger.Lower16DutyPlacement
import Collatz.Community.Ledger.Lower16DutyAdjacentMenu
namespace CollatzConjecture.Lower16DutyAdjacentCRT
open Lower16DutyEndpoints (X b z)
open Lower16DutyAdjacent (Digit)
open Lower16SiblingPaths (accepts)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
def lead (j : ℕ):=3^(j%2)
def period (j : ℕ):=2^43*4^j*8
theorem digit (j a : ℕ) : Digit j (lead j+8*a) :=by
  have add : j+j%2=2*(j/2+j%2) :=by omega
  have same : 3^j*lead j ≡ 1 [MOD 8] :=by
    rw [lead,←pow_add,add,pow_mul,show (3:ℕ)^2=9 by decide]
    simpa only [one_pow] using (show (9:ℕ) ≡ 1 [MOD 8] by decide).pow (j/2+j%2)
  have residue : lead j+8*a ≡ lead j [MOD 8] :=by change (lead j+8*a)%8=lead j%8;simp
  have use:=(residue.mul_left (3^j)).trans same
  have fin:=use.mul_left (3^23)
  exact fin.trans (by decide +kernel : 3^23*1 ≡ 3 [MOD 8])

private theorem crt {g p : ℕ} (cop : g.Coprime p) (gpos : 0<g) (ppos : 0<p) (f a : ℕ) :
    ∃ u v,f+g*u=a+p*v :=by
  let c:=Nat.chineseRemainder cop f a
  let n:=(c:ℕ)+g*p*(f+a+1)
  have gp : 0<g*p :=Nat.mul_pos gpos ppos
  have large : f+a+1≤n :=by
    have bound:=Nat.le_mul_of_pos_left (f+a+1) gp
    dsimp [n];omega
  have one : n≡f [MOD g] :=by
    change ((c:ℕ)+g*p*(f+a+1))%g=f%g
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.1
  have two : n≡a [MOD p] :=by
    change ((c:ℕ)+g*p*(f+a+1))%p=a%p
    rw [Nat.mul_comm g p,Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.2
  obtain ⟨u,hu⟩:=one.symm.dvd'
  obtain ⟨v,hv⟩:=two.symm.dvd'
  exact ⟨u,v,by omega⟩

theorem placed (j seed m : ℕ) (odd : Odd m) :
    ∃ u v, ∀ n, X (seed+m*(u+period j*n))=86+2^43*(4^j*(lead j+8*(v+(3^39*m)*n))) :=by
  have prod : Odd (3^39*m):=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  have cop : (3^39*m).Coprime (period j) :=by
    have shape : period j=2^(43+2*j+3) :=by unfold period;rw [pow_add,pow_add,pow_mul];rfl
    rw [shape];exact prod.coprime_two_right.pow_right _
  have pos : 0 < m :=by obtain ⟨a,h⟩:=odd;omega
  obtain ⟨u,v,base⟩:=crt cop (by positivity) (by unfold period;positivity) (X seed) (86+2^43*4^j*lead j)
  refine ⟨u,v,?_⟩
  intro n
  have shift : X (seed+m*(u+period j*n))=(X seed+(3^39*m)*u)+(3^39*m)*period j*n :=by unfold X;ring
  rw [shift,base];unfold period;ring

def Exact (t j : ℕ) :=
  shortcutStep^[96+2*j] (b t)=shortcutStep^[96+2*j] (9*b t-1) ∧
  (∀ i<96+2*j,shortcutStep^[i] (b t)≠shortcutStep^[i] (9*b t-1)) ∧
  ∀ H≤65+2*j, accepts (z t%2^H) H=false
theorem every (j seed m : ℕ) (odd : Odd m) :
    ∃ u,∀ n, Exact (seed+m*(u+period j*n)) j :=by
  obtain ⟨u,v,all⟩:=placed j seed m odd
  refine ⟨u,?_⟩
  intro n
  have d:=digit j (v+(3^39*m)*n)
  have exactPair:=Lower16DutyAdjacent.first (all n) d
  exact ⟨exactPair.1,exactPair.2,fun _ le=>Lower16DutyAdjacentMenu.no_menu (all n) d le⟩
theorem rare (j : ℕ) : ∃ u,∀ n,let t:=6021004+129140163*(u+period j*n)
    z t%129140163=76024744 ∧ Exact t j :=by
  obtain ⟨u,all⟩:=every j 6021004 129140163 (by decide +kernel)
  exact ⟨u,fun n=>⟨Lower16DutyPlacement.scarce _,all n⟩⟩
#print axioms every
#print axioms rare
end CollatzConjecture.Lower16DutyAdjacentCRT
