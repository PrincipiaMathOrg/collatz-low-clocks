import Collatz.Ledger.PowerPairedReversePrice

/-!
# Exact pair of opposite-colour prices at every 63 modulo 64

No minimality, trit rule, clearance estimate or upper bound enters
the identities. The direction comes from the colour of n/2.
-/
namespace CollatzConjecture.PowerPairedReverse
open PowerPairTransfer (Inv)
open PowerSixTriple (triple)
open PowerSixShort (turn)
open PowerPairedHeight (Early)
open PowerShortWitness (Missing)
open PowerLeftRay (iterate)
set_option maxHeartbeats 6300000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {n q : ℕ}

private theorem block (i : Inv P) (j k b u s t : ℕ)
    (eq : shortcutStep^[k] b=t) (cost : shortcutSlope k b=s) :
    P (b+2^k*(u*j)) ↔ P (t+s*(u*j)) := by
  rw [iterate i k (b+2^k*(u*j)),shortcutIterate_add_pow,eq,cost]

theorem links (i : Inv P) (o : n%64=63) :
    (P (3*n+2) ↔ P (2*n+1)) ∧ (P (3*(3*n+2)) ↔ P n) ∧
    (P (32*n+23) ↔ P (6*(3*n+2)+1)) ∧
    (P (3*(32*n+23)) ↔ P (6*(3*n+2)+1)) ∧
    (P (6*(32*n+23)+1) ↔ P (n/2)) := by
  have l:=turn i (x:=2*n+1) (y:=3*n+2) (by omega) (by omega)
  refine ⟨l.symm,?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, n=64*j+63 := ⟨n/64,by omega⟩
  have h63:=block i j 6 63 1 729 728 (by decide +kernel) (by decide +kernel)
  have h573:=block i j 6 573 9 81 728 (by decide +kernel) (by decide +kernel)
  have h1147:=block i j 7 1147 9 243 2180 (by decide +kernel) (by decide +kernel)
  have h2039:=block i j 11 2039 1 2187 2180 (by decide +kernel) (by decide +kernel)
  have h6117:=block i j 11 6117 3 729 2180 (by decide +kernel) (by decide +kernel)
  have h12235:=block i j 12 12235 3 81 242 (by decide +kernel) (by decide +kernel)
  have h31:=block i j 5 31 1 243 242 (by decide +kernel) (by decide +kernel)
  rw [show 728+81*(9*j)=728+729*(1*j) by ring] at h573
  rw [show 2180+243*(9*j)=2180+2187*(1*j) by ring] at h1147
  rw [show 2180+729*(3*j)=2180+2187*(1*j) by ring] at h6117
  rw [show 242+81*(3*j)=242+243*(1*j) by ring] at h12235
  have e₁:=h573.trans h63.symm
  have e₂:=h2039.trans h1147.symm
  have e₃:=h6117.trans h1147.symm
  have e₄:=h12235.trans h31.symm
  refine ⟨?_,?_,?_,?_⟩
  · convert e₁ using 2 <;> norm_num <;> omega
  · convert e₂ using 2 <;> norm_num <;> omega
  · convert e₃ using 2 <;> norm_num <;> omega
  · convert e₄ using 2 <;> norm_num <;> omega

theorem locate (i : Inv P) (o : n%64=63) (a : P (n/2)) (b : ¬P n) :
    (Gap P (3*n+2) ↔ P (6*(3*n+2)+1)) ∧
    (Gap P (32*n+23) ↔ ¬P (6*(3*n+2)+1)) := by
  obtain ⟨x,y,z,t,k⟩:=links i o
  have no : ¬P (2*n+1) := by
    rcases triple i (m:=n) (by omega) with p|p
    · exact (b (p.mpr a)).elim
    exact fun r => b (p.mpr r)
  constructor
  · exact ⟨fun g => g.middle,fun s => ⟨by omega,fun v => no (x.mp v),fun v => b (y.mp v),s⟩⟩
  exact ⟨fun g v => g.start (z.mpr v),fun s => ⟨by omega,fun v => s (z.mp v),
    fun v => s (t.mp v),k.mpr a⟩⟩

theorem either_gap (i : Inv P) (o : n%64=63) (a : P (n/2)) (b : ¬P n) :
    Gap P (3*n+2) ∨ Gap P (32*n+23) := by
  obtain ⟨x,y⟩:=locate i o a b
  rw [x,y]
  exact Classical.em _

theorem opposite (i : Inv P) (o : n%64=63) (a : ¬P (n/2)) (b : P n) :
    Missing P (3*n+2) ∨ Missing P (32*n+23) := by
  have u {r} (g : Gap (Other P) r) : Missing P r :=
    ⟨g.odd,Classical.byContradiction g.start,g.middle,Classical.byContradiction g.last⟩
  exact (either_gap (other i) o a (fun e => e b)).imp u u

theorem forced (i : Inv P) (o : n%64=63) (a : P (n/2)) (b : ¬P n)
    (l : Early (Other P) q) (h : 3*n+2 < q) : Gap P (32*n+23) := by
  rcases either_gap i o a b with g|g
  · exact (l _ g.odd h g.start g.last g.middle).elim
  exact g

theorem pay (i : Inv P) (o : n%64=63) (a : P (n/2))
    (l : Early (Other P) q) (h : 32*n+23 < q) : P n := by
  by_contra no
  have g:=forced i o a no l (by omega)
  exact l _ g.odd h g.start g.last g.middle

#print axioms links
#print axioms locate
#print axioms either_gap
#print axioms opposite
#print axioms forced
#print axioms pay
end CollatzConjecture.PowerPairedReverse
