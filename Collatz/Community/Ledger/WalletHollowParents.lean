import Collatz.Community.Ledger.WalletHollowSets
import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletHollowParents
open WalletHollowSets (Hollow)
open WalletPairedWords (Arm val)
def Never (n : ℕ) := ∀ j, shortcutStep^[j] n ≠ shortcutStep^[j] (9*n-1)

theorem arms {p q : Arm} (compatible : WalletPairedAll.Compatible p q) :
    Hollow (fun u => ∀ j,shortcutStep^[j] (val p u) ≠ shortcutStep^[j] (val q u)) :=by
  intro d r
  let P:=2^d
  let a:=r%P
  obtain ⟨k,v,vb,win⟩ := WalletPairedAll.every compatible d a 1 (by decide)
  let s:=a+P*v
  have aP : a<P := Nat.mod_lt _ (Nat.two_pow_pos d)
  have small : s<2^(d+k) :=by
    rw [pow_add]
    have hx : P*(v+1) ≤ P*2^k := Nat.mul_le_mul_left _ vb
    rw [Nat.mul_succ] at hx
    change a+P*v < P*2^k;omega
  have sr : s ≡ a [MOD P] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  refine ⟨d+k,s,by omega,sr.trans (Nat.mod_modEq r P),?_⟩
  intro u close deny
  have rem : u%2^(d+k)=s := (show u%2^(d+k)=s%2^(d+k) from close).trans (Nat.mod_eq_of_lt small)
  let w := u/2^(d+k)
  have uid : u=s+2^(d+k)*w :=by rw [←rem];exact (Nat.mod_add_div ..).symm
  have id : u=a+2^d*1*(v+2^k*w) :=by
    rw [uid,pow_add];dsimp only [s,P];ring
  exact deny _ (id ▸ win w)

theorem root : Hollow (fun t => Never (1+t)) :=by
  let p : Arm:=⟨1,1,by decide⟩
  let q : Arm:=⟨8,9,by decide⟩
  have h := arms (p:=p) (q:=q) ⟨2,0,by decide⟩
  apply h.subset
  intro t bad j
  have eq : 9*(1+t)-1=8+9*t :=by omega
  simpa [val,p,q,Never,eq] using bad j

theorem parent (a b : ℕ) (ap : 0<a) (bp : 0<b) : Hollow (fun u => Never (a+b*u)) :=by
  apply (root.preimage (a-1) b bp).subset
  intro u bad
  simpa only [show 1+(a-1+b*u)=a+b*u by omega] using bad

structure Chart where
  rootBase : ℕ
  rootSlope : ℕ
  terminalBase : ℕ
  terminalSlope : ℕ

def Chart.pos (p : Chart) := 0<p.rootBase ∧ 0<p.rootSlope ∧ 0<p.terminalSlope

def Chart.exposed (p : Chart) (x : ℕ) :=
  ∃ u,Never (p.rootBase+p.rootSlope*u) ∧ x=p.terminalBase+p.terminalSlope*u

theorem envelope {E : ℕ→Prop} (l : List Chart) (pos : ∀ p ∈ l,p.pos)
    (cover : ∀ x,E x → ∃ p ∈ l,p.exposed x) : Hollow E :=by
  apply (Hollow.finite l Chart.exposed ?_).subset cover
  intro p mem
  obtain ⟨ra,rs,ts⟩ := pos p mem
  exact (parent _ _ ra rs).image _ _ ts

theorem simultaneous {E : ℕ→Prop} (h : Hollow E) (forms : List (ℕ×ℕ))
    (positive : ∀ f ∈ forms,0<f.2) : Hollow (fun t => ∃ f ∈ forms,E (f.1+f.2*t)) :=by
  exact Hollow.finite forms (fun f t=>E (f.1+f.2*t)) (fun f hf => h.preimage _ _ (positive f hf))

#print axioms root
#print axioms envelope
#print axioms simultaneous
end CollatzConjecture.WalletHollowParents
