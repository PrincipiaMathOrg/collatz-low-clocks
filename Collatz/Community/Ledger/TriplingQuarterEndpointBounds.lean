import Collatz.Community.Ledger.TriplingTowerForkRoute

namespace CollatzConjecture.TriplingQuarterEndpointBounds
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Both labels have positive ordinary representatives within the same bound. -/
def EndpointBound (P : ℕ → Prop) (C E : ℕ) : Prop :=
  (∃ u, 0<u ∧ u≤E ∧ (P C ↔ P u)) ∧
  (∃ v, 0<v ∧ v≤E ∧ (P (9*C-1) ↔ P v))

private theorem plain {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : Form}
    (w : String) (checked : follow (fun _ => false) x (digits w)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits w) x y checked

theorem bound190 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    EndpointBound P (190+576*k) (379+1152*k) := by
  constructor
  · refine ⟨95+288*k, by omega, by omega, ?_⟩
    exact plain hp (x:=(190,576)) (y:=(95,288)) "H" (by decide +kernel) k
  · refine ⟨379+1152*k, by omega, le_rfl, ?_⟩
    have h := plain hp (x:=(1709,5184)) (y:=(379,1152))
      "IIOOOHHIDII" (by decide +kernel) k
    change P (1709+5184*k) ↔ P (379+1152*k) at h
    rwa [show 9*(190+576*k)-1=1709+5184*k by omega]

theorem bound379 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    EndpointBound P (379+576*k) (1279+1944*k) := by
  constructor
  · exact ⟨379+576*k, by omega, by omega, Iff.rfl⟩
  · refine ⟨1279+1944*k, by omega, le_rfl, ?_⟩
    have h := plain hp (x:=(3410,5184)) (y:=(1279,1944))
      "HOH" (by decide +kernel) k
    change P (3410+5184*k) ↔ P (1279+1944*k) at h
    rwa [show 9*(379+576*k)-1=3410+5184*k by omega]

theorem bound568 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    EndpointBound P (568+576*k) (1135+1152*k) := by
  constructor
  · refine ⟨71+72*k, by omega, by omega, ?_⟩
    exact plain hp (x:=(568,576)) (y:=(71,72)) "HHH" (by decide +kernel) k
  · refine ⟨1135+1152*k, by omega, le_rfl, ?_⟩
    have h := plain hp (x:=(5111,5184)) (y:=(1135,1152))
      "IIOOOOOHHIDIIII" (by decide +kernel) k
    change P (5111+5184*k) ↔ P (1135+1152*k) at h
    rwa [show 9*(568+576*k)-1=5111+5184*k by omega]

/-- The actual quarter-return helper triple has one shared dominating endpoint. -/
theorem quarter_bounds {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    EndpointBound P (3070+4608*j) (6139+9216*j) ∧
    EndpointBound P (6139+9216*j) (20719+31104*j) ∧
    EndpointBound P (10360+15552*j) (20719+31104*j) := by
  have a := bound190 hp (5+8*j)
  have b := bound379 hp (10+16*j)
  have c := bound568 hp (17+27*j)
  have a1 : 190+576*(5+8*j)=3070+4608*j := by omega
  have a2 : 379+1152*(5+8*j)=6139+9216*j := by omega
  have b1 : 379+576*(10+16*j)=6139+9216*j := by omega
  have b2 : 1279+1944*(10+16*j)=20719+31104*j := by omega
  have c1 : 568+576*(17+27*j)=10360+15552*j := by omega
  have c2 : 1135+1152*(17+27*j)=20719+31104*j := by omega
  rw [a1,a2] at a
  rw [b1,b2] at b
  rw [c1,c2] at c
  exact ⟨a,b,c⟩

/-- No independent worst-case bound on the three helper classes is needed. -/
theorem coupled_bound {j M N : ℕ} (shape : M=1024+1536*j) (bound : M≤8*N) :
    6139+9216*j≤20719+31104*j ∧ 20719+31104*j<162*N := by omega

theorem height48_margin :
    32*(196609*(162*2^46))<3^48 := by decide +kernel

#print axioms bound190
#print axioms bound379
#print axioms bound568
#print axioms quarter_bounds
end CollatzConjecture.TriplingQuarterEndpointBounds
