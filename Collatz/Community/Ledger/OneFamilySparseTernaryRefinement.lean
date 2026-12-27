import Collatz.Community.Ledger.HeightOneTernaryRefinement
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseTernaryRefinement
open HeightOneTernaryRefinement TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V label_iterate)

private theorem port {B X n : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) (hit : IncomingAt 18 n B X) : P X ↔ P 1 := by
  obtain ⟨A,p,cap,path⟩ := hit.input
  have budget : B≤V B := by unfold V rank;split <;> omega
  have fee := (Nat.mul_le_mul_right A (by decide : 196609≤2^18)).trans (cap.trans budget)
  have label := label_iterate inv n A
  rw [path] at label
  exact label.symm.trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
        OneFamilyPaperRequestBounds.paper_ray_bounds inv below p fee)

/-- The actual full incoming search rules out all sufficiently late guarded
buyers on any such fixed-clock purchase. -/
theorem residual_requires_late (v l u : ℕ)
    (lo : IncomingAt 18 l (10+144*v) (10+144*v))
    (hi : IncomingAt 18 u (10+144*v) (9*(10+144*v)-1))
    (res : TriplingFullHorizonResidual.Residual4 (10+144*v)) :
    (10+144*v).log2+1 < max l u := by
  by_contra! early
  let B := 10+144*v
  have accept {z n : ℕ} (le : n≤B.log2+1) (hit : IncomingAt 18 n B z) :
      TriplingShortAncestorResidual.search B (B.log2+1) z=true := by
    obtain ⟨A,p,fee,path⟩ := hit.input
    exact (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨A,n,p,(Nat.mul_le_mul_right _ (by decide : 196609≤2^18)).trans fee,le,path⟩
  have a := accept ((le_max_left l u).trans early) lo
  have b := accept ((le_max_right l u).trans early) hi
  have idx : (10+144*v)/144=v := by omega
  change TriplingFullHorizonResidual.test4 ((10+144*v)/144) = false at res
  rw [idx] at res
  change (TriplingSymmetricResidual.test v ||
    (TriplingShortAncestorResidual.search (10+144*v) ((10+144*v).log2+1) (10+144*v) &&
     TriplingShortAncestorResidual.search (10+144*v) ((10+144*v).log2+1) (9*(10+144*v)-1))) = false at res
  change TriplingShortAncestorResidual.search (10+144*v) ((10+144*v).log2+1) (10+144*v)=true at a
  change TriplingShortAncestorResidual.search (10+144*v) ((10+144*v).log2+1) (9*(10+144*v)-1)=true at b
  simp [a,b] at res

/-- Bounds from the two actual interpolation calls lie below the ternary period's
binary horizon. Hence only the least lift can be a true fourth-residual buyer. -/
theorem fixed_clocks_first {e k l u j a d v : ℕ} (pd : 0<d)
    (shape : 10+144*v=a+3^(e+width e k)*d*j)
    (hl : l≤oneWidth e k+4*e)
    (hu : u≤oneWidth (e+oneWidth e k+2) (k+4)+4*(e+oneWidth e k+2))
    (lo : IncomingAt 18 l (10+144*v) (10+144*v))
    (hi : IncomingAt 18 u (10+144*v) (9*(10+144*v)-1))
    (res : TriplingFullHorizonResidual.Residual4 (10+144*v)) : j=0 := by
  by_contra nonzero
  let n := 18*e+7*k+16
  have lim : max l u≤3*n := by
    apply max_le <;> dsimp only [n,oneWidth] at hl hu ⊢ <;> omega
  have length : 2*n=e+width e k := by dsimp [n,width,oneWidth];omega
  have factor : 1≤d*j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) nonzero)
  have power : 2^(max l u)≤10+144*v := calc
    _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) lim
    _ = (2^3)^n := pow_mul _ _ _
    _ ≤ (3^2)^n := Nat.pow_le_pow_left (by decide) _
    _ = 3^(e+width e k) := by rw [←pow_mul,length]
    _ ≤ 3^(e+width e k)*(d*j) := by simpa using Nat.mul_le_mul_left (3^(e+width e k)) factor
    _ ≤ _ := by rw [shape,←Nat.mul_assoc];omega
  have early := (Nat.le_log2 (by omega : 10+144*v≠0)).mpr power
  have late := residual_requires_late v l u lo hi res
  omega

theorem payment {B l u : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P B)
    (lo : IncomingAt 18 l B B) (hi : IncomingAt 18 u B (9*B-1)) :
    (P B ↔ P 1) ∧ (P (9*B-1) ↔ P 1) :=
  ⟨port inv below lo,port inv below hi⟩

/-- On a pure ternary refinement of any positive-stride progression of physical raw
indices, the same two original interval inputs work from the least natural lift. -/
theorem every_progression (v d : ℕ) (pd : 0<d) :
    ∃ h r, r<3^h ∧ ∃ l u, ∀ j,
      let B := 10+144*(v+d*(r+3^h*j))
      IncomingAt 18 l B B ∧ IncomingAt 18 u B (9*B-1) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith V P B → Q P B := by
  obtain ⟨s,g,eqn,ug⟩ := factor_stride d pd
  have ud : (16*g)%3≠0 := by simpa [Nat.mul_mod] using ug
  obtain ⟨r,hr,l,u,all⟩ := both_ports (10+144*v) (16*g) (s+2) 18 (by omega) (by omega) ud
  refine ⟨width (s+2) 18,r,hr,l,u,?_⟩
  intro j
  let z := r+3^width (s+2) 18*j
  have id : 10+144*(v+d*z) = 10+144*v+3^(s+2)*(16*g)*z := by rw [eqn,pow_add];ring
  obtain ⟨lo,hi⟩ := all j
  have left : IncomingAt 18 l (10+144*(v+d*z)) (10+144*(v+d*z)) := by rw [id];exact lo
  have right : IncomingAt 18 u (10+144*(v+d*z)) (9*(10+144*(v+d*z))-1) := by rw [id];exact hi
  refine ⟨left,right,?_⟩
  intro P inv below
  exact (port inv below left).trans (port inv below right).symm

#print axioms payment
#print axioms fixed_clocks_first
#print axioms every_progression
end CollatzConjecture.OneFamilySparseTernaryRefinement
