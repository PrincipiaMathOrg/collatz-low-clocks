import Collatz.Community.Ledger.OneFamilySparseSubdivisionJacobi
import Collatz.Community.Ledger.OneFamilySparseSplitSources

namespace CollatzConjecture.OneFamilySparseSubdivisionJacobiClient
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilySparseSplitSources (Header source profile bit)

/-- A physical buyer reading specifies the actual earlier source and both meeting clocks. -/
theorem selected_physical {B b a e t : ℕ} (buyer : B=b+2^a*3^e*t)
    (r : Header) (odd : Bool)
    (hit : Accepts B (b+2^a*3^e*(bit odd)) (2^(a+1)*3^e)) :
    ∃ v, t=bit odd+2*v ∧
      let p := profile r odd
      let y := p.1+p.2.1*v
      0<y ∧ y<source r t ∧ shortcutStep^[12] (source r t)=shortcutStep^[p.2.2] y := by
  obtain ⟨v,h⟩ := (OneFamilySparseSubdivisionJacobi.actual buyer).mp hit
  have hv : t=bit odd+2*v := by simpa only [pow_one] using h
  refine ⟨v,hv,?_⟩
  rw [hv]
  exact OneFamilySparseSplitSources.cell r odd v

/-- The buyer acquires exactly one physical contact on the two charge channels. -/
theorem total_physical {B b a e t : ℕ} (buyer : B=b+2^a*3^e*t) (r : Header) :
    ∃ odd : Bool, Accepts B (b+2^a*3^e*(bit odd)) (2^(a+1)*3^e) ∧
      ∃ v, t=bit odd+2*v ∧
        let p := profile r odd
        let y := p.1+p.2.1*v
        0<y ∧ y<source r t ∧ shortcutStep^[12] (source r t)=shortcutStep^[p.2.2] y := by
  let odd := decide (t%2=1)
  have h : t=bit odd+2*(t/2) := by
    by_cases h : t%2=1 <;> simp [bit,odd,h] <;> omega
  have hit : Accepts B (b+2^a*3^e*(bit odd)) (2^(a+1)*3^e) :=
    (OneFamilySparseSubdivisionJacobi.actual buyer).mpr ⟨t/2,by simpa only [pow_one] using h⟩
  exact ⟨odd,hit,selected_physical buyer r odd hit⟩

/-- The selected physical predecessor excludes a first opposite on every cofactor,
for either value of the invariant at the root. -/
theorem excludes_first {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {B b a e t : ℕ} (buyer : B=b+2^a*3^e*t) (r : Header)
    (prior : ∀ z, 0<z → z<source r t → (P z ↔ P 1)) : P (source r t) ↔ P 1 := by
  obtain ⟨odd,_,v,_,pos,lt,meeting⟩ := total_physical buyer r
  have along (j : ℕ) (z : ℕ) : P z ↔ P (shortcutStep^[j] z) := by
    induction j generalizing z with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      exact (inv z).trans (ih _)
  have fromSource := along 12 (source r t)
  rw [meeting] at fromSource
  exact (fromSource.trans (along _ _).symm).trans (prior _ pos lt)

#print axioms selected_physical
#print axioms total_physical
#print axioms excludes_first
end CollatzConjecture.OneFamilySparseSubdivisionJacobiClient
