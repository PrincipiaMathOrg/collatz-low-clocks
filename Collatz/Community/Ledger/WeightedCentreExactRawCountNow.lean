import Collatz.Community.Ledger.WeightedCentreExactRawGradeNow
import Collatz.Community.Ledger.SymbolicPreparedFailureMassNow

namespace CollatzConjecture.WeightedCentreExactRawCountNow
open WeightedCentrePhysicalPhaseRebaseNow
open WeightedCentreExactRawGradeNow
open SymbolicPreparedFailureMassNow (syms syms_bounds)

/-- Shifting the start of a physical seed progression preserves the
exact ternary quotient phase, with the same denominator and unit. -/
def tail {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g) (s : ℕ) :
    Phase q J (fun v=>f (s+v)) (fun v=>g (s+v)) where
  x := fun v=>P.x (s+v)
  y := fun v=>P.y (s+v)
  w := P.w*(2:ℕ)^(66*3^q*s)
  c := P.c
  d := P.d
  wunit := by
    rw [mul_comm]
    exact WeightedCentreCommonUnitPrefixNow.even_pad_unit _ _ P.wunit
  affineX := by
    intro v
    rw [P.affineX,show 66*3^q*(s+v)=66*3^q*s+66*3^q*v by ring,pow_add]
    ring
  affineY := by
    intro v
    rw [P.affineY,show 66*3^q*(s+v)=66*3^q*s+66*3^q*v by ring,pow_add]
    ring
  positiveX := fun v=>P.positiveX _
  positiveY := fun v=>P.positiveY _
  contactX := fun v=>P.contactX _
  contactY := fun v=>P.contactY _
  countX := fun v=>P.countX _
  countY := fun v=>P.countY _

/-- Every finite contiguous block of actual indices in a physical
seed has its raw centred valuation count within one of the period
mean, independently of the starting index. -/
theorem raw_count_bounds {q J : ℕ} {f g : ℕ → ℕ} (P : Phase q J f g)
    (a b R s N : ℕ) (ha : a%3≠0) :
    let E := (Finset.range N).filter (fun v=>3^R∣a*P.x (s+v)+b)
    N/3^R ≤ E.card ∧ E.card ≤ N/3^R+1 := by
  obtain ⟨j,hj,hp⟩ := whole_raw_exact (tail P s) a b R ha
  let E := (Finset.range N).filter (fun v=>3^R∣a*P.x (s+v)+b)
  have he : E=syms {j} (3^R) N := by
    ext v
    dsimp only [E,syms]
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hh⟩
      exact ⟨hv,(hp v).1 hh⟩
    · rintro ⟨hv,hh⟩
      exact ⟨hv,(hp v).2 hh⟩
  change N/3^R ≤ E.card ∧ E.card ≤ N/3^R+1
  rw [he]
  have h := syms_bounds {j} (3^R) N (by positivity) (by
    intro r hr
    rw [Finset.mem_singleton] at hr
    simpa only [hr] using hj)
  simpa only [Finset.card_singleton,one_mul] using h

#print axioms raw_count_bounds
end CollatzConjecture.WeightedCentreExactRawCountNow
