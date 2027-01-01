import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314LeastShortWitness

def Gap (P : Nat → Prop) (v : Nat) : Prop :=
  v % 2 = 1 ∧ P v ∧ P (3*v) ∧ ¬P (6*v+1)

structure Prior (P : Nat → Prop) (K v : Nat) : Prop where
  tiny : ∀ x, 0 < x → K*x < v → P x
  earlier : ∀ w, w % 2 = 1 → w < v → P w → P (3*w) → P (6*w+1)

/-- Choose the least missing middle. Both successful labels follow this choice. -/
theorem least {P : Nat → Prop} {m K : Nat}
    (first : ∀ x, 0 < x → x < m → P x)
    (exists_gap : ∃ n, n ≤ K*m ∧ Gap P n) :
    ∃ v, m ≤ 6*v+1 ∧ v ≤ K*m ∧ Gap P v ∧ Prior P K v := by
  classical
  obtain ⟨n, cap, gn⟩ := exists_gap
  have ex : ∃ v, Gap P v := ⟨n,gn⟩
  let v := Nat.find ex
  have g : Gap P v := Nat.find_spec ex
  have bounded : v ≤ K*m := le_trans (Nat.find_min' ex gn) cap
  refine ⟨v, le_of_not_gt (fun h => g.2.2.2 (first _ (by omega) h)), bounded, g, ?_⟩
  constructor
  · intro x pos small
    apply first _ pos
    by_contra! large
    have up := Nat.mul_le_mul_left K large
    omega
  · intro w odd lt start last
    by_contra bad
    have gw : Gap P w := ⟨odd,start,last,bad⟩
    exact (Nat.not_le_of_lt lt) (Nat.find_min' ex gw)

end CollatzConjecture.Row314LeastShortWitness
#print axioms CollatzConjecture.Row314LeastShortWitness.least
