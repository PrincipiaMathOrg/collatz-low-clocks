import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparseSubdivisionJacobi
open HeightOneSparseJacobiOriginal (Accepts)

/-- A charge is read at the actual parent degree, including the affine intercept. -/
theorem actual {B b a e k t r : ℕ} (buyer : B = b+2^a*3^e*t) :
    Accepts B (b+2^a*3^e*r) (2^(a+k)*3^e) ↔ ∃ v, t=r+2^k*v := by
  rw [buyer, HeightOneSparseJacobiOriginal.actual_membership]
  constructor
  · rintro ⟨v,h⟩
    have h' : b+2^a*3^e*t=b+2^a*3^e*(r+2^k*v) := by
      calc
        _ = (b+2^a*3^e*r)+2^(a+k)*3^e*v := h
        _ = _ := by rw [pow_add]; ring
    exact ⟨v,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h')⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,by rw [pow_add]; ring⟩

/-- On the fundamental residue interval the recovered charge index is the ordinary remainder. -/
theorem decode {B b a e k t : ℕ} (buyer : B=b+2^a*3^e*t) (r : Fin (2^k)) :
    Accepts B (b+2^a*3^e*r.val) (2^(a+k)*3^e) ↔ r.val=t%2^k := by
  rw [actual buyer]
  constructor
  · rintro ⟨v,h⟩
    simp [h, Nat.add_mod, Nat.mod_eq_of_lt r.isLt]
  · intro h
    exact ⟨t / 2^k, by rw [h]; exact (Nat.mod_add_div t (2^k)).symm⟩

/-- At every level exactly one charge fires, including level zero. -/
theorem total_unique {B b a e k t : ℕ} (buyer : B=b+2^a*3^e*t) :
    ∃! r : Fin (2^k), Accepts B (b+2^a*3^e*r.val) (2^(a+k)*3^e) := by
  let r : Fin (2^k) := ⟨t%2^k, Nat.mod_lt _ (by positivity)⟩
  refine ⟨r,(decode buyer r).mpr rfl,?_⟩
  intro s hit
  exact Fin.ext ((decode buyer s).mp hit)

/-- A proof on the unique observed child transfers to its actual cofactor. -/
theorem on_selected {B b a e k t : ℕ} (buyer : B=b+2^a*3^e*t) (P : ℕ → Prop)
    (child : ∀ r : Fin (2^k), Accepts B (b+2^a*3^e*r.val) (2^(a+k)*3^e) →
      ∀ v, P (r.val+2^k*v)) : P t := by
  obtain ⟨r,hit,_⟩ := total_unique (k:=k) buyer
  obtain ⟨v,eqn⟩ := (actual buyer).mp hit
  simpa only [eqn] using child r hit v

#print axioms actual
#print axioms decode
#print axioms total_unique
#print axioms on_selected
end CollatzConjecture.OneFamilySparseSubdivisionJacobi
