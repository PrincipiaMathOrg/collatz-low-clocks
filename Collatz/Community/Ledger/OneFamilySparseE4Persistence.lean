import Collatz.Community.Ledger.HeightOneE4TensorPort
import Collatz.Community.Ledger.OneFamilySparseTernaryPersistence

namespace CollatzConjecture.OneFamilySparseE4Persistence
open HeightOneE4TensorPort
open OneFamilySparseTernaryPersistence (Bad)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

structure Port where
  firstMinusOne : ℕ
  stride : ℕ
  cutoff : ℕ

def degree (x : Port) (v : ℕ) := 1+x.firstMinusOne+x.stride*v
noncomputable def reading (x : Port) (v : ℕ) :=
  padicValRat 3 (charge (degree x v) x.cutoff)

private theorem exactOrder (e u : ℕ) (unit : u%3≠0) : multiplicity 3 (3^e*u)=e := by
  have up : u≠0 := by intro z;simp [z] at unit
  have nd : ¬3∣u := fun h => unit (Nat.mod_eq_zero_of_dvd h)
  rw [Nat.multiplicity_mul (by positivity) up,Nat.multiplicity_prime_pow,
    multiplicity_eq_zero_of_not_dvd nd,Nat.add_zero]

theorem port_stable (x : Port) (v : ℕ) :
    ∃ d : ℕ, 0<d ∧ ∀ j, reading x (v+d*j)=reading x v := by
  have pos (w : ℕ) : 0<degree x w := by dsimp [degree];omega
  obtain ⟨e,u,eqn,unit⟩ := HeightOneTernaryRefinement.factor_stride _ (pos v)
  refine ⟨3^(e+1),by positivity,?_⟩
  intro j
  have id : degree x (v+3^(e+1)*j)=3^e*(u+3*x.stride*j) := calc
    _ = degree x v + x.stride*(3^(e+1)*j) := by dsimp [degree];ring
    _ = _ := by rw [eqn,pow_succ];ring
  have step : (u+3*x.stride*j)%3≠0 := by simpa [Nat.add_mod,Nat.mul_mod] using unit
  rw [reading,reading,charge_value _ _ (pos _),charge_value _ _ (pos _),id,eqn,
      exactOrder _ _ step,exactOrder _ _ unit]

theorem finitely_many_stable (xs : List Port) (v : ℕ) :
    ∃ d : ℕ, 0<d ∧ ∀ j, xs.map (fun x => reading x (v+d*j))=xs.map (fun x=>reading x v) := by
  induction xs with
  | nil => exact ⟨1,by decide,fun _=>rfl⟩
  | cons x xs ih =>
    obtain ⟨g,pg,head⟩ := port_stable x v
    obtain ⟨h,ph,tail⟩ := ih
    refine ⟨g*h,Nat.mul_pos pg ph,?_⟩
    intro j
    have a := head (h*j)
    have b := tail (g*j)
    rw [←Nat.mul_assoc] at a
    rw [←Nat.mul_assoc,Nat.mul_comm h g] at b
    simp only [List.map_cons,a,b]

/-- Membership of the actual guarded Below-qualified failure locus in any
finite such coefficient description would discharge the original global step. -/
theorem original_of_description (xs : List Port) (flag : List ℤ → Prop)
    (identity : ∀ v, Bad v ↔ flag (xs.map (fun x=>reading x v))) : StepOn Residual4 := by
  apply OneFamilySparseTernaryPersistence.original_iff.mpr
  intro v bad
  obtain ⟨d,pd,stable⟩ := finitely_many_stable xs v
  refine ⟨v,d,pd,?_⟩
  intro j
  apply (identity _).mpr
  rw [stable j]
  exact (identity v).mp bad

#print axioms port_stable
#print axioms original_of_description
end CollatzConjecture.OneFamilySparseE4Persistence
