import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzConjecture.Row314ExactRunAddresses

/-- For X = 107 + 729u, the two signed-run exponents describe one shifted residue. -/
theorem shifted_iff (x d m h : ℕ) (positive : 0 < d) :
    (x % d = 0 ∧ (1 + x/d) % m = h) ↔ (x+d) % (d*m) = d*h := by
  have combine (hx : x%d=0) : x+d=d*(1+x/d) := by
    have split := Nat.mod_add_div x d
    rw [hx, Nat.zero_add] at split
    calc x+d = d*(x/d)+d := congrArg (·+d) split.symm
         _ = d*(1+x/d) := by ring
  constructor
  · rintro ⟨hx,hq⟩
    rw [combine hx, Nat.mul_mod_mul_left, hq]
  · intro shifted
    have dvd : d ∣ x+d := by
      refine ⟨h+m*((x+d)/(d*m)), ?_⟩
      calc x+d = (x+d)%(d*m)+(d*m)*((x+d)/(d*m)) := (Nat.mod_add_div _ _).symm
           _ = d*(h+m*((x+d)/(d*m))) := by rw [shifted]; ring
    have hx : x%d=0 := by simpa using Nat.dvd_iff_mod_eq_zero.mp dvd
    rw [combine hx, Nat.mul_mod_mul_left] at shifted
    exact ⟨hx,Nat.eq_of_mul_eq_mul_left positive shifted⟩

structure SignedRow where
  k : ℕ
  ell : ℕ
  start : ℕ
  step : ℕ
  deriving DecidableEq

abbrev d (r : SignedRow) := 2^r.k
abbrev h (r : SignedRow) := 2^r.ell

def Valid (r : SignedRow) : Prop :=
  0 < d r ∧ 0 < r.step ∧ r.start < r.step ∧
  r.step = d r * (2*h r) ∧ r.step.gcd 729=1 ∧
  (107+729*r.start+d r)%r.step=d r*h r

instance (r : SignedRow) : Decidable (Valid r) := by unfold Valid; infer_instance

/-- The first division is exact. The second residue says the next quotient has
exactly `ell` powers of two. All rows in this ledger have positive `ell`. -/
def Physical (r : SignedRow) (u : ℕ) : Prop :=
  (107+729*u) % d r = 0 ∧ (1+(107+729*u)/d r) % (2*h r)=h r

/-- Every natural cofactor in the residue has the prescribed run, and each
input in the run is assigned to that precise residue. -/
theorem address_iff {r : SignedRow} (valid : Valid r) (u : ℕ) :
    Physical r u ↔ u%r.step=r.start := by
  obtain ⟨hd,hm,hs,width,unit,centre⟩ := valid
  unfold Physical
  rw [shifted_iff _ _ _ _ hd, ←width]
  constructor
  · intro eqn
    have same : Nat.ModEq r.step (107+729*u+d r) (107+729*r.start+d r) :=
      Eq.trans eqn centre.symm
    have scaled := ((same.add_right_cancel' (d r)).add_left_cancel' 107).cancel_left_div_gcd hm
    rw [unit,Nat.div_one] at scaled
    exact Eq.trans scaled (Nat.mod_eq_of_lt hs)
  · intro value
    have same : Nat.ModEq r.step u r.start := Eq.trans value (Nat.mod_eq_of_lt hs).symm
    have s := ((same.mul_left 729).add_left 107).add_right (d r)
    exact Eq.trans s centre

/-- A theorem on every lift of the original buyer progression applies directly
at an input with the two physical valuations. -/
theorem use_progression {r : SignedRow} (valid : Valid r) {C : ℕ → Prop}
    (all : ∀ n, C (r.start+r.step*n)) {u : ℕ} (physical : Physical r u) : C u := by
  have address := (address_iff valid u).mp physical
  have eqn : r.start+r.step*(u/r.step)=u := by rw [←address];exact Nat.mod_add_div _ _
  exact eqn ▸ all (u/r.step)

#print axioms shifted_iff
#print axioms address_iff
#print axioms use_progression
end CollatzConjecture.Row314ExactRunAddresses
