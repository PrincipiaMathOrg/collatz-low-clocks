import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.RayOddChartFull

/-! Receipt constructors for the helpers of the exact-depth-24 H1 ray cover (n-a2b41a16b0),
mirroring `RayOddChartStock` with the buyer `B24 z = 115384843080080722+2495937495082991616*z`.
`Ready a s`: for every `z`, the helper value `c = a+s*z` is a `Floor LowDonors` cell with
`c%2304 = 2098`, is not `Raised`, and `c < 2^30 * B24 z`. -/
namespace CollatzConjecture.B24ChartStock
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def buyer (z : ℕ) := 115384843080080722+2495937495082991616*z
def Ready (a s : ℕ) : Prop :=
  ∀ z, let c := a+s*z
       Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*buyer z

def ordinary (a s : ℕ) : Prop :=
  a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧
  a<2^30*115384843080080722 ∧ s≤2^30*2495937495082991616
instance (a s : ℕ) : Decidable (ordinary a s) := by unfold ordinary;infer_instance

theorem admitFloor {a s : ℕ} (ok : ordinary a s)
    (f : ∀ z, Floor LowDonors (a+s*z)) : Ready a s := by
  obtain ⟨five,step,nr,l,r⟩:=ok
  intro z
  have mul : (s*z)%9437184=0 := by rw [Nat.mul_mod,step];simp
  have lt : a+s*z<2^30*buyer z := by
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  exact ⟨f z,by omega,by unfold Row314OwnThreeFourFive.Raised;omega,lt⟩

theorem interior {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (ok : ordinary a s)
    (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

/-- `a + s*z` written on the gate `c + g*t`, with `t = (a-c)/g + (s/g)*z`. -/
theorem split_aff {a s c g : ℕ} (h0 : c ≤ a) (h1 : (a-c)%g=0) (h2 : s%g=0) (z : ℕ) :
    a+s*z = c+g*((a-c)/g+(s/g)*z) := by
  have e1 : g*((a-c)/g) = a-c := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
  have e2 : g*(s/g) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
  have e3 : g*((a-c)/g+(s/g)*z) = (a-c)+s*z := by
    rw [Nat.mul_add, e1, ← Nat.mul_assoc, e2]
  rw [e3]
  omega

/-- Called receipt: the helper lies on a cheap gate of a `Paired` caller whose matching caller
value lies on a companion `Foot` gate. The gate parameters are computed from `a` and `s`. -/
theorem called {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (book : CompanionBook ts) (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (a s : ℕ) (ok : ordinary a s)
    (eq : gs[i].form.constant ≤ a ∧ (a-gs[i].form.constant)%gs[i].form.slope=0 ∧
      s%gs[i].form.slope=0 ∧
      (f.constant+f.slope*((a-gs[i].form.constant)/gs[i].form.slope))%ts[j].form.slope =
        ts[j].form.constant%ts[j].form.slope ∧
      (f.slope*(s/gs[i].form.slope))%ts[j].form.slope=0) : Ready a s := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := eq
  apply admitFloor ok
  intro z
  refine .inl (.inl ⟨f,gs,pair,gs[i],List.getElem_mem _,
    (a-gs[i].form.constant)/gs[i].form.slope+(s/gs[i].form.slope)*z,?_,?_⟩)
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact RayOddChartStock.companion book j hj _ _ ⟨h3,h4⟩ z
  · unfold value
    exact split_aff h0 h1 h2 z

/-- Direct receipt on a literal `Row314DirectSupport.Donors` gate `c + g*t`. -/
theorem direct {c g : ℕ} (gate : ∀ t, Row314DirectSupport.Donors (c+g*t)) (a s : ℕ)
    (ok : ordinary a s) (eq : c ≤ a ∧ (a-c)%g=0 ∧ s%g=0) : Ready a s := by
  obtain ⟨h0,h1,h2⟩ := eq
  apply admitFloor ok
  intro z
  rw [split_aff h0 h1 h2 z]
  exact .inl (.inr (.inr (.inl (gate _))))

#print axioms interior
#print axioms called
#print axioms direct
end CollatzConjecture.B24ChartStock
