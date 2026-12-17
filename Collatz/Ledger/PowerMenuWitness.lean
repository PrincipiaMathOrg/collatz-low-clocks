import Collatz.Ledger.PowerMenuEnd

/-!
# Forced simultaneous disagreements

Under failure, for every sufficiently large Q, every admissible menu
has arbitrarily large odd unit witnesses missing all its choices at once.
In particular all powers in a prescribed growing interval can be tested
at the same input.
-/
namespace CollatzConjecture.PowerMenu
open PowerHart
open PowerPairTransfer (Inv)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
noncomputable section
open scoped Classical
set_option maxRecDepth 54000
set_option maxHeartbeats 24000000

variable {P : ℕ → Prop} {w : Move} {x U Q m k d : ℕ} {S : Finset Move}

def Succeeds (Q : ℕ) : Prop :=
  ∀ S, Eligible Q Q.sqrt S → ∀ U, Covers ReachesOne U S →
    NoNontrivialCycle ∧ NoDivergentOrbit

theorem large : ∃ Q₀, ∀ Q ≥ Q₀, Succeeds Q := by
  obtain ⟨d,lim⟩:=exists_limit
  let m₀:=max (10^7) (fund d)
  refine ⟨m₀*m₀,fun Q h S g U hyp=>?_⟩
  have b : m₀ ≤ Q.sqrt := Nat.le_sqrt.mpr h
  have z : Q.sqrt*Q.sqrt ≤ Q := Nat.le_sqrt.mp le_rfl
  have t : Q < (Q.sqrt+1)*(Q.sqrt+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have a : Scale Q Q.sqrt :=
    ⟨(le_max_left _ _).trans b,by rwa [sq],by rw [sq];exact t.le⟩
  exact from_menu a lim ((le_max_right _ _).trans b) g hyp

theorem missed (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (f : Succeeds Q) (g : Eligible Q Q.sqrt S) (U : ℕ) :
    ∃ u, U ≤ u ∧ u%2=1 ∧ u%3≠0 ∧
      ∀ w ∈ S, ¬(ReachesOne u ↔ ReachesOne (w.target u)) := by
  by_contra h
  apply bad
  apply f S g U
  intro u p a b
  by_contra r
  exact h ⟨u,p,a,b,fun w t z=>r ⟨w,t,z⟩⟩

def multiple (q : ℕ) : Move := ⟨q,1,by decide,by decide⟩
def band (Q k : ℕ) := (Finset.range k).image (fun i=>multiple (Q+i))

theorem legal_band (h : k*10000 ≤ m) : Eligible Q m (band Q k) := by
  constructor
  · have v : (band Q k).card ≤ k := by
      unfold band
      exact Finset.card_image_le.trans (Finset.card_range k).le
    omega
  intro w j
  obtain ⟨i,t,rfl⟩:=Finset.mem_image.mp j
  have := Finset.mem_range.mp t
  exact ⟨show Q≤Q+i+m by omega,show Q+i≤Q+m by omega,
    show 1≤3^Q from one_le_pow₀ (by decide)⟩

theorem multiple_label (inv : Inv P) (o : x%2=1) (q : ℕ) :
    P (3^q*x) ↔ P ((multiple q).target x) := by
  have e : (3^q*x)%2=1 := by rw [Nat.mul_mod,Arm.pow_odd,o]
  rw [Move.target,multiple,pow_succ',Nat.mul_assoc,Nat.add_comm _ 1]
  exact PowerRayTernary.oddStep inv e

theorem band_failure (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (f : Succeeds Q) (h : k*10000 ≤ Q.sqrt) (U : ℕ) :
    ∃ u, U ≤ u ∧ u%2=1 ∧ u%3≠0 ∧
      ∀ i < k, ¬(ReachesOne u ↔ ReachesOne (3^(Q+i)*u)) := by
  obtain ⟨u,p,a,b,c⟩:=missed bad f (legal_band h) U
  exact ⟨u,p,a,b,fun i t r=>c _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr t,rfl⟩)
    (r.trans (multiple_label invariant a _))⟩

theorem opposite (bad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) :
    ∃ Q₀, ∀ Q ≥ Q₀, ∀ U, ∃ u, U ≤ u ∧ u%2=1 ∧ u%3≠0 ∧
      ∀ i < Q.sqrt/10000, ¬(ReachesOne u ↔ ReachesOne (3^(Q+i)*u)) := by
  obtain ⟨Q₀,f⟩:=large
  exact ⟨Q₀,fun Q h U=>band_failure bad (f Q h) (Nat.div_mul_le_self _ _) U⟩

#print axioms large
#print axioms missed
#print axioms legal_band
#print axioms multiple_label
#print axioms band_failure
#print axioms opposite
end
end CollatzConjecture.PowerMenu
