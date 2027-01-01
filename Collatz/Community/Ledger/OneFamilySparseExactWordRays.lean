import Collatz.Community.Ledger.OneFamilySparse2828PairedCentres
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.OneFamilySparseExactWordRays
open OneFamilySparse2828PairedCentres (slope offset Valid)
open HeightOneJacobiChargeSeries (observed atCharge)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

/-- Number of odd departures, including the initial true step. -/
def oddCount : List Bool → ℕ
  | [] => 0
  | false :: w => oddCount w
  | true :: w => oddCount w + 1

theorem slope_eq (w : List Bool) : slope w = 3^(oddCount w) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [OneFamilySparse2828PairedCentres.slope,oddCount,ih,pow_succ,Nat.mul_comm]

def exponent (l u : List Bool) : ℕ :=
  max (oddCount (true::l)) (oddCount (true::u) - 2)

def period (l u : List Bool) : ℕ := 3^(exponent l u)

/-- The actual arithmetic checks at the two literal Sparse ports. -/
def Retained (l u : List Bool) (b : ℕ) : Prop :=
  0<b ∧ Valid (true::l) b 1 ∧ Valid (true::u) (9*b-1) 9

instance (l u : List Bool) (b : ℕ) : Decidable (Retained l u b) := by
  unfold Retained Valid
  infer_instance

private theorem gap_add (w : List Bool) (a t : ℕ)
    (le : offset w ≤ 2^w.length*(a+1)) :
    2^w.length*(a+t+1) - offset w =
    (2^w.length*(a+1) - offset w) + 2^w.length*t := by
  rw [show 2^w.length*(a+t+1)=2^w.length*(a+1)+2^w.length*t by ring]
  omega

private theorem valid_shift (w : List Bool) (a t f : ℕ) (known : Valid w a f) :
    Valid w (a+t) f ↔ slope w ∣ t := by
  obtain ⟨gap,base,fee⟩ := known
  have cmp := gap_add w a t gap.le
  have cp : (slope w).Coprime (2^w.length) := by
    rw [slope_eq]
    exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  constructor
  · intro yes
    have d := yes.2.1
    rw [cmp] at d
    apply cp.dvd_of_dvd_mul_left
    have ds := Nat.dvd_sub d base
    simpa using ds
  · intro d
    refine ⟨?_,?_,fee⟩
    · have : 2^w.length*(a+1) ≤ 2^w.length*(a+t+1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [cmp]
      exact dvd_add base (dvd_mul_of_dvd_right d _)

private theorem nine_cancel (p t : ℕ) : 3^p ∣ 9*t ↔ 3^(p-2) ∣ t := by
  match p with
  | 0 => simp
  | 1 =>
    simp only [pow_one, show (1:ℕ)-2=0 by decide, pow_zero, one_dvd, iff_true]
    exact ⟨3*t,by ring⟩
  | n+2 =>
    rw [show (3:ℕ)^(n+2)=9*3^n by rw [pow_add]; ring, Nat.add_sub_cancel]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide), Nat.mul_dvd_mul_left _⟩

private theorem both_powers (a b t : ℕ) :
    (3^a ∣ t ∧ 3^b ∣ t) ↔ 3^(max a b) ∣ t := by
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact ⟨And.right,fun d => ⟨(pow_dvd_pow 3 h).trans d,d⟩⟩
  · rw [max_eq_left h]
    exact ⟨And.left,fun d => ⟨d,(pow_dvd_pow 3 h).trans d⟩⟩

/-- The first positive step along the word pair has this exact period. -/
theorem offset_iff (l u : List Bool) {b : ℕ} (ok : Retained l u b) (t : ℕ) :
    Retained l u (b+t) ↔ period l u ∣ t := by
  obtain ⟨pos,lower,upper⟩ := ok
  have hup : 9*(b+t)-1 = (9*b-1)+9*t := by omega
  unfold Retained period exponent
  rw [hup,valid_shift _ _ _ _ lower,valid_shift _ _ _ _ upper,
      slope_eq,slope_eq,nine_cancel,←both_powers]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

theorem least_ray (l u : List Bool) (nonempty : ∃ b, Retained l u b) :
    Retained l u (Nat.find nonempty) ∧
    (∀ B, Retained l u B ↔ ∃ j, B=Nat.find nonempty+period l u*j) := by
  have first := Nat.find_spec nonempty
  refine ⟨first,?_⟩
  intro B
  constructor
  · intro h
    have bound := Nat.find_min' nonempty h
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le bound
    have d := (offset_iff l u first t).mp (ht ▸ h)
    obtain ⟨j,hj⟩ := d
    exact ⟨j,by rw [ht,hj]⟩
  · rintro ⟨j,rfl⟩
    exact (offset_iff l u first _).2 (dvd_mul_right _ _)

/-- The two true-initial words yield the empty set or exactly one ternary ray. -/
theorem classification (l u : List Bool) :
    (∀ B, ¬ Retained l u B) ∨
    ∃ r, Retained l u r ∧ ∀ B, Retained l u B ↔ ∃ j, B=r+period l u*j := by
  by_cases ex : ∃ b, Retained l u b
  · exact Or.inr ⟨Nat.find ex,least_ray l u ex⟩
  · exact Or.inl fun b hb => ex ⟨b,hb⟩

def Reading (l u : List Bool) (first B : ℕ) : Prop :=
  observed (PowerSeries.coeff B (atCharge first)) (period l u)

private theorem read_iff (l u : List Bool) (r B : ℕ) :
    Reading l u r B ↔ ∃ j, B=r+period l u*j := by
  unfold Reading period
  rw [HeightOneJacobiChargeSeries.observed_iff]
  simpa using HeightOneBuyerCoefficient.selected_iff B r 0 (exponent l u)

theorem coefficient_support (l u : List Bool) (ex : ∃ b, Retained l u b) (B : ℕ) :
    Reading l u (Nat.find ex) B ↔ Retained l u B :=
  (read_iff l u _ B).trans ((least_ray l u ex).2 B).symm

theorem original (l u : List Bool) {B : ℕ} (ok : Retained l u B) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) : Q P B :=
  OneFamilySparse2828PairedCentres.original inv B l u below ok.2.1 ok.2.2

theorem coefficient_original (l u : List Bool) (ex : ∃ b, Retained l u b) {B : ℕ}
    (tag : Reading l u (Nat.find ex) B) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P B) : Q P B :=
  original l u ((coefficient_support l u ex B).mp tag) inv below

theorem remaining_iff (l u : List Bool) (ex : ∃ b, Retained l u b) :
    StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧ ¬ Reading l u (Nat.find ex) B) := by
  constructor
  · intro all P inv B pos S hf below
    exact all P inv B pos S hf.1 below
  · intro rest P inv B pos S hf below
    by_cases tag : Reading l u (Nat.find ex) B
    · exact coefficient_original l u ex tag inv below
    · exact rest P inv B pos S ⟨hf,tag⟩ below

#print axioms classification
#print axioms coefficient_support
#print axioms coefficient_original
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseExactWordRays
