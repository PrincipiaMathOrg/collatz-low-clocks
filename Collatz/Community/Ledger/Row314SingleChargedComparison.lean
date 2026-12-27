import Collatz.Community.Ledger.Row314Raw53RepresentativeCore

namespace CollatzConjecture.Row314SingleChargedComparison
open Row314Raw53RepresentativeCore (source meets_after)
open Row314RunOneSourceOriginal (stock)
open Row314SmallerTransfers (Meets)
open HeightOneJacobiChargeSeries (atCharge observed)

abbrev X (s : ℕ) := 107049617+387420489*s
abbrev Y (x : ℕ) := 2187*x-1522

theorem physical (s : ℕ) :
    shortcutStep^[24] (source s) = X s ∧
    shortcutStep^[24] (9*source s-1) = Y (X s) := by
  constructor
  · exact Row314AffineWordReplay.sound 24 273737926450 990677827584 107049617 387420489
      (by decide +kernel) s
  · have hs : 9*source s-1=2463641338049+8916100448256*s := by unfold source; omega
    have hu : Y (X s)=234117510857+847288609443*s := by unfold Y X; omega
    rw [hs,hu]
    exact Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443
      (by decide +kernel) s

/-- This integer inequality is exactly the source's strict original tariff at this degree. -/
def Affordable (x d : ℕ) : Prop := 6561*stock d+36893488147419103232*11687822 < 618970019642690137449562112*x

theorem fee_iff (s d : ℕ) : Affordable (X s) d ↔ stock d<2^65*source s := by
  unfold Affordable source X
  norm_num
  omega

def Donation (x : ℕ) : Prop := ∃ d : ℕ, 0<d ∧ d%9=1 ∧ Affordable x d ∧
  ((Meets x d ∧ Meets (Y x) (9*d-1)) ∨ (Meets x (9*d-1) ∧ Meets (Y x) d))

theorem donation_iff (s : ℕ) : Donation (X s) ↔ Row314RunOneSourceOriginalClient.Witness (source s) := by
  obtain ⟨lo,hi⟩ := physical s
  unfold Donation Row314RunOneSourceOriginalClient.Witness
  simp only [fee_iff]
  rw [←hi,←lo]
  simp only [meets_after]

def Merger (x : ℕ) : Prop := ∃ t : ℕ, shortcutStep^[t] x = shortcutStep^[t] (Y x)

theorem merger_iff (s : ℕ) : Merger (X s) ↔ OriginalPaidRayResidual.Merged (source s) := by
  obtain ⟨lo,hi⟩ := physical s
  constructor
  · rintro ⟨t,hit⟩
    exact ⟨t+24,by simpa only [Function.iterate_add_apply,lo,hi] using hit⟩
  · rintro ⟨t,hit⟩
    refine ⟨t,?_⟩
    calc
      shortcutStep^[t] (X s) = shortcutStep^[t+24] (source s) := by rw [Function.iterate_add_apply,lo]
      _ = shortcutStep^[24] (shortcutStep^[t] (source s)) := by rw [Nat.add_comm t,Function.iterate_add_apply]
      _ = shortcutStep^[24] (shortcutStep^[t] (9*source s-1)) := congrArg (shortcutStep^[24]) hit
      _ = shortcutStep^[t+24] (9*source s-1) := by rw [Nat.add_comm t,Function.iterate_add_apply]
      _ = shortcutStep^[t] (Y (X s)) := by rw [Function.iterate_add_apply,hi]

def Issued (x : ℕ) : Prop := observed (PowerSeries.coeff x (atCharge 107049617)) (3^18)
theorem issued_iff (x : ℕ) : Issued x ↔ ∃ s, x=X s := by
  unfold Issued
  rw [HeightOneJacobiChargeSeries.observed_iff]
  simpa only [pow_zero,one_mul,X, show (3:ℕ)^18=387420489 by decide +kernel] using HeightOneBuyerCoefficient.selected_iff x 107049617 0 18

/-- One charged family, independent of the signed run and its length, suffices for this entire source tube. -/
theorem full_source (funded : ∀ x, Issued x → Merger x ∨ Donation x)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*j))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*j)) := by
  apply Row314RunOneSourceOriginalClient.consume j _ inv prior
  intro h s addr phase
  rcases funded (X s) ((issued_iff _).mpr ⟨s,rfl⟩) with merged|donated
  · apply Or.inl
    apply Or.inl
    rw [addr]
    exact (merger_iff s).mp merged
  · exact Row314RunOneSourceOriginalClient.funded_of_witness addr
      (Row314RunOneSourceOriginalClient.selected_stock s) ((donation_iff s).mp donated)

#print axioms physical
#print axioms fee_iff
#print axioms donation_iff
#print axioms merger_iff
#print axioms issued_iff
#print axioms full_source
end CollatzConjecture.Row314SingleChargedComparison
