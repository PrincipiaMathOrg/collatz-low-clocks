import Collatz.Community.Ledger.Row314GuardedSeedReachability
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.Row314SourceCounterexample

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314PositiveSeedNeighborhoods (Family)

theorem source_even {h : ℕ} (source : Source h) : h%2=0 := by
  have row := (Row314CostedPointed.only_height_one source.callback).1
  change (82+288*h)%576=82 at row
  omega

theorem source_family {h : ℕ} (source : Source h) : Family h :=
  Or.inl (source_even source)

/-- Every literal residual Source conflicts with convergence of its two
positive arms, irrespective of the later purchase and funded fields. -/
theorem source_not_both_reach {h : ℕ} (source : Source h) :
    ¬(ReachesOne (parent h) ∧ ReachesOne (9*parent h-1)) :=
  Row314GuardedSeedReachability.not_both_reach_of_source (source_family source) source

theorem counterexample_of_source {h : ℕ} (source : Source h) :
    (0<parent h ∧ ¬ReachesOne (parent h)) ∨
      (0<9*parent h-1 ∧ ¬ReachesOne (9*parent h-1)) := by
  by_cases lo : ReachesOne (parent h)
  · right
    exact ⟨by unfold parent; omega, fun hi => source_not_both_reach source ⟨lo,hi⟩⟩
  · exact Or.inl ⟨by unfold parent; omega,lo⟩

/-- The two original open steps are equivalent to the emptiness of the
literal residual Source predicate at all indices. -/
theorem open_steps_iff_no_source :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ h, ¬Source h := by
  constructor
  · rintro ⟨cycle,divergence⟩ h source
    have lo : ReachesOne (parent h) :=
      collatz_of_open_steps cycle divergence _ (by unfold parent; omega)
    have hi : ReachesOne (9*parent h-1) :=
      collatz_of_open_steps cycle divergence _ (by unfold parent; omega)
    exact source_not_both_reach source ⟨lo,hi⟩
  · intro empty
    exact Row314Ray40ThreeGates.open_steps_iff.mpr fun h source => (empty h source).elim

theorem exists_source_iff_counterexample :
    (∃ h, Source h) ↔ ∃ n, 0<n ∧ ¬ReachesOne n := by
  constructor
  · rintro ⟨h,source⟩
    rcases counterexample_of_source source with low|high
    · exact ⟨_,low⟩
    · exact ⟨_,high⟩
  · rintro ⟨n,pos,fail⟩
    by_contra absent
    have empty : ∀ h, ¬Source h := fun h source => absent ⟨h,source⟩
    obtain ⟨cycle,divergence⟩ := open_steps_iff_no_source.mpr empty
    exact fail (collatz_of_open_steps cycle divergence n pos)

theorem open_steps_iff_reach_on_support {S : ℕ → Prop}
    (supports : ∀ {h}, Source h → S h) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, S h → ReachesOne (parent h) ∧ ReachesOne (9*parent h-1) := by
  constructor
  · rintro ⟨cycle,divergence⟩ h _
    exact ⟨collatz_of_open_steps cycle divergence _ (by unfold parent; omega),
      collatz_of_open_steps cycle divergence _ (by unfold parent; omega)⟩
  · intro reaches
    apply open_steps_iff_no_source.mpr
    intro h source
    exact source_not_both_reach source (reaches h (supports source))

def HeightOneArms : Prop :=
  ∀ t : ℕ, ReachesOne (82+576*t) ∧ ReachesOne (737+5184*t)

/-- The two fixed physical progressions themselves suffice. This target
does not quantify over prices or surviving certificates. -/
theorem open_steps_iff_height_one_arms :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ HeightOneArms := by
  constructor
  · rintro ⟨cycle,divergence⟩ t
    exact ⟨collatz_of_open_steps cycle divergence _ (by omega),
      collatz_of_open_steps cycle divergence _ (by omega)⟩
  · intro converges
    apply (open_steps_iff_reach_on_support (S:=fun h => h%2=0) source_even).mpr
    intro h even
    obtain ⟨t,eq⟩ := Nat.dvd_of_mod_eq_zero even
    have addr : parent h=82+576*t := by
      rw [eq]
      unfold parent
      ring
    have upper : 9*parent h-1=737+5184*t := by rw [addr]; omega
    rw [upper,addr]
    exact converges t

#print axioms source_even
#print axioms source_family
#print axioms source_not_both_reach
#print axioms counterexample_of_source
#print axioms open_steps_iff_no_source
#print axioms exists_source_iff_counterexample
#print axioms open_steps_iff_reach_on_support
#print axioms open_steps_iff_height_one_arms
end CollatzConjecture.Row314SourceCounterexample
