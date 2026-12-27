import Collatz.Community.Ledger.HeightOneRaw53MixedBallot
import Collatz.Community.Ledger.HeightOnePermanentOriginalBuyers

namespace CollatzConjecture.HeightOneRaw53PaidSubprogression

open Finset FullHorizonOccupancy
open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)
open HeightOneRaw53MixedBallot (endpoint fee residueSet exceptional)
open private slope from Collatz.Community.Ledger.HeightOneRaw53MixedBallot

private theorem periodic (upper : Bool) {q : Row} (hq : q ∈ rows) (s d u t n k : ℕ) :
    prefixPass (HeightOnePrefixCount.g (fee upper)) n
      (endpoint upper (buyer (raw q (s + 2^d*u*(t+2^n*k))))) =
    prefixPass (HeightOnePrefixCount.g (fee upper)) n
      (endpoint upper (buyer (raw q (s + 2^d*u*t)))) := by
  have step : endpoint upper (buyer (raw q (s+2^d*u*(t+2^n*k)))) =
      endpoint upper (buyer (raw q (s+2^d*u*t))) +
      2^n * ((2^(q.1+8+d)*(3^(if upper then 23 else 21)*u))*k) := by
    rw [slope upper hq s d u (t+2^n*k), slope upper hq s d u t]
    ring
  rw [step]
  exact HeightOneAffineBallot.prefixPass_period _ (le_refl n) _ _

theorem original_on_lift {q : Row} (hq : q ∈ rows) (s u : Row → ℕ) (d m t k : ℕ)
    (lt : t < 2^(5*m)) (good : t ∉ exceptional s u d m)
    {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (raw q (s q + 2^d*u q*(t+2^(5*m)*k))))) :
    ThreeLowPairRank.Q P (buyer (raw q (s q + 2^d*u q*(t+2^(5*m)*k)))) := by
  let b := buyer (raw q (s q + 2^d*u q*(t+2^(5*m)*k)))
  have valid : Row314CriticalTransfer.Valid b := by
    change 0 < 82+576*_ ∧ (82+576*_)%9=1
    constructor <;> omega
  have excludes (upper : Bool) :
      prefixPass (HeightOnePrefixCount.g (fee upper)) (5*m) (endpoint upper b) ≠ true := by
    intro yes
    have hits := (periodic upper hq (s q) d (u q) t (5*m) k).symm.trans yes
    apply good
    apply (HeightOneRaw53MixedBallot.member s u d m t).mpr
    refine ⟨q, hq, ?_⟩
    cases upper with
    | false => exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, hits⟩)
    | true => exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, hits⟩)
  apply HeightOnePermanentOriginalBuyers.three_original inv valid prior
  rintro (lo | hi)
  · exact excludes false (lo (5*m))
  · exact excludes true (hi (5*m))

theorem common_residue (s u : Row → ℕ) (d m : ℕ)
    (bound : 2*(exceptional s u d m).card ≤ 2^(5*m)) :
    ∃ t < 2^(5*m), ∀ q ∈ rows, ∀ k, ∀ P : ℕ → Prop,
      Row314CriticalTransfer.Inv P →
      Row314CommonRank.Below Row314CriticalOriginal.old P
        (buyer (raw q (s q + 2^d*u q*(t+2^(5*m)*k)))) →
      ThreeLowPairRank.Q P (buyer (raw q (s q + 2^d*u q*(t+2^(5*m)*k)))) := by
  classical
  have avail : ∃ t < 2^(5*m), t ∉ exceptional s u d m := by
    by_contra no
    have all : range (2^(5*m)) ⊆ exceptional s u d m := by
      intro t ht
      exact Classical.byContradiction (fun miss => no ⟨t, Finset.mem_range.mp ht, miss⟩)
    have cnt := Finset.card_le_card all
    rw [Finset.card_range] at cnt
    have pos : 0 < (2:ℕ)^(5*m) := Nat.pow_pos (by decide)
    omega
  obtain ⟨t, ht, good⟩ := avail
  exact ⟨t, ht, fun q hq k _ inv prior => original_on_lift hq s u d m t k ht good inv prior⟩

#print axioms original_on_lift
#print axioms common_residue
end CollatzConjecture.HeightOneRaw53PaidSubprogression
