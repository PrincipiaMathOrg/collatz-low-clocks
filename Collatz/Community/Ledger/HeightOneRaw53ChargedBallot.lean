import Collatz.Community.Ledger.HeightOneRaw53PaidSubprogression
import Collatz.Community.Ledger.HeightOneBinaryDepthBudget
import Collatz.Community.Ledger.HeightOneE4DyadicPort

namespace CollatzConjecture.HeightOneRaw53ChargedBallot

open Row314Raw53NativePhases (Row rows raw)
open Row314RegisteredCarryCharts (buyer)
open HeightOneRaw53MixedBallot (exceptional)
open HeightOneBinaryDepthBudget (m depth_budget gate_budget)
open HeightOneE4DyadicPort (charge charge_selects)

private theorem cancel {D w N L K B : ℕ} (pd : 0 < D) (h : D*N ≤ w*K)
    (small : L*(w*K) ≤ D*B) : L*N ≤ B := by
  refine Nat.le_of_mul_le_mul_left ?_ pd
  calc
    D*(L*N) = L*(D*N) := by ac_rfl
    _ ≤ L*(w*K) := Nat.mul_le_mul_left _ h
    _ ≤ _ := small

private theorem rebracket (a b c e : ℕ) : a*((b*c)*e) = ((a*b)*c)*e :=
  (Nat.mul_assoc a (b*c) e).symm.trans
    (congrArg (fun x => x*e) (Nat.mul_assoc a b c).symm)

theorem fraction (s u : Row → ℕ) (odd : ∀ q ∈ rows, Odd (u q)) (d : ℕ) :
    2^1377*(exceptional s u d (m d)).card ≤ 2^(5*m d) := by
  have bound := HeightOneRaw53MixedBallot.all_weighted s u d (m d) odd
    (by unfold m; omega) (by unfold m; omega) (gate_budget d)
  refine cancel (D := 3^(3*m d)*2^(2*m d)) (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide))) bound ?_
  calc
    2^1377*((37778931862957157515264*2^d)*5^(5*m d)) =
      ((2^1377*37778931862957157515264)*2^d)*5^(5*m d) :=
        rebracket (2^1377) 37778931862957157515264 (2^d) (5^(5*m d))
    _ ≤ _ := depth_budget d

/-- The E4 charge at this positive shifted degree selects exactly a funded residue. -/
def Reads (r n x : ℕ) : Prop := padicValRat 2 (charge (2^n+x-r) n) ≤ 0

theorem reads_iff {r n : ℕ} (hr : r < 2^n) (x : ℕ) :
    Reads r n x ↔ ∃ k : ℕ, x=r+2^n*k := by
  unfold Reads
  rw [charge_selects _ _ (by omega)]
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => rw [Nat.mul_zero] at h; omega
    | succ k =>
      rw [Nat.mul_succ] at h
      exact ⟨k,by omega⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,by rw [Nat.mul_succ]; omega⟩

theorem selected_original (s u : Row → ℕ) {d r : ℕ} (hr : r < 2^(5*m d))
    (good : r ∉ exceptional s u d (m d)) (x : ℕ) (reading : Reads r (5*m d) x)
    {q : Row} (hq : q ∈ rows) {P : ℕ → Prop} (inv : Row314CriticalTransfer.Inv P)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (raw q (s q+2^d*u q*x)))) :
    ThreeLowPairRank.Q P (buyer (raw q (s q+2^d*u q*x))) := by
  obtain ⟨k,rfl⟩ := (reads_iff hr x).mp reading
  exact HeightOneRaw53PaidSubprogression.original_on_lift hq s u d (m d) r k hr good inv below

theorem funded_class (s u : Row → ℕ) (odd : ∀ q ∈ rows, Odd (u q)) (d : ℕ) :
    ∃ r < 2^(5*m d), r ∉ exceptional s u d (m d) ∧
      ∀ x : ℕ, Reads r (5*m d) x → ∀ q ∈ rows, ∀ P : ℕ → Prop,
        Row314CriticalTransfer.Inv P →
        Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q (s q+2^d*u q*x))) →
        ThreeLowPairRank.Q P (buyer (raw q (s q+2^d*u q*x))) := by
  classical
  have enough : 2*(exceptional s u d (m d)).card ≤ 2^(5*m d) :=
    (Nat.mul_le_mul_right _ (by decide +kernel : (2:ℕ) ≤ 2^1377)).trans (fraction s u odd d)
  have exists_good : ∃ r < 2^(5*m d), r ∉ exceptional s u d (m d) := by
    by_contra no
    have sub : Finset.range (2^(5*m d)) ⊆ exceptional s u d (m d) := by
      intro r hr
      exact Classical.byContradiction fun h => no ⟨r,Finset.mem_range.mp hr,h⟩
    have many := Finset.card_le_card sub
    rw [Finset.card_range] at many
    have pos : 0 < (2:ℕ)^(5*m d) := Nat.pow_pos (by decide)
    omega
  obtain ⟨r,hr,h⟩ := exists_good
  exact ⟨r,hr,h,fun x rd _ hq _ inv below => selected_original s u hr h x rd hq inv below⟩

#print axioms fraction
#print axioms reads_iff
#print axioms selected_original
#print axioms funded_class
end CollatzConjecture.HeightOneRaw53ChargedBallot
