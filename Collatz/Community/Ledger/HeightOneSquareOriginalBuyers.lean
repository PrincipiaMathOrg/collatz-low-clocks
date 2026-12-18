import Collatz.Community.Ledger.HeightOneOriginalWindowCount
import Collatz.Community.Ledger.HeightOneSquareWindow
import Collatz.Community.Ledger.HeightOneAffineSquare

namespace CollatzConjecture.HeightOneSquareOriginalBuyers

open Finset FullHorizonOccupancy HeightOneDenseOriginalBuyers
open HeightOneWalletBallot (gate)
open private pass_larger from Collatz.Community.Ledger.HeightOneOriginalWindowCount

def passing (C n a d u : ℕ) : Finset ℕ :=
  (range (2^n)).filter (fun t => prefixPass (gate C) n (a+2^d*u*t)=true)

/-- The single numerical input is the affine count on a full dyadic period. -/
def Moment : Prop := ∀ C n a d u : ℕ, 0 < C → 0 < n → d ≤ n → Odd u →
  450^n*(passing C n a d u).card^2 ≤ C*(2^d)^2*1681^n

private theorem moment : Moment := by
  intro C n a d u hc hn hd hu
  exact HeightOneAffineSquare.affine_square hn hc hd hu

private theorem smaller {F G b : ℕ} (le : G ≤ F)
    (h : HeightOnePermanentBallot.surviving G b) :
    HeightOnePermanentBallot.surviving F b := by
  rcases h with h | h
  · exact Or.inl (fun n => pass_larger le n _ (h n))
  · exact Or.inr (fun n => pass_larger (Nat.mul_le_mul_left 9 le) n _ (h n))

/-- The integer bound holds on every finite window, for every odd part of its stride. -/
theorem count {F N a d u : ℕ} (positive : 0 < F) (odd : Odd u)
    (bad : Finset ℕ) (fails : ∀ t ∈ bad, t < N ∧
      HeightOnePermanentBallot.surviving F (1+(a+2^d*u*t))) :
    bad.card^42 ≤ (16*F*(2^d)^2)^21*(2*N)^40 := by
  have sub : bad ⊆ range N := fun t ht => mem_range.mpr (fails t ht).1
  apply HeightOneSquareWindow.power positive (by simpa only [card_range] using card_le_card sub)
  intro n hn fits depth
  let L := passing F n (1+a) d u
  let U := passing (9*F) n (8+9*a) d (9*u)
  have inc : bad ⊆ L ∪ U := by
    intro t ht
    obtain ⟨lt, hlo | hhi⟩ := fails t ht
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_range.mpr (lt.trans_le fits),by
        simpa only [Nat.add_assoc] using hlo n⟩
    · apply mem_union_right
      have addr : 9*(1+(a+2^d*u*t))-1=(8+9*a)+2^d*(9*u)*t := by
        rw [show 9*(1+(a+2^d*u*t))=9+9*a+2^d*(9*u)*t by ring]
        omega
      exact mem_filter.mpr ⟨mem_range.mpr (lt.trans_le fits),by simpa only [addr] using hhi n⟩
  have lo := moment F n (1+a) d u positive hn depth odd
  have up := moment (9*F) n (8+9*a) d (9*u) (Nat.mul_pos (by decide) positive) hn depth
    ((show Odd (9:ℕ) from ⟨4,rfl⟩).mul odd)
  let B := F*(2^d)^2*1681^n
  have hi : 450^n*U.card^2 ≤ 9*B := up.trans_eq (by dsimp [B]; ac_rfl)
  have all := HeightOneSquareWindow.arms ((card_le_card inc).trans (card_union_le ..)) lo hi
  exact all.trans_eq (by ac_rfl)

def sparsePaid (z : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (1+z) →
    TriplingOneFamilySparseRequests.Q P (1+z)

theorem sparse {a d u N : ℕ} (odd : Odd u) (bad : Finset ℕ)
    (fails : ∀ t ∈ bad, t < N ∧ ¬ sparsePaid (a+2^d*u*t)) :
    bad.card^42 ≤ (16*196609*(2^d)^2)^21*(2*N)^40 := by
  apply count (by decide) odd bad
  intro t ht
  refine ⟨(fails t ht).1,?_⟩
  by_contra out
  exact (fails t ht).2 (fun _ inv below =>
    HeightOnePermanentOriginalBuyers.sparse_original inv (by omega) below out)

theorem joint {a d u N : ℕ} (odd : Odd u) (bad : Finset ℕ)
    (fails : ∀ t ∈ bad, t < N ∧ ¬ Paid (a+2^d*u*t)) :
    bad.card^42 ≤ (16*(2^2131)*(2^d)^2)^21*(2*N)^40 := by
  apply count (Nat.pow_pos (by decide)) odd bad
  intro t ht
  refine ⟨(fails t ht).1,?_⟩
  by_contra out
  have cheap : ¬ HeightOnePermanentBallot.surviving 196609 (1+(a+2^d*u*t)) :=
    fun h => out (smaller (by decide +kernel : 196609 ≤ 2^2131) h)
  exact (fails t ht).2 ⟨fun _ inv valid below =>
    HeightOnePermanentOriginalBuyers.three_original inv valid below out,fun _ inv below =>
    HeightOnePermanentOriginalBuyers.sparse_original inv (by omega) below cheap⟩

theorem transfer {a d u N : ℕ} {target : Prop} (odd : Odd u)
    (buyers : Finset ℕ) (window : ∀ t ∈ buyers, t < N)
    (many : (16*(2^2131)*(2^d)^2)^21*(2*N)^40 < buyers.card^42)
    (use : ∀ t ∈ buyers, Paid (a+2^d*u*t) → target) : target := by
  by_contra miss
  exact (Nat.not_lt_of_ge (joint odd buyers
    (fun t ht => ⟨window t ht,fun paid => miss (use t ht paid)⟩))) many

#print axioms count
#print axioms sparse
#print axioms joint
#print axioms transfer
end CollatzConjecture.HeightOneSquareOriginalBuyers
