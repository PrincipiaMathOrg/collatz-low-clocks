import Collatz.Community.Ledger.Row314TowerZero
import Collatz.Community.Ledger.Row314Physical224

namespace CollatzConjecture.Row314Local314
open TriplingNineStackedThree (Bottom rank weight tier)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open ThreeRow314Price (at_open314 at_protected)
open Row314CommonRank (Below)
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
set_option maxRecDepth 70000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {b c H m : ℕ}

theorem positive (p : 0 < c) : 0 < ThreeRow303Closed.weight c := by
  classical
  by_cases bot : Bottom c
  · exact p.trans_le (floor_old bot)
  have w : 0 < weight (tier c) := by
    unfold tier
    split_ifs <;> decide
  have r : 0 < rank c := by
    unfold rank
    split
    · exact Nat.mul_pos w p
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) p)
  have f : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget c := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  unfold ThreeRow303Closed.weight ThreeLowPairRank.W
  rw [off_price c bot]
  exact Nat.mul_pos f (Nat.mul_pos (by decide +kernel : 0 < cap) r)

theorem isolated (p : 0 < c) (off : ¬(Live c ∧ c%288=82)) :
    H+1 ≤ Row224FourHeights.weight (H+1) c := by
  classical
  have grow : ∀ j : ℕ, 1 ≤ j → H+1 ≤ (H+1)^j := by
    intro j lo
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < H+1) lo
  by_cases live : Live c
  · rw [Row224FourHeights.weight,ThreeRow224Price.at_live live]
    have e : c%288 ≠ 82 := fun hit => off ⟨live,hit⟩
    have l : 1 ≤ Row224FourHeights.grade c := by
      unfold Row224FourHeights.grade
      rw [if_neg e]
      split_ifs <;> decide
    exact (grow _ l).trans (Nat.le_mul_of_pos_right _ p)
  rw [Row224FourHeights.weight,ThreeRow224Price.W,if_neg live]
  exact (grow 4 (by decide)).trans (Nat.le_mul_of_pos_right _ (positive p))

abbrev Stock (f : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :=
  ∀ c, Live c → c%288=82 → f c*c < f b*b → Q P c

/-- The free row parameter exceeds the whole local budget. Every call
of an earlier replay must therefore be to another live row-314 ticket. -/
theorem restrict {f : ℕ → ℕ} (live : Live b) (row : b%288=82) (mp : 0 < m)
    (s : Stock f P b) : Below (ThreeRow314Price.weight (f b*b+1) f m) P b := by
  intro c p _ lt
  rw [at_open314 live row] at lt
  by_cases ok : Live c ∧ c%288=82
  · rw [at_open314 ok.1 ok.2] at lt
    exact s c ok.1 ok.2 lt
  rw [at_protected ok] at lt
  have low := (isolated (H:=f b*b) p ok).trans (Nat.le_mul_of_pos_left _ mp)
  exact False.elim (lt.not_ge (Nat.le_trans (Nat.le_succ _) low))

theorem iterate {f : ℕ → ℕ} {M : ℕ}
    (step : ∀ b, Live b → b%288=82 → f b*b < M → Stock f P b → Q P b)
    (live : Live b) (row : b%288=82) (room : f b*b < M) : Q P b := by
  suffices go : ∀ k c, f c*c=k → Live c → c%288=82 → k < M → Q P c from
    go _ b rfl live row room
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c eq act tag lt
    subst k
    refine step c act tag lt ?_
    intro d l r small
    exact ih _ small d rfl l r (small.trans lt)

#print axioms positive
#print axioms isolated
#print axioms restrict
#print axioms iterate
end CollatzConjecture.Row314Local314
