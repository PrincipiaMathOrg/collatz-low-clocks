import Collatz.Community.Ledger.FiveBidderBounds
import Collatz.Community.Ledger.Row314SharperInterval

/-!
# The paid interval after all five transfers

Use strict order between a stay and every possible rival. Only the
five physical expansion factors enter this calculation. At the base
use the even-cover bound in Row314SharperInterval.
-/
namespace CollatzConjecture.FiveBidderInterval
open PowerOfferPriceCases (Eligible price)
open Row314SharperInterval (A Capped)
open Row314CommonRank (Below)
open FiveBidderBounds (Gate pick cost half c1 c2 c3 c4 finalCost)
open private from_rank from Collatz.Community.Ledger.Row314SharperInterval
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private tariff from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private ceiling from Collatz.Community.Ledger.PowerOfferPriceCases
open private chosen from Collatz.Community.Ledger.FiveBidderBounds
set_option maxHeartbeats 35000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

theorem capped : Capped price := by
  intro x
  exact (ceiling Eligible x).trans (Nat.mul_le_mul_left _
    (ThreeRow314Price.weight_le (L:=ThreeRow224Closed.scale)
      (price:=Row314TwoFamilyIndependentPointed.fee)
      (multiplier:=Row314SharperInterval.multiplier) tariff.bounded x))

theorem price_bound {x : ℕ} (p : 0 < x) : price x < 2^2121*x := by
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right
    (show A*152 < 2^2121 by decide +kernel) p)
  apply from_rank capped
  unfold TriplingNineStackedThree.rank
  split
  · exact Nat.mul_le_mul_right x ((rank_cap x).trans (Nat.le_mul_of_pos_right _ (by decide : 0<152)))
  exact (Nat.mul_assoc ..).symm.le

/-- At every physical buyer on the row, this much separation forces
    strict cost order against any helper. -/
def Ordered (C : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ ⦃x y : ℕ⦄, y%288 = 82 → 2^k*price x < y → C x < C y

private theorem start : Ordered price 0 := by
  intro x y row h
  have e := FiveBidderBounds.base_price y row
  rw [pow_zero,one_mul] at h
  simpa only [one_mul,pow_one] using lt_of_lt_of_le (show price x < 1*y^1 by simpa using h) e

private theorem advance {C : ℕ → ℕ} {k f s : ℕ} (G : Gate f)
    (big : 2 ≤ 2^s) (ih : Ordered C k) : Ordered (cost G s C) (f+k) := by
  intro x y row h
  rw [pow_add,Nat.mul_assoc] at h
  have strict : pick G s C x < pick G s C y := by
    apply lt_of_le_of_lt (FiveBidderBounds.ceiling G s C x)
    rcases chosen G s C y with stay | ⟨v,o,eq⟩
    · rw [stay]
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      apply ih row
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h
    obtain ⟨rv,lim⟩ := G.guard o.2.1
    have lt := ih (x:=x) rv (Nat.lt_of_mul_lt_mul_left (h.trans lim))
    have jump := Nat.mul_le_mul_left (2^s) (show C x+1 ≤ C v from lt)
    rw [Nat.mul_add,Nat.mul_one] at jump
    rw [eq]
    omega
  unfold cost
  let a := pick G s C x
  let z := pick G s C y
  change a^2 + min x a < z^2 + min y z
  have b := Nat.pow_le_pow_left (show a+1 ≤ z from strict) 2
  rw [show (a+1)^2=a^2+2*a+1 by ring] at b
  have := min_le_right x a
  omega

variable (B : Gate 68) (G : Gate 87) (D : Gate 84) (E : Gate 88)

theorem five : Ordered (finalCost B G D E) 381 := by
  have one : Ordered c1 54 := advance (s:=72) half (by decide) start
  have two : Ordered (c2 B) 122 := advance (s:=128) B (by decide) one
  have three : Ordered (c3 B G) 209 := advance (s:=128) G (by decide) two
  have four : Ordered (c4 B G D) 293 := advance (s:=128) D (by decide) three
  exact advance (s:=128) E (by decide) four

variable {P : ℕ → Prop} {d N x y : ℕ}

theorem gap {c y : ℕ} (row : y%288=82) (h : 2^381*price c ≤ y) :
    finalCost B G D E c < finalCost B G D E y := by
  apply five B G D E row
  rw [show (2:ℕ)^381=4*2^379 by decide, Nat.mul_assoc] at h ⊢
  omega

theorem strict {c : ℕ} (row : d%288=82) (room : 2^2502*c ≤ d) :
    finalCost B G D E c < finalCost B G D E d := by
  apply gap B G D E row
  have ub := Nat.mul_le_mul_left (2^381) (Row314SharperInterval.global_price capped c)
  rw [← Nat.mul_assoc,← pow_add] at ub
  exact ub.trans room

theorem interval (inv : ∀ n, P n ↔ P (shortcutStep n))
    (row : d%288=82) (low : Below (finalCost B G D E) P d)
    (room : 2^2512*N ≤ d) : ∀ x, 0 < x → x ≤ N → (P x ↔ P 1) := by
  apply Row314SharperInterval.interval capped inv (B:=A*(196609*N)) le_rfl
  intro c pc rc cheap
  apply low c pc rc
  apply five B G D E row
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left cheap (Nat.two_pow_pos 381))
  apply le_trans _ room
  rw [← Nat.mul_assoc A,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right N (by decide +kernel)

theorem pay_two (inv : ∀ n, P n ↔ P (shortcutStep n))
    (row : d%288=82) (low : Below (finalCost B G D E) P d)
    (left : ∃ i u, shortcutStep^[i] x = u ∧ 0 < u ∧ 2^2512*u ≤ d)
    (right : ∃ j v, shortcutStep^[j] y = v ∧ 0 < v ∧ 2^2512*v ≤ d) : P x ↔ P y := by
  have line (m k : ℕ) : P m ↔ P (shortcutStep^[k] m) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨i,u,a,b,c⟩ := left
  obtain ⟨j,v,e,f,g⟩ := right
  have l := line x i
  have r := line y j
  rw [a] at l
  rw [e] at r
  exact (l.trans (interval B G D E inv row low c u b le_rfl)).trans
    (r.trans (interval B G D E inv row low g v f le_rfl)).symm

#print axioms capped
#print axioms price_bound
#print axioms five
#print axioms gap
#print axioms strict
#print axioms interval
#print axioms pay_two
end CollatzConjecture.FiveBidderInterval
