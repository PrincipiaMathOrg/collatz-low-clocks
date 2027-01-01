import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.Row314Ray29OneOdd
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.Row314SignBudget

namespace CollatzConjecture.Row314MergedTernaryWallet

open Function
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314Ray29OneOdd (lower upper head)
open OneFamilyChainEndToEnd (V)
set_option exponentiation.threshold 8192
set_option maxRecDepth 12000

open private as_iterate from Collatz.Community.Ledger.Row314Ray29OneOdd

open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-- All physical height-one payers for the original CrossedFloor rank. -/
abbrev buyer (t : ℕ) := 82+576*t

private theorem old_floor (t : ℕ) : buyer t ≤ old (buyer t) := by
  classical
  have addr : buyer t = Row314CommonRank.parent (2*t) := by
    change 82+576*t = 82+288*(2*t); omega
  have live : ThreeRow224Price.Live (buyer t) := by
    rw [addr]; exact live_of_guard (guard_one t)
  let rate := Row314OwnTwoLift.subsetFee Discounted
    Row314TwoFamilyIndependentPointed.fee Row314CostedPointed.K (buyer t)
  have exactFee : old (buyer t) = rate*buyer t :=
    ThreeRow314Price.at_open314 live (by change (82+576*t)%288=82; omega)
  rw [exactFee]
  apply Nat.le_mul_of_pos_left
  change 0 < (if Discounted (buyer t) then 1 else
    Row314CostedPointed.K * Row314TwoFamilyIndependentPointed.fee (buyer t))
  split
  · decide
  · exact Nat.mul_pos (Nat.succ_pos _) (positive _)

private theorem old_cap (n : ℕ) : old n ≤ 2^2122*n :=
  (Row314SharperInterval.global_price Row314SharperInterval.old n).trans
    (Nat.mul_le_mul_right _ (by decide : 2^2121 ≤ 2^2122))

private theorem profile {W : ℕ → ℕ} {P : ℕ → Prop} {b d K : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P b)
    (cap : ∀ n, W n ≤ K*n) (pk : 0<K) (pos : 0 < d) (cash : K*(196609*d) ≤ W b) :
    P d ↔ P 1 := by
  apply OneFamilyReduction.invariant_below_of_profile214 inv d ?_ d pos le_rfl
  intro k sm
  exact below _ (by omega) (by omega)
    ((cap _).trans_lt ((Nat.mul_lt_mul_of_pos_left sm pk).trans_le cash))

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h d : ℕ) :
    P d ↔ P (shortcutStep^[h] d) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- Both literal physical donor arms reach the given target, through the same clock-42 head. -/
theorem paths {k h y : ℕ} (hit : shortcutStep^[h] (head k) = y) :
    shortcutStep^[42+h] (lower k) = y ∧ shortcutStep^[42+h] (upper k) = y := by
  obtain ⟨lo,hi⟩ := Row314Ray29OneOdd.contact k
  rw [as_iterate] at lo hi
  rw [Nat.add_comm 42 h]
  exact ⟨by rw [iterate_add_apply,lo,hit], by rw [iterate_add_apply,hi,hit]⟩

private theorem transport {P : ℕ → Prop} {k h y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (hit : shortcutStep^[h] (head k) = y)
    (paid : P (head k) ↔ P 1) : P y ↔ P 1 := by
  have tr := along inv h (head k)
  rw [hit] at tr
  exact tr.symm.trans paid

private theorem head_pos (k : ℕ) : 0 < head k := by
  change 0 < 1955062780049+3^26*k
  omega

/-- The whole merged sheet gains more than 18 bits before its common head. -/
theorem shrink (k : ℕ) : 2^18*head k < lower k := by
  change 2^18*(1955062780049+3^26*k) <
    5004055690642+2972033482752*(201625+2^18*k)
  omega

private theorem profile_shrink (k : ℕ) : 196609*head k ≤ lower k :=
  (Nat.mul_le_mul_right _ (by decide : 196609 ≤ 2^18)).trans (shrink k).le

/-- The original Three profile is funded at the head under this donor-size bound. -/
theorem three_profile {P : ℕ → Prop} {t k h y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer t))
    (hit : shortcutStep^[h] (head k) = y) (price : 2^2122*lower k ≤ buyer t) :
    P y ↔ P 1 := by
  apply transport inv hit
  apply profile inv below old_cap (by decide) (head_pos k)
  exact (Nat.mul_le_mul_left _ (profile_shrink k)).trans
    (price.trans (old_floor t))

/-- The signed-unit interval at the same original Three payer buys the head. -/
theorem three {P : ℕ → Prop} {t k h y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer t))
    (hit : shortcutStep^[h] (head k) = y) (price : 2^1010*lower k ≤ buyer t) :
    P y ↔ P 1 := by
  apply transport inv hit
  have unit : head k % 3 ≠ 0 := by change (1955062780049+3^26*k)%3 ≠ 0; omega
  apply Row314SignBudget.interval inv below (head_pos k) unit
  have z : Row314SignBudget.fee * head k ≤ old (buyer t) := by
    calc
      _ ≤ 2^1028*head k := Nat.mul_le_mul_right _ Row314SignBudget.price.2.1
      _ = 2^1010*(2^18*head k) := by rw [← Nat.mul_assoc,← Nat.pow_add]
      _ ≤ 2^1010*lower k := Nat.mul_le_mul_left _ (shrink k).le
      _ ≤ old (buyer t) := price.trans (old_floor t)
  exact (Nat.mul_le_mul_left 6 z).trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ 7))

private theorem sparse_rates (n : ℕ) : n ≤ V n ∧ V n ≤ (9*196609)*n := by
  change n ≤ (if _ then n else 9*196609*n) ∧ (if _ then n else 9*196609*n) ≤ 9*196609*n
  have ge : n ≤ 9*196609*n := Nat.le_mul_of_pos_left _ (by decide)
  split <;> exact ⟨by first | exact ge | exact le_rfl, by first | exact ge | exact le_rfl⟩

/-- The unrestricted Sparse profile argument does not use the paper source rule. -/
theorem sparse_profile {P : ℕ → Prop} {c k h y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P c)
    (hit : shortcutStep^[h] (head k) = y) (price : 9*196609*lower k ≤ c) :
    P y ↔ P 1 := by
  apply transport inv hit
  apply profile inv below (fun n => (sparse_rates n).2) (by decide) (head_pos k)
  exact (Nat.mul_le_mul_left _ (profile_shrink k)).trans (price.trans (sparse_rates c).1)

/-- The original paper source rule improves this to mere physical order. -/
theorem sparse {P : ℕ → Prop} {c k h y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P c)
    (hit : shortcutStep^[h] (head k) = y) (price : lower k ≤ c) : P y ↔ P 1 := by
  apply transport inv hit
  apply TriplingOneFamilySparseRequests.interval (fuel := Nat.size)
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (head_pos k)
  exact (profile_shrink k).trans (price.trans (sparse_rates c).1)

/-- Any ordinary contact with either physical donor arm suffices, with no restriction on its clock. -/
theorem at_port {P : ℕ → Prop} {t c k y a i j : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (arm : a = lower k ∨ a = upper k)
    (meet : shortcutStep^[i] a = shortcutStep^[j] y) :
    (2^1010*lower k ≤ buyer t → Below old P (buyer t) → (P y ↔ P 1)) ∧
    (lower k ≤ c → TriplingAgreementBelowWith V P c → (P y ↔ P 1)) := by
  have end42 : shortcutStep^[42] a = head k := by
    have joins := paths (k:=k) (h:=0) (y:=head k) rfl
    rcases arm with rfl | rfl
    · exact joins.1
    · exact joins.2
  have label := along inv i a
  rw [meet] at label
  have back := along inv 42 a
  rw [end42] at back
  have bridge := (along inv j y).trans (label.symm.trans back)
  constructor
  · intro cash below
    exact bridge.trans (three (k:=k) (h:=0) inv below rfl cash)
  · intro cash below
    exact bridge.trans (sparse (k:=k) (h:=0) inv below rfl cash)

/-- Each wallet can be used by itself on every listed target. The witnesses may differ per target. -/
theorem list {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (ys : List ℕ) (t c : ℕ) :
    ((∀ y ∈ ys, ∃ k h, shortcutStep^[h] (head k) = y ∧ 2^1010*lower k ≤ buyer t) →
      Below old P (buyer t) → ∀ y ∈ ys, P y ↔ P 1) ∧
    ((∀ y ∈ ys, ∃ k h, shortcutStep^[h] (head k) = y ∧ lower k ≤ c) →
      TriplingAgreementBelowWith V P c → ∀ y ∈ ys, P y ↔ P 1) := by
  constructor
  · intro witnesses below y mem
    obtain ⟨k,h,hit,price⟩ := witnesses y mem
    exact three inv below hit price
  · intro witnesses below y mem
    obtain ⟨k,h,hit,price⟩ := witnesses y mem
    exact sparse inv below hit price

end CollatzConjecture.Row314MergedTernaryWallet
