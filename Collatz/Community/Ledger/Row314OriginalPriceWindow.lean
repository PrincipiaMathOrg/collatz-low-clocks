import Collatz.Community.Ledger.Row314SignBudget
import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.Row314OriginalPriceWindow

open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 8192

/-- The least positive input whose ordinary label differs from the label at 1. -/
def FirstOpposite (P : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ¬(P n ↔ P 1) ∧ ∀ k, 0 < k → k < n → (P k ↔ P 1)

/-- A finite list of candidate dyadic scales determined by the physical payer. -/
def scale (b : ℕ) {count : ℕ} (i : Fin count) : ℕ :=
  2 ^ (Nat.log2 (4*b-1) - i.val)

/-- A finite verified range of labels can be added separately. -/
theorem after_range {P : ℕ → Prop} {N n : ℕ} (first : FirstOpposite P n)
    (checkedRange : ∀ k, 0 < k → k < N → (P k ↔ P 1)) : N ≤ n := by
  by_contra! h
  exact first.2.1 (checkedRange n first.1 h)

/-- A supplied finite table of ordinary first-hit witnesses works for every invariant label. -/
theorem after_hits {P : ℕ → Prop} {N n : ℕ} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (first : FirstOpposite P n)
    (hits : ∀ k, 0 < k → k < N → ∃ j, shortcutStep^[j] k = 1) : N ≤ n := by
  apply after_range first
  intro k pk lt
  obtain ⟨j,hit⟩ := hits k pk lt
  have along (h a : ℕ) : P a ↔ P (shortcutStep^[h] a) := by
    induction h generalizing a with
    | zero => rfl
    | succ h ih =>
      rw [Function.iterate_succ_apply]
      exact (inv a).trans (ih _)
  exact hit ▸ along j k

private theorem upper_label {P : ℕ → Prop} {b : ℕ}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (pos : 0 < b) :
    P (4*b-1) ↔ P (9*b-1) := by
  have one : shortcutStep (4*b-1) = 6*b-1 := by
    change (if Even (4*b-1) then _ else _) = _
    rw [ite_eq_right (by intro h; rw [Nat.even_iff] at h; omega)]
    omega
  have two : shortcutStep (6*b-1) = 9*b-1 := by
    change (if Even (6*b-1) then _ else _) = _
    rw [ite_eq_right (by intro h; rw [Nat.even_iff] at h; omega)]
    omega
  exact (one ▸ inv (4*b-1)).trans (two ▸ inv (6*b-1))

private theorem least {P : ℕ → Prop} {b : ℕ}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (pos : 0 < b)
    (bad : ¬(P b ↔ P (9*b-1))) :
    ∃ n, FirstOpposite P n ∧ n%2=1 ∧ n ≤ 4*b-1 := by
  classical
  have seed : ∃ z, (0 < z ∧ ¬(P z ↔ P 1)) ∧ z ≤ 4*b-1 := by
    by_cases good : P b ↔ P 1
    · refine ⟨4*b-1, ⟨by omega, ?_⟩, le_rfl⟩
      intro also
      exact bad (good.trans (also.symm.trans (upper_label inv pos)))
    · exact ⟨b, ⟨pos, good⟩, by omega⟩
  have ex : ∃ z, 0 < z ∧ ¬(P z ↔ P 1) := by
    obtain ⟨z,h,_⟩ := seed
    exact ⟨z,h⟩
  let n := Nat.find ex
  have hn : 0 < n ∧ ¬(P n ↔ P 1) := Nat.find_spec ex
  have first : FirstOpposite P n := by
    refine ⟨hn.1,hn.2,?_⟩
    intro k pk lt
    by_contra badk
    exact Nat.find_min ex lt ⟨pk,badk⟩
  have odd : n%2=1 := by
    by_contra h
    have ev : Even n := Nat.even_iff.mpr (by omega)
    have succEq : shortcutStep n=n/2 := by
      change (if Even n then _ else _) = _
      rw [ite_eq_left ev]
    exact hn.2 ((succEq ▸ inv n).trans (first.2.2 (n/2) (by omega) (by omega)))
  obtain ⟨z,hz,ub⟩ := seed
  exact ⟨n,first,odd,(Nat.find_min' ex hz).trans ub⟩

private theorem finite_window {b n k : ℕ} (pb : 0 < b) (pn : 0 < n)
    (upper : n ≤ 4*b-1) (lower : b < 2^k*n) :
    ∃ i : Fin (k+3), 2^(Nat.log2 n) = scale b i := by
  let h := Nat.log2 n
  let top := Nat.log2 (4*b-1)
  have order : h ≤ top := (Nat.le_log2 (by omega : 4*b-1 ≠ 0)).2
    ((Nat.log2_self_le (by omega : n ≠ 0)).trans upper)
  have hn : n < 2^(h+1) := Nat.lt_log2_self
  have hpow : 4*b-1 < 2^(h+k+3) := by
    calc
      4*b-1 < 4*b := by omega
      _ ≤ 4*(2^k*n) := Nat.mul_le_mul_left _ lower.le
      _ < 4*(2^k*2^(h+1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hn (by positivity)) (by decide)
      _ = 2^(h+k+3) := by
        rw [show h+k+3 = 2+(k+(h+1)) by omega, Nat.pow_add 2 2, Nat.pow_add 2 k]
  have edge : top < h+k+3 := (Nat.log2_lt (by omega : 4*b-1 ≠ 0)).2 hpow
  refine ⟨⟨top-h,by omega⟩,?_⟩
  change 2^h = 2^(top-(top-h))
  congr 1
  omega

private theorem price_floor (t : ℕ) : 82+576*t ≤ old (82+576*t) := by
  classical
  let b := 82+576*t
  have addr : b = Row314CommonRank.parent (2*t) := by change 82+576*t = 82+288*(2*t); omega
  have live : ThreeRow224Price.Live b := by
    rw [addr]
    exact live_of_guard (guard_one t)
  let rate := Row314OwnTwoLift.subsetFee Discounted
    Row314TwoFamilyIndependentPointed.fee Row314CostedPointed.K b
  have exactFee : old b = rate*b :=
    ThreeRow314Price.at_open314 live (by change (82+576*t)%288=82; omega)
  change b ≤ old b
  rw [exactFee]
  apply Nat.le_mul_of_pos_left
  change 0 < (if Discounted b then 1 else Row314CostedPointed.K * Row314TwoFamilyIndependentPointed.fee b)
  split
  · decide
  · exact Nat.mul_pos (Nat.succ_pos _) (positive _)

/-- The Three window at any positive buyer with the original rank's physical lower bound. -/
theorem three_at {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (pos : 0 < b) (floor : b ≤ old b) (below : Row314CommonRank.Below old P b)
    (bad : ¬ThreeLowPairRank.Q P b) :
    ∃ n, FirstOpposite P n ∧ n%2=1 ∧ old b < 2^1029*n ∧
      n ≤ 4*b-1 ∧ ∃ i : Fin 1032, 2^Nat.log2 n = scale b i := by
  obtain ⟨n,first,odd,up⟩ := least inv pos bad
  have cost : old b < 2^1029*n := by
    by_contra! h
    exact first.2.1 (Row314SignBudget.small inv below first.1 h)
  exact ⟨n,first,odd,cost,up,finite_window (k:=1029) pos first.1 up (floor.trans_lt cost)⟩

/-- Original Three Rows failure at the given height-one buyer. -/
theorem three {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (below : Row314CommonRank.Below old P (82+576*t))
    (bad : ¬ThreeLowPairRank.Q P (82+576*t)) :
    ∃ n, FirstOpposite P n ∧ n%2=1 ∧ old (82+576*t) < 2^1029*n ∧
      n ≤ 4*(82+576*t)-1 ∧ ∃ i : Fin 1032, 2^Nat.log2 n = scale (82+576*t) i :=
  three_at inv (by omega) (price_floor t) below bad

/-- Original Sparse failure on the authentic retained set. -/
theorem sparse {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (pos : 0 < b) (kept : TriplingMersenneSupport.S b)
    (below : TriplingAgreementBelowWith V P b) (bad : ¬TriplingOneFamilySparseRequests.Q P b) :
    b%144=10 ∧ V b=b ∧ ∃ n, FirstOpposite P n ∧ n%2=1 ∧ V b < 196609*n ∧
      n ≤ 4*b-1 ∧ ∃ i : Fin 21, 2^Nat.log2 n = scale b i := by
  have price : V b=b := TriplingOneFamilySparseRequests.rank_at_sparse (K:=196609) kept
  refine ⟨TriplingOneFamilySparseRequests.sparse_profile kept,price,?_⟩
  obtain ⟨n,first,odd,up⟩ := least inv pos bad
  have cost : V b < 196609*n := by
    by_contra! h
    exact first.2.1 (TriplingOneFamilySparseRequests.interval (fuel:=Nat.size)
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below first.1 h)
  refine ⟨n,first,odd,cost,up,finite_window (k:=18) pos first.1 up ?_⟩
  exact (price ▸ cost).trans_le (Nat.mul_le_mul_right n (by decide : 196609 ≤ 2^18))

end CollatzConjecture.Row314OriginalPriceWindow
