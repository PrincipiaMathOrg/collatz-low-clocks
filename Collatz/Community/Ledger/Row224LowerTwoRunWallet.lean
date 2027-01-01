import Collatz.Community.Ledger.SeparateWalletCriterion
import Collatz.Community.Ledger.Row224LowerTwoRun

namespace CollatzConjecture.Row224LowerTwoRunWallet

open Function TriplingNineStackedThree EvenCoverActualParent
open Row224LowerTwoRun (Test)
open SeparateWalletCriterion (passes)
open private parents parent index check checked not_accepted from Collatz.Community.Ledger.Row224LowerTwoRun
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

/-- The latest independent-clock criterion, with the lower two-run test
removed from the live row-224 obligation. -/
def Remaining (P : ℕ → Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬passes (244+288*k) → ¬Test (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬passes (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) → ¬passes (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [SeparateWalletCriterion.criterion inv]
  constructor
  · rintro ⟨lo, mid, hi⟩
    exact ⟨fun k guard old _ => lo k guard old, mid, hi⟩
  · rintro ⟨lo, mid, hi⟩
    refine ⟨?_, mid, hi⟩
    intro k guard old below
    by_cases hit : Test (244+288*k)
    · exact Row224LowerTwoRun.pay_test guard hit inv below
    · exact lo k guard old hit below

private theorem exact_rank (k : ℕ) (guard : ¬2^19 ∣ 56+72*k) (phase : k%12=9) :
    W (244+288*k) = 128000*(244+288*k) := by
  have no39 : ¬2^39 ∣ 56+72*k :=
    fun a => guard ((by decide : (2:ℕ)^19 ∣ 2^39).trans a)
  change ThreeLow224RankWindow.W 1 (244+288*k) = _
  rw [scaled224 1 k no39, low224 k guard, residueRank_224, if_pos phase]
  rw [← Nat.mul_assoc]

private def scanUpper (wallet : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => decide (wallet < cost*y) && scanUpper wallet n (shortcutStep y)

private theorem upper_floor {wallet n y : ℕ} (checked : scanUpper wallet n y=true) :
    ∀ j < n, wallet < cost*shortcutStep^[j] y := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [scanUpper, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro j hj
    cases j with
    | zero => exact checked.1
    | succ j => simpa only [iterate_succ_apply] using ih checked.2 j (by omega)

private def walletCheck (r : ℕ × ℕ × ℕ) : Bool :=
  let b := parent r
  decide (index r % 12 = 9) &&
    scanUpper (128000*b) (max 768 b.log2+1) (9*b-1)

private theorem wallet_checked : parents.all walletCheck = true := by decide +kernel

/-- Each of the nine earlier witnesses survives the latest filter. Its
upper arm stays strictly outside the actual caller wallet at every
allowed clock, so choosing the clocks independently cannot pay it. -/
theorem live_each_height (j : ℕ) (lo : 10≤j) (hi : j≤18) :
    ∃ k, 2^j ∣ 56+72*k ∧ ¬2^(j+1) ∣ 56+72*k ∧
      passes (244+288*k)=false ∧ Test (244+288*k) ∧
      ∀ t ≤ max 768 (244+288*k).log2,
        W (244+288*k) < cost*shortcutStep^[t] (9*(244+288*k)-1) := by
  have heights : parents.map Prod.fst = List.range' 10 9 := by decide +kernel
  have hj : j ∈ parents.map Prod.fst := by rw [heights, List.mem_range'_1]; omega
  obtain ⟨r, mem, eq⟩ := List.mem_map.mp hj
  have result := (List.all_eq_true.mp checked) r mem
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at result
  obtain ⟨⟨form, height, exactHeight, hit⟩, rejected⟩ := result
  rw [eq] at height exactHeight
  have phase := (List.all_eq_true.mp wallet_checked) r mem
  simp only [walletCheck, Bool.and_eq_true, decide_eq_true_eq] at phase
  have guard : ¬2^19 ∣ 56+72*index r :=
    fun d => exactHeight ((Nat.pow_dvd_pow 2 (by omega : j+1≤19)).trans d)
  have rankForm : W (parent r) = 128000*parent r := by
    rw [form]
    exact exact_rank _ guard phase.1
  have floor : ∀ t ≤ max 768 (parent r).log2,
      W (parent r) < cost*shortcutStep^[t] (9*parent r-1) := by
    intro t ht
    rw [rankForm]
    exact upper_floor phase.2 t (by omega)
  have upperMiss : SeparateWalletCriterion.arm (parent r) (9*parent r-1) = false := by
    cases h : SeparateWalletCriterion.arm (parent r) (9*parent r-1)
    · rfl
    · obtain ⟨t, ht, _, price⟩ := (SeparateWalletCriterion.arm_iff _ _).mp h
      exact (Nat.not_lt_of_ge price (floor t ht)).elim
  have miss : passes (parent r) = false := by
    simp [passes, not_accepted rejected, upperMiss]
  exact ⟨index r, height, exactHeight, form ▸ miss, form ▸ hit, form ▸ floor⟩

#print axioms criterion
#print axioms live_each_height

end CollatzConjecture.Row224LowerTwoRunWallet
