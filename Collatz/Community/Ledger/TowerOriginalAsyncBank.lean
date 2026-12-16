import Collatz.Community.Ledger.TowerOriginalPriceDensity
import Collatz.Community.Ledger.Row303MiddleArmTower

/-!
# Asynchronous original-rank tower bank and zero-exception walled height-4 families

1. `original_ranks_async` strengthens `TowerDyadicOriginalRank.original_ranks` at the
   unchanged original Sparse rank `OneFamilyChainEndToEnd.V` and unchanged original Three
   rank `TriplingNineStackedThree.rank` by replacing synchronous three-arm `Paid` with
   `AsyncPaid`: independent clocks `j₁, j₂` paying the two adjacent tower arms
   `3^(s+2)*v - 1` and `3^(s+3)*v - 1` at the sharp native wallet (`196609*n ≤ B` on Sparse,
   `1024*n < B` on Three), or a direct asynchronous orbit meeting.

2. Universal identities on `3*c + 1 = 2^k * z` (`k ≥ 3`):
   - `lower_arm_drop`: `shortcutStep^[k] (c - 1) = z`
   - `upper_middle_merge`: `shortcutStep^[2] (3*c - 1) = shortcutStep^[2] (9*c - 1)`
   Together these resolve the open question on `Row303MiddleArmTower` (`think-7cd6a008b13a`):
   `row303_obstructed_async_family` exhibits for every `k ≥ 50` an infinite progression
   (stride `3^(k+5)` on `w`) inside `Row303MiddleArmTower` whose middle arm exceeds `B` at
   every clock `j ≤ k` (for every fee `F ≥ 1`), yet whose adjacent and gap-two tower labels
   are unconditionally paid by `AsyncCash` at clocks `(k, 2*k)` under both original ranks.

3. Single-price reduction, zero-exception two-parameter bank, and parent-level density bound
   on the Row-303 exact walled height-4 family `B(t) = 3456*t + 2971` (`i = 24*t + 20`,
   disjoint from `i ≡ 76 mod 576`):
   - `row303_leaf_iff_single_tower`: `Q P (3456*t + 2971) ↔ Tower P 0 (4096*t + 3521)` via
     5-step exact identities on both arms, so each parent has exactly one linked binary price.
   - `row303_height4_parametric_bank`: for every `m ≥ 25` (`k = 4 + 2*m ≥ 54`) and every
     `r : ℕ`, produces a genuine Row-303 exact height-4 parent `B = 3456*t + 2971` whose
     upper arm climbs strictly above `B` through clock `7 + k` (evading every fixed clock),
     yet whose sole linked price is paid at clocks `(7 + k, 7 + 2*k)` under original Three
     `Below`, proving `PhysicalBinaryRank.NativeCallback B` unconditionally with zero exceptions.
   - `row303_leaf_unresolved_parents_rate` and `row303_leaf_unresolved_parents_zero`: transfers
     `TowerOriginalPriceDensity.rate` directly to unresolved `NativeCallback` parents on
     `B(t) = 3456*t + 2971` (density 1 in every large interval `[T, T + T/2]`).
-/

namespace CollatzConjecture.TowerOriginalAsyncBank

open Finset Function
open PhysicalBinaryRank (Tower NativeCallback threeDen threeCap threeCovered)
open AdjacentTowerPayments (OddWindow)
open RankedTowerClockMeetings (ChartPrice)
open TowerReturnWords (ReturnPrice)
open TowerDyadicOriginalRank (Small Cash Paid)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)

/-! ## Local elementary shortcut helpers -/

private theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp only [shortcutStep, Nat.even_iff, h, ↓reduceIte]

private theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp only [shortcutStep, Nat.even_iff]
  have h0 : ¬ n % 2 = 0 := by omega
  simp [h0]

private theorem halvings (k z : ℕ) : shortcutStep^[k] (2 ^ k * z) = z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply]
    have h1 : 2 ^ (k + 1) * z = 2 * (2 ^ k * z) := by ring
    rw [h1, ss_even _ (by omega), show 2 * (2 ^ k * z) / 2 = 2 ^ k * z by omega]
    exact ih z

private theorem cycle_one (m z : ℕ) : shortcutStep^[2 * m] (1 + 4 ^ m * z) = 1 + 3 ^ m * z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, iterate_add_apply]
    have e4 : 1 + 4 ^ (m + 1) * z = 1 + 4 * (4 ^ m * z) := by ring
    have s1 : shortcutStep (1 + 4 * (4 ^ m * z)) = 2 + 6 * (4 ^ m * z) := by
      rw [ss_odd _ (by omega)]; omega
    have s2 : shortcutStep (2 + 6 * (4 ^ m * z)) = 1 + 4 ^ m * (3 * z) := by
      rw [ss_even _ (by omega)]; ring_nf; omega
    have two : shortcutStep^[2] (1 + 4 ^ (m + 1) * z) = 1 + 4 ^ m * (3 * z) := by
      rw [e4, iterate_succ_apply, iterate_one, s1, s2]
    rw [two, ih (3 * z)]
    ring

/-! ## Part 1: Asynchronous & direct-meeting original-rank bank -/

def SparseWallet (B n : ℕ) : Prop := 0 < n ∧ 196609 * n ≤ B
def ThreeWallet (B n : ℕ) : Prop := 0 < n ∧ 1024 * n < B

/-- Asynchronous two-arm wallet payment or direct asynchronous orbit meeting. -/
def AsyncCash (pay : ℕ → Prop) (s v : ℕ) : Prop :=
  (∃ j₁ j₂ : ℕ,
      pay (shortcutStep^[j₁] (3 ^ (s + 2) * v - 1)) ∧
      pay (shortcutStep^[j₂] (3 ^ (s + 3) * v - 1))) ∨
  (∃ j₁ j₂ : ℕ,
      shortcutStep^[j₁] (3 ^ (s + 2) * v - 1) = shortcutStep^[j₂] (3 ^ (s + 3) * v - 1))

def AsyncPaid (pay : ℕ → Prop) (u : ℕ) : Prop :=
  ∃ s v : ℕ, Odd v ∧ u = 2 ^ s * v ∧ AsyncCash pay s v

theorem cash_imp_asyncCash_sparse {B s v : ℕ} (h : Cash B s v) :
    AsyncCash (SparseWallet B) s v := by
  obtain ⟨j, a, b, _⟩ := h
  have mid : 3 ^ (s + 3) * v = 3 * (3 ^ (s + 2) * v) := by
    rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
  exact Or.inl ⟨j, j, ⟨a.1, a.2.le⟩, by rw [mid]; exact ⟨b.1, b.2.le⟩⟩

theorem cash_imp_asyncCash_three {B s v : ℕ} (h : Cash B s v) :
    AsyncCash (ThreeWallet B) s v := by
  obtain ⟨j, a, b, _⟩ := h
  have mid : 3 ^ (s + 3) * v = 3 * (3 ^ (s + 2) * v) := by
    rw [show s + 3 = (s + 2) + 1 by omega, pow_succ]; ring
  exact Or.inl ⟨j, j, ⟨a.1, by have := a.2; omega⟩, by rw [mid]; exact ⟨b.1, by have := b.2; omega⟩⟩

theorem paid_imp_asyncPaid_sparse {B u : ℕ} (h : Paid B u) :
    AsyncPaid (SparseWallet B) u := by
  obtain ⟨s, v, ov, rfl, c⟩ := h
  exact ⟨s, v, ov, rfl, cash_imp_asyncCash_sparse c⟩

theorem paid_imp_asyncPaid_three {B u : ℕ} (h : Paid B u) :
    AsyncPaid (ThreeWallet B) u := by
  obtain ⟨s, v, ov, rfl, c⟩ := h
  exact ⟨s, v, ov, rfl, cash_imp_asyncCash_three c⟩

theorem tower_of_asyncCash {pay : ℕ → Prop} {s v : ℕ} (h : AsyncCash pay s v)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (wallet : ∀ n, pay n → (P n ↔ P 1)) :
    Tower P s v := by
  rcases h with ⟨j₁, j₂, h₁, h₂⟩ | ⟨j₁, j₂, eq⟩
  · have l₁ := (OneFamilyChainEndToEnd.label_iterate inv j₁ _).trans (wallet _ h₁)
    have l₂ := (OneFamilyChainEndToEnd.label_iterate inv j₂ _).trans (wallet _ h₂)
    exact l₁.trans l₂.symm
  · have l₁ := OneFamilyChainEndToEnd.label_iterate inv j₁ (3 ^ (s + 2) * v - 1)
    have l₂ := OneFamilyChainEndToEnd.label_iterate inv j₂ (3 ^ (s + 3) * v - 1)
    rw [eq] at l₁
    exact l₁.trans l₂.symm

private theorem remove_asyncPaid {P : ℕ → Prop} {d cap : ℕ} {covered payFn pay : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (wallet : ∀ n, pay n → (P n ↔ P 1)) :
    OddWindow P d cap covered payFn ↔
      OddWindow P d cap (fun u => covered u ∨ AsyncPaid pay u) payFn := by
  constructor
  · intro bank s v odd unit3 phase wall fee off earlier fresh upper
    exact bank s v odd unit3 phase wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro bank s v odd unit3 phase wall fee off earlier fresh upper
    by_cases hit : AsyncPaid pay (2 ^ s * v)
    · obtain ⟨t, w, ow, eq, cash⟩ := hit
      obtain ⟨rfl, rfl⟩ := TowerReturnWords.odd_coordinates odd ow eq
      exact tower_of_asyncCash cash inv wallet
    · exact bank s v odd unit3 phase wall fee (fun h => h.elim off hit) earlier fresh upper

private theorem sparse_wallet_full {P : ℕ → Prop} {B : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (sp : S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    ∀ n, SparseWallet B n → (P n ↔ P 1) :=
  fun _ h => OneFamilyStepBridge.labels_of_sparse_below inv sp below h.1 h.2

private theorem three_wallet_full {P : ℕ → Prop} {B : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) :
    ∀ n, ThreeWallet B n → (P n ↔ P 1) := by
  intro n h
  apply NativeBottom1024.native_interval inv below h.1
  rw [ThreeOriginalPrices.rank_bottom B bot]
  exact h.2

def SparseRemainingAsync : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B
      (fun u => ((((196609 * (8 * u - 1) ≤ B ∨ PhysicalBinaryRank.EarlierSparse B u) ∨
        ChartPrice u) ∨ ReturnPrice u) ∨ Paid B u) ∨ AsyncPaid (SparseWallet B) u)
      (fun n => 196609 * n ≤ B)

def ThreeRemainingAsync : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B)
      (fun u => (((threeCovered B u ∨ ChartPrice u) ∨ ReturnPrice u) ∨ Paid B u) ∨
        AsyncPaid (ThreeWallet B) u)
      (fun n => 1024 * n < B)

/-- Both original-rank equivalences remain exact after discarding all asynchronously paid
    and directly asynchronously merging binary tower prices. -/
theorem original_ranks_async :
    ((∀ n, 0 < n → ReachesOne n) ↔ SparseRemainingAsync) ∧
    ((∀ n, 0 < n → ReachesOne n) ↔ ThreeRemainingAsync) := by
  constructor
  · rw [TowerDyadicOriginalRank.original_ranks.1]
    constructor
    · intro bank P inv B bp sp res below
      exact (remove_asyncPaid inv (sparse_wallet_full inv sp below)).mp
        (bank P inv B bp sp res below)
    · intro bank P inv B bp sp res below
      exact (remove_asyncPaid inv (sparse_wallet_full inv sp below)).mpr
        (bank P inv B bp sp res below)
  · rw [TowerDyadicOriginalRank.original_ranks.2]
    constructor
    · intro bank P inv B bot below
      exact (remove_asyncPaid inv (three_wallet_full inv bot below)).mp
        (bank P inv B bot below)
    · intro bank P inv B bot below
      exact (remove_asyncPaid inv (three_wallet_full inv bot below)).mpr
        (bank P inv B bot below)

/-! ## Part 2: Universal identities on `3*c + 1 = 2^k * z` and async payment of `Row303MiddleArmTower` -/

/-- For every `k ≥ 3` and `3*c + 1 = 2^k * z`, the lower tower arm drops directly to `z` at clock `k`. -/
theorem lower_arm_drop {k c z : ℕ} (hk : 3 ≤ k) (hz : 0 < z) (hc : 3 * c + 1 = 2 ^ k * z) :
    shortcutStep^[k] (c - 1) = z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have pow3 : 2 ^ (m + 3) * z = 8 * (2 ^ m * z) := by ring
  have hc8 : 3 * c + 1 = 8 * (2 ^ m * z) := by rw [hc, pow3]
  have hp : 0 < 2 ^ m * z := Nat.mul_pos (by positivity) hz
  have s1 : shortcutStep (c - 1) = (c - 1) / 2 := ss_even _ (by omega)
  have s2 : shortcutStep ((c - 1) / 2) = (c - 1) / 4 := by
    rw [ss_even _ (by omega)]; omega
  have s3 : shortcutStep ((c - 1) / 4) = 2 ^ m * z := by
    rw [ss_odd _ (by omega)]; omega
  have three : shortcutStep^[3] (c - 1) = 2 ^ m * z := by
    rw [iterate_succ_apply, s1, iterate_succ_apply, s2, iterate_one, s3]
  rw [iterate_add_apply, three, halvings]

/-- For every `k ≥ 2` and `3*c + 1 = 2^k * z`, the middle arm `3*c - 1` and upper arm `9*c - 1`
    merge identically at clock 2. -/
theorem upper_middle_merge {k c z : ℕ} (hk : 2 ≤ k) (hz : 0 < z) (hc : 3 * c + 1 = 2 ^ k * z) :
    shortcutStep^[2] (3 * c - 1) = shortcutStep^[2] (9 * c - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have pow2 : 2 ^ (m + 2) * z = 4 * (2 ^ m * z) := by ring
  have hc4 : 3 * c + 1 = 4 * (2 ^ m * z) := by rw [hc, pow2]
  have hp : 0 < 2 ^ m * z := Nat.mul_pos (by positivity) hz
  have lm1 : shortcutStep (3 * c - 1) = 2 * (2 ^ m * z) - 1 := by
    rw [ss_even _ (by omega)]; omega
  have lm2 : shortcutStep (2 * (2 ^ m * z) - 1) = 3 * (2 ^ m * z) - 1 := by
    rw [ss_odd _ (by omega)]; omega
  have um1 : shortcutStep (9 * c - 1) = 6 * (2 ^ m * z) - 2 := by
    rw [ss_even _ (by omega)]; omega
  have um2 : shortcutStep (6 * (2 ^ m * z) - 2) = 3 * (2 ^ m * z) - 1 := by
    rw [ss_even _ (by omega)]; omega
  have hl : shortcutStep^[2] (3 * c - 1) = 3 * (2 ^ m * z) - 1 := by
    rw [iterate_succ_apply, lm1, iterate_one, lm2]
  have hu : shortcutStep^[2] (9 * c - 1) = 3 * (2 ^ m * z) - 1 := by
    rw [iterate_succ_apply, um1, iterate_one, um2]
  exact hl.trans hu.symm

private theorem pow_four_gt_three_50 (k : ℕ) (hk : 50 ≤ k) :
    81 * 196609 * 3 ^ k < 16 * 4 ^ k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 50 + t := ⟨k - 50, by omega⟩
  have base : 81 * 196609 * 3 ^ 50 < 16 * (4 : ℕ) ^ 50 := by decide +kernel
  have step : (3 : ℕ) ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by decide) t
  rw [pow_add, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le' base step (by positivity)

private theorem pow_two_gt_const_50 (k : ℕ) (hk : 50 ≤ k) :
    196609 * 16 < 2 ^ k := by
  have h1 : 196609 * 16 < (2 : ℕ) ^ 50 := by decide +kernel
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) hk)

/-- Explicit modular lift for the asynchronous `Row303MiddleArmTower` family:
    for every `k ≥ 50` and every `r : ℕ`, there is a positive `w` with
    `3^(k-1) ∣ 1 + 2^k * w`, `z = (1 + 2^k * w) / 3^(k-1)`, `243*v + 1 = 2^k * z`,
    `Odd v`, `v % 3 = 1`, and `r ≤ w`. -/
private theorem exists_obstructed_lift (k r : ℕ) (hk : 50 ≤ k) :
    ∃ v z w : ℕ, r ≤ w ∧ 0 < w ∧ 0 < z ∧ Odd v ∧ v % 3 = 1 ∧
      243 * v + 1 = 2 ^ k * z ∧ 3 ^ (k - 1) * z = 1 + 2 ^ k * w := by
  let M : ℕ := 3 ^ (k + 5)
  have hMpos : 0 < M := by positivity
  have hcop : Nat.Coprime (4 ^ k) M := (by decide : Nat.Coprime 4 3).pow k (k + 5)
  have hphi : 1 ≤ Nat.totient M := Nat.totient_pos.mpr hMpos
  let inv : ℕ := (4 ^ k) ^ (Nat.totient M - 1)
  have hinv : 4 ^ k * inv ≡ 1 [MOD M] := by
    have e : 4 ^ k * inv = (4 ^ k) ^ Nat.totient M := by
      dsimp [inv]; rw [← pow_succ', Nat.sub_add_cancel hphi]
    rw [e]; exact Nat.ModEq.pow_totient hcop
  let target : ℕ := (244 * 3 ^ (k - 1) + (M - 2 ^ k % M)) % M
  let w0 : ℕ := (inv * target) % M
  let w : ℕ := w0 + M * (r + 1)
  have hwpos : 0 < w := by dsimp [w]; nlinarith
  have hwr : r ≤ w := by dsimp [w]; nlinarith
  have hw_mod : 4 ^ k * w ≡ target [MOD M] := by
    have h1 : w ≡ w0 [MOD M] := by
      show w % M = w0 % M
      dsimp [w]; rw [Nat.add_mul_mod_self_left]
    have h2 : 4 ^ k * w ≡ 4 ^ k * (inv * target) [MOD M] :=
      (h1.trans (Nat.mod_modEq _ _)).mul_left (4 ^ k)
    rw [show 4 ^ k * (inv * target) = (4 ^ k * inv) * target by ring] at h2
    exact h2.trans (by simpa using hinv.mul_right target)
  have hcong : 2 ^ k * (1 + 2 ^ k * w) ≡ 244 * 3 ^ (k - 1) [MOD M] := by
    have e1 : 2 ^ k * (1 + 2 ^ k * w) = 2 ^ k + 4 ^ k * w := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← mul_pow]; norm_num
    rw [e1]
    have hsum : 2 ^ k + 4 ^ k * w ≡ 2 ^ k + target [MOD M] := hw_mod.add_left (2 ^ k)
    have hrem : (2 ^ k + target) % M = (244 * 3 ^ (k - 1)) % M := by
      have hlt : 2 ^ k % M < M := Nat.mod_lt _ hMpos
      have eq : 2 ^ k % M + (244 * 3 ^ (k - 1) + (M - 2 ^ k % M)) = 244 * 3 ^ (k - 1) + M := by
        omega
      calc (2 ^ k + target) % M
          = (2 ^ k % M + target % M) % M := Nat.add_mod _ _ _
        _ = (2 ^ k % M + (244 * 3 ^ (k - 1) + (M - 2 ^ k % M)) % M) % M := by
            dsimp [target]; rw [Nat.mod_mod]
        _ = ((2 ^ k % M) % M + (244 * 3 ^ (k - 1) + (M - 2 ^ k % M)) % M) % M := by
            rw [Nat.mod_mod]
        _ = (2 ^ k % M + (244 * 3 ^ (k - 1) + (M - 2 ^ k % M))) % M := (Nat.add_mod _ _ _).symm
        _ = (244 * 3 ^ (k - 1) + M) % M := by rw [eq]
        _ = (244 * 3 ^ (k - 1)) % M := Nat.add_mod_right _ _
    exact hsum.trans hrem
  have hdvd1 : 3 ^ (k - 1) ∣ 2 ^ k * (1 + 2 ^ k * w) := by
    have hsub : 3 ^ (k - 1) ∣ M := Nat.pow_dvd_pow 3 (by omega)
    have hm : (2 ^ k * (1 + 2 ^ k * w)) % 3 ^ (k - 1) = (244 * 3 ^ (k - 1)) % 3 ^ (k - 1) :=
      hcong.of_dvd hsub
    have h0 : (244 * 3 ^ (k - 1)) % 3 ^ (k - 1) = 0 := Nat.mul_mod_left _ _
    exact Nat.dvd_of_mod_eq_zero (hm.trans h0)
  have hcop2 : Nat.Coprime (3 ^ (k - 1)) (2 ^ k) :=
    (by decide : Nat.Coprime 3 2).pow (k - 1) k
  obtain ⟨z, hz⟩ := hcop2.dvd_of_dvd_mul_left hdvd1
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp at hz
    · exact h
  have hMsplit : M = 3 ^ (k - 1) * 729 := by
    dsimp [M]; rw [show k + 5 = (k - 1) + 6 by omega, pow_add]; norm_num
  have hmod729 : (2 ^ k * z) % 729 = 244 := by
    have eq1 : 2 ^ k * (1 + 2 ^ k * w) = 3 ^ (k - 1) * (2 ^ k * z) := by rw [hz]; ring
    have eq2 : 244 * 3 ^ (k - 1) = 3 ^ (k - 1) * 244 := by ring
    have hcongEq : (3 ^ (k - 1) * (2 ^ k * z)) % (3 ^ (k - 1) * 729) =
        (3 ^ (k - 1) * 244) % (3 ^ (k - 1) * 729) := by
      rw [← eq1, ← eq2, ← hMsplit]; exact hcong
    have hp3 : 0 < 3 ^ (k - 1) := by positivity
    have hleft : (3 ^ (k - 1) * (2 ^ k * z)) % (3 ^ (k - 1) * 729) =
        3 ^ (k - 1) * ((2 ^ k * z) % 729) := Nat.mul_mod_mul_left _ _ _
    have hright : (3 ^ (k - 1) * 244) % (3 ^ (k - 1) * 729) =
        3 ^ (k - 1) * (244 % 729) := Nat.mul_mod_mul_left _ _ _
    have hm := Nat.eq_of_mul_eq_mul_left hp3 (hleft.symm.trans (hcongEq.trans hright))
    simpa using hm
  let v : ℕ := (2 ^ k * z - 1) / 243
  have hbig2 : 244 ≤ 2 ^ k * z := by
    have : 244 ≤ 2 ^ k := (by decide : 244 ≤ 2 ^ 50).trans (Nat.pow_le_pow_right (by decide) hk)
    nlinarith
  have hv_eq : 243 * v + 1 = 2 ^ k * z := by dsimp [v]; omega
  have hv3 : v % 3 = 1 := by omega
  have hvodd : Odd v := by
    have heven : 2 ∣ 2 ^ k * z := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z
    obtain ⟨q, hq⟩ := heven
    exact Nat.odd_iff.mpr (by omega)
  exact ⟨v, z, w, hwr, hwpos, hzpos, hvodd, hv3, hv_eq, hz.symm⟩

/-- Full two-parameter resolution of `Row303MiddleArmTower` (`think-7cd6a008b13a`):
    for every `k ≥ 50` and every `N : ℕ`, produces a member `(v, z, w, B)` of the exact
    obstructed family (middle arm strictly above `B` at every clock `j ≤ k` and every fee
    `F ≥ 1`), yet paid asynchronously at clocks `(k, 2*k)` under both original ranks. -/
theorem row303_obstructed_async_family (k N : ℕ) (hk : 50 ≤ k) :
    ∃ v z w B : ℕ, N ≤ B ∧ Odd v ∧ v % 3 = 1 ∧ 243 * v + 1 = 2 ^ k * z ∧
      B % 144 = 91 ∧ B % 288 = 91 ∧ (∃ i, B = 91 + 144 * i ∧ ¬ 2 ^ 5 ∣ 272 + 432 * i) ∧
      16 * v ≤ B ∧ B < 32 * v ∧
      (3 ^ 2 * v) % 4 = 1 ∧ (9 * (81 * v) - 1) % 8 = 4 ∧ (81 * v) % 8 = 5 ∧
      (81 * (81 * v) + 58283) % 32 = 16 ∧
      (∀ j, j ≤ k → ∀ F, 1 ≤ F → B < F * shortcutStep^[j] (3 * (81 * v) - 1)) ∧
      shortcutStep^[k] (81 * v - 1) = z ∧
      shortcutStep^[2 * k] (3 * (81 * v) - 1) = w ∧
      shortcutStep^[2 * k] (9 * (81 * v) - 1) = w ∧
      0 < z ∧ 196609 * z < B ∧ 0 < w ∧ 196609 * w < B ∧
      AsyncCash (SparseWallet B) 2 v ∧ AsyncCash (ThreeWallet B) 2 v ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (S B → TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
          Tower P 2 v ∧ SameCofactorTowerGap.Gap P 4 2 v) ∧
        (TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
          Tower P 2 v ∧ SameCofactorTowerGap.Gap P 4 2 v)) := by
  obtain ⟨v, z, w, hwr, hwpos, hzpos, hvodd, hv3, hvz, hzw⟩ :=
    exists_obstructed_lift k (N + 20) hk
  have h32 : 32 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (show 5 ≤ k by omega)
  have hv32 : v % 32 = 5 := by
    obtain ⟨q, hq⟩ := h32
    have : 243 * v + 1 = 32 * (q * z) := by rw [hvz, hq]; ring
    omega
  have hpow4 := pow_four_gt_three_50 k hk
  have hpow2 := pow_two_gt_const_50 k hk
  have hv_ge_w : 196609 * w ≤ 16 * v := by
    have hmul : 3 ^ (k - 1) * (243 * v + 1) = 2 ^ k * (1 + 2 ^ k * w) := by
      calc 3 ^ (k - 1) * (243 * v + 1) = 3 ^ (k - 1) * (2 ^ k * z) := by rw [hvz]
        _ = 2 ^ k * (3 ^ (k - 1) * z) := by ring
        _ = 2 ^ k * (1 + 2 ^ k * w) := by rw [hzw]
    have h4 : 2 ^ k * (2 ^ k * w) = 4 ^ k * w := by
      rw [← Nat.mul_assoc, ← mul_pow]; norm_num
    have h3s : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hineq : 81 * 196609 * 3 ^ k * w < 16 * 4 ^ k * w :=
      Nat.mul_lt_mul_of_pos_right hpow4 hwpos
    have hleft : 3 ^ (k - 1) * (243 * (196609 * w)) = 81 * 196609 * 3 ^ k * w := by
      rw [h3s]; ring
    have hright : 3 ^ (k - 1) * (16 * (243 * v + 1)) = 16 * 2 ^ k + 16 * 4 ^ k * w := by
      calc 3 ^ (k - 1) * (16 * (243 * v + 1))
          = 16 * (3 ^ (k - 1) * (243 * v + 1)) := by ring
        _ = 16 * (2 ^ k * (1 + 2 ^ k * w)) := by rw [hmul]
        _ = 16 * 2 ^ k + 16 * (2 ^ k * (2 ^ k * w)) := by ring
        _ = 16 * 2 ^ k + 16 * 4 ^ k * w := by rw [h4]; ring
    have hstrict : 3 ^ (k - 1) * (243 * (196609 * w)) < 3 ^ (k - 1) * (16 * (243 * v + 1)) := by
      rw [hleft, hright]; omega
    have hcancel := Nat.lt_of_mul_lt_mul_left hstrict
    omega
  have hv_ge_z : 196609 * z ≤ 16 * v := by
    have hz1 : 196609 * 16 * z < 2 ^ k * z := Nat.mul_lt_mul_of_pos_right hpow2 hzpos
    omega
  have hvbig : 20 ≤ v := by omega
  let B : ℕ := if 16 * v ≤ 288 * (16 * v / 288) + 91 then
      288 * (16 * v / 288) + 91 else 288 * (16 * v / 288) + 379
  have hB288 : B % 288 = 91 := by dsimp [B]; split_ifs <;> omega
  have hB91 : B % 144 = 91 := by omega
  have hBlo : 16 * v ≤ B := by dsimp [B]; split_ifs <;> omega
  have hBlo_strict : 16 * v < B := by omega
  have hBhi : B < 16 * v + 288 := by dsimp [B]; split_ifs <;> omega
  have hB32 : B < 32 * v := by omega
  have hBN : N ≤ B := by omega
  have hrow : ∃ i, B = 91 + 144 * i ∧ ¬ 2 ^ 5 ∣ 272 + 432 * i := by
    refine ⟨(B - 91) / 144, by omega, ?_⟩
    intro h
    have : 32 ∣ 272 + 432 * ((B - 91) / 144) := h
    omega
  have hc_eq : 3 * (81 * v) + 1 = 2 ^ k * z := by omega
  have hx : 3 * (81 * v) - 1 = 2 ^ k * z - 2 := by omega
  have hlo : shortcutStep^[k] (81 * v - 1) = z := lower_arm_drop (by omega) hzpos hc_eq
  have hmerge : shortcutStep^[2] (3 * (81 * v) - 1) = shortcutStep^[2] (9 * (81 * v) - 1) :=
    upper_middle_merge (by omega) hzpos hc_eq
  have hmid_k : shortcutStep^[k] (3 * (81 * v) - 1) = 2 ^ k * w := by
    rw [hx, Row303MiddleArmTower.middle_iterate k z k hzpos (by omega) le_rfl]
    simp only [Nat.sub_self, pow_zero, Nat.mul_one]
    omega
  have hmid_2k : shortcutStep^[2 * k] (3 * (81 * v) - 1) = w := by
    rw [show 2 * k = k + k by omega, iterate_add_apply, hmid_k, halvings]
  have hhi_2k : shortcutStep^[2 * k] (9 * (81 * v) - 1) = w := by
    rw [show 2 * k = (2 * k - 2) + 2 by omega, iterate_add_apply, ← hmerge,
      ← iterate_add_apply, show 2 * k - 2 + 2 = 2 * k by omega, hmid_2k]
  have hobs : ∀ j, j ≤ k → ∀ F, 1 ≤ F → B < F * shortcutStep^[j] (3 * (81 * v) - 1) := by
    intro j hjk F hF
    have hge : B < shortcutStep^[j] (3 * (81 * v) - 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp; omega
      · have hf := Row303MiddleArmTower.middle_floor k z j hzpos hj hjk
        have hhalf : 2 * (2 ^ (k - 1) * z) = 243 * v + 1 := by
          have : 2 * 2 ^ (k - 1) = 2 ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [← Nat.mul_assoc, this, hvz]
        rw [hx]; omega
    exact hge.trans_le (Nat.le_mul_of_pos_left _ hF)
  have hsz : 196609 * z < B := by omega
  have hsw : 196609 * w < B := by omega
  have e81 : 3 ^ (2 + 2) * v = 81 * v := by ring
  have e243 : 3 ^ (2 + 3) * v = 3 * (81 * v) := by ring
  have hasyncS : AsyncCash (SparseWallet B) 2 v := by
    refine Or.inl ⟨k, 2 * k, ?_, ?_⟩
    · change 0 < shortcutStep^[k] (3 ^ (2 + 2) * v - 1) ∧
        196609 * shortcutStep^[k] (3 ^ (2 + 2) * v - 1) ≤ B
      rw [e81, hlo]; exact ⟨hzpos, hsz.le⟩
    · change 0 < shortcutStep^[2 * k] (3 ^ (2 + 3) * v - 1) ∧
        196609 * shortcutStep^[2 * k] (3 ^ (2 + 3) * v - 1) ≤ B
      rw [e243, hmid_2k]; exact ⟨hwpos, hsw.le⟩
  have hasyncT : AsyncCash (ThreeWallet B) 2 v := by
    refine Or.inl ⟨k, 2 * k, ?_, ?_⟩
    · change 0 < shortcutStep^[k] (3 ^ (2 + 2) * v - 1) ∧
        1024 * shortcutStep^[k] (3 ^ (2 + 2) * v - 1) < B
      rw [e81, hlo]; exact ⟨hzpos, by omega⟩
    · change 0 < shortcutStep^[2 * k] (3 ^ (2 + 3) * v - 1) ∧
        1024 * shortcutStep^[2 * k] (3 ^ (2 + 3) * v - 1) < B
      rw [e243, hmid_2k]; exact ⟨hwpos, by omega⟩
  refine ⟨v, z, w, B, hBN, hvodd, hv3, hvz, hB91, hB288, hrow, hBlo, hB32,
    by rw [show (3 : ℕ) ^ 2 = 9 by decide]; omega, by omega, by omega, by omega,
    hobs, hlo, hmid_2k, hhi_2k, hzpos, hsz, hwpos, hsw, hasyncS, hasyncT, ?_⟩
  intro P inv
  have gap_of_tower (ht : Tower P 2 v) : SameCofactorTowerGap.Gap P 4 2 v := by
    have l2 := OneFamilyChainEndToEnd.label_iterate inv 2 (3 * (81 * v) - 1)
    have r2 := OneFamilyChainEndToEnd.label_iterate inv 2 (9 * (81 * v) - 1)
    rw [hmerge] at l2
    have hmid_hi : P (3 * (81 * v) - 1) ↔ P (9 * (81 * v) - 1) := l2.trans r2.symm
    have hlo_mid : P (81 * v - 1) ↔ P (3 * (81 * v) - 1) := by
      change P (3 ^ (2 + 2) * v - 1) ↔ P (3 ^ (2 + 3) * v - 1) at ht
      rwa [e81, e243] at ht
    have hlo_hi : P (81 * v - 1) ↔ P (9 * (81 * v) - 1) := hlo_mid.trans hmid_hi
    change P (3 ^ 4 * v - 1) ↔ P (3 ^ (4 + 2) * v - 1)
    rw [show (3 : ℕ) ^ 4 * v = 81 * v by ring, show (3 : ℕ) ^ (4 + 2) * v = 9 * (81 * v) by ring]
    exact hlo_hi
  constructor
  · intro sp below
    have ht := tower_of_asyncCash hasyncS inv (sparse_wallet_full inv sp below)
    exact ⟨ht, gap_of_tower ht⟩
  · intro below
    have ht := tower_of_asyncCash hasyncT inv (three_wallet_full inv (Or.inr (Or.inl hB91)) below)
    exact ⟨ht, gap_of_tower ht⟩

/-! ## Part 3: Single-price reduction, zero-exception two-parameter bank, and parent-level density
    bound on the Row-303 exact walled height-4 progression `B(t) = 3456*t + 2971` -/

/-- The Row-303 height-4 progression `B(t) = 3456*t + 2971` (`i = 24*t + 20`, disjoint from
    `i ≡ 76 mod 576`). -/
def row303Leaf (t : ℕ) : ℕ := 3456 * t + 2971

/-- The unique linked binary price of `row303Leaf t` in `PhysicalBinaryWindow.cert303`. -/
def row303Price (t : ℕ) : ℕ := 4096 * t + 3521

theorem row303Leaf_bottom (t : ℕ) : TriplingNineStackedThree.Bottom (row303Leaf t) :=
  Or.inr (Or.inl (by dsimp [row303Leaf]; omega))

theorem row303Leaf_height4 (t : ℕ) :
    row303Leaf t % 288 = 91 ∧
    ∃ i, row303Leaf t = 91 + 144 * i ∧ i % 24 = 20 ∧ ¬ 2 ^ 5 ∣ 272 + 432 * i := by
  refine ⟨by dsimp [row303Leaf]; omega, 24 * t + 20, by dsimp [row303Leaf]; omega, by omega, ?_⟩
  intro h
  have : 32 ∣ 272 + 432 * (24 * t + 20) := h
  omega

/-- Exact 5-step reduction of the lower arm of `row303Price t` onto `row303Leaf t`. -/
theorem row303_leaf_lower5 (t : ℕ) :
    shortcutStep^[5] (9 * row303Price t - 1) = row303Leaf t := by
  have e0 : 9 * row303Price t - 1 = 36864 * t + 31688 := by dsimp [row303Price]; omega
  rw [e0]
  rw [iterate_succ_apply, ss_even _ (by omega), show (36864 * t + 31688) / 2 = 18432 * t + 15844 by omega]
  rw [iterate_succ_apply, ss_even _ (by omega), show (18432 * t + 15844) / 2 = 9216 * t + 7922 by omega]
  rw [iterate_succ_apply, ss_even _ (by omega), show (9216 * t + 7922) / 2 = 4608 * t + 3961 by omega]
  rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (4608 * t + 3961) + 1) / 2 = 6912 * t + 5942 by omega]
  rw [iterate_one, ss_even _ (by omega)]; dsimp [row303Leaf]; omega

/-- Exact 5-step reduction of the upper arm of `row303Price t` onto `9 * row303Leaf t - 1`. -/
theorem row303_leaf_upper5 (t : ℕ) :
    shortcutStep^[5] (27 * row303Price t - 1) = 9 * row303Leaf t - 1 := by
  have e0 : 27 * row303Price t - 1 = 110592 * t + 95066 := by dsimp [row303Price]; omega
  rw [e0]
  rw [iterate_succ_apply, ss_even _ (by omega), show (110592 * t + 95066) / 2 = 55296 * t + 47533 by omega]
  rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (55296 * t + 47533) + 1) / 2 = 82944 * t + 71300 by omega]
  rw [iterate_succ_apply, ss_even _ (by omega), show (82944 * t + 71300) / 2 = 41472 * t + 35650 by omega]
  rw [iterate_succ_apply, ss_even _ (by omega), show (41472 * t + 35650) / 2 = 20736 * t + 17825 by omega]
  rw [iterate_one, ss_odd _ (by omega)]; dsimp [row303Leaf]; omega

/-- Every parent in `row303Leaf t` has exact single-price equivalence with `Tower P 0 (row303Price t)`. -/
theorem row303_leaf_iff_single_tower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (row303Leaf t) ↔ Tower P 0 (row303Price t) := by
  have hl := OneFamilyChainEndToEnd.label_iterate inv 5 (9 * row303Price t - 1)
  have hu := OneFamilyChainEndToEnd.label_iterate inv 5 (27 * row303Price t - 1)
  rw [row303_leaf_lower5] at hl
  rw [row303_leaf_upper5] at hu
  change (P (row303Leaf t) ↔ P (9 * row303Leaf t - 1)) ↔
    (P (3 ^ (0 + 2) * row303Price t - 1) ↔ P (3 ^ (0 + 3) * row303Price t - 1))
  have h9 : 3 ^ (0 + 2) * row303Price t - 1 = 9 * row303Price t - 1 := by ring_nf
  have h27 : 3 ^ (0 + 3) * row303Price t - 1 = 27 * row303Price t - 1 := by ring_nf
  rw [h9, h27]
  exact ⟨fun h => hl.trans (h.trans hu.symm), fun h => hl.symm.trans (h.trans hu)⟩

theorem row303_leaf_nativeCallback_of_asyncCash {t : ℕ}
    (h : AsyncCash (ThreeWallet (row303Leaf t)) 0 (row303Price t)) :
    NativeCallback (row303Leaf t) := by
  intro P inv below
  exact (row303_leaf_iff_single_tower inv t).mpr
    (tower_of_asyncCash h inv (three_wallet_full inv (row303Leaf_bottom t) below))

/-- Exact 7-step affine normal forms on `row303Leaf t`: their difference is identically 6. -/
theorem row303_leaf_seven (t : ℕ) :
    shortcutStep^[7] (row303Leaf t) = 19683 * t + 16928 ∧
    shortcutStep^[7] (9 * row303Leaf t - 1) = 19683 * t + 16922 := by
  constructor
  · have e0 : row303Leaf t = 3456 * t + 2971 := rfl
    rw [e0]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (3456 * t + 2971) + 1) / 2 = 5184 * t + 4457 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (5184 * t + 4457) + 1) / 2 = 7776 * t + 6686 by omega]
    rw [iterate_succ_apply, ss_even _ (by omega), show (7776 * t + 6686) / 2 = 3888 * t + 3343 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (3888 * t + 3343) + 1) / 2 = 5832 * t + 5015 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (5832 * t + 5015) + 1) / 2 = 8748 * t + 7523 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (8748 * t + 7523) + 1) / 2 = 13122 * t + 11285 by omega]
    rw [iterate_one, ss_odd _ (by omega)]; omega
  · have e0 : 9 * row303Leaf t - 1 = 31104 * t + 26738 := by dsimp [row303Leaf]; omega
    rw [e0]
    rw [iterate_succ_apply, ss_even _ (by omega), show (31104 * t + 26738) / 2 = 15552 * t + 13369 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (15552 * t + 13369) + 1) / 2 = 23328 * t + 20054 by omega]
    rw [iterate_succ_apply, ss_even _ (by omega), show (23328 * t + 20054) / 2 = 11664 * t + 10027 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (11664 * t + 10027) + 1) / 2 = 17496 * t + 15041 by omega]
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (17496 * t + 15041) + 1) / 2 = 26244 * t + 22562 by omega]
    rw [iterate_succ_apply, ss_even _ (by omega), show (26244 * t + 22562) / 2 = 13122 * t + 11281 by omega]
    rw [iterate_one, ss_odd _ (by omega)]; omega

private theorem lower_plus_five (m z : ℕ) :
    shortcutStep^[4 + 2 * m] (2 ^ (4 + 2 * m) * z + 5) = 1 + 3 ^ (m + 1) * z := by
  have pow4 : 2 ^ (4 + 2 * m) * z = 16 * (4 ^ m * z) := by
    rw [pow_add, pow_mul]; norm_num; ring
  rw [pow4, show 4 + 2 * m = 2 * m + 4 by omega, iterate_add_apply]
  have four : shortcutStep^[4] (16 * (4 ^ m * z) + 5) = 1 + 4 ^ m * (3 * z) := by
    rw [iterate_succ_apply, ss_odd _ (by omega), show (3 * (16 * (4 ^ m * z) + 5) + 1) / 2 = 24 * (4 ^ m * z) + 8 by omega]
    rw [iterate_succ_apply, ss_even _ (by omega), show (24 * (4 ^ m * z) + 8) / 2 = 12 * (4 ^ m * z) + 4 by omega]
    rw [iterate_succ_apply, ss_even _ (by omega), show (12 * (4 ^ m * z) + 4) / 2 = 6 * (4 ^ m * z) + 2 by omega]
    rw [iterate_one, ss_even _ (by omega)]; ring_nf; omega
  rw [four, cycle_one]
  ring

private theorem upper_bound_54 (k : ℕ) (hk : 54 ≤ k) :
    (1024 * 729 + 285) * 3 ^ k < 128 * 4 ^ k := by
  obtain ⟨q, rfl⟩ : ∃ q, k = 54 + q := ⟨k - 54, by omega⟩
  have base : (1024 * 729 + 285) * 3 ^ 54 < 128 * (4 : ℕ) ^ 54 := by decide +kernel
  have step : (3 : ℕ) ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by decide) q
  rw [pow_add, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le' base step (by positivity)

private theorem exists_height4_lift (m r : ℕ) (hm : 25 ≤ m) :
    let k := 4 + 2 * m
    ∃ t z w : ℕ, r ≤ w ∧ 0 < w ∧ 0 < z ∧
      19683 * t + 16923 = 2 ^ k * z ∧ 3 ^ k * z = 1 + 2 ^ k * w := by
  intro k
  let M : ℕ := 3 ^ (k + 9)
  have hMpos : 0 < M := by positivity
  have hcop : Nat.Coprime (4 ^ k) M := (by decide : Nat.Coprime 4 3).pow k (k + 9)
  have hphi : 1 ≤ Nat.totient M := Nat.totient_pos.mpr hMpos
  let inv : ℕ := (4 ^ k) ^ (Nat.totient M - 1)
  have hinv : 4 ^ k * inv ≡ 1 [MOD M] := by
    have e : 4 ^ k * inv = (4 ^ k) ^ Nat.totient M := by
      dsimp [inv]; rw [← pow_succ', Nat.sub_add_cancel hphi]
    rw [e]; exact Nat.ModEq.pow_totient hcop
  let target : ℕ := (5641 * 3 ^ (k + 1) + (M - 2 ^ k % M)) % M
  let w0 : ℕ := (inv * target) % M
  let w : ℕ := w0 + M * (r + 1)
  have hwpos : 0 < w := by dsimp [w]; nlinarith
  have hwr : r ≤ w := by dsimp [w]; nlinarith
  have hw_mod : 4 ^ k * w ≡ target [MOD M] := by
    have h1 : w ≡ w0 [MOD M] := by
      show w % M = w0 % M; dsimp [w]; rw [Nat.add_mul_mod_self_left]
    have h2 : 4 ^ k * w ≡ 4 ^ k * (inv * target) [MOD M] :=
      (h1.trans (Nat.mod_modEq _ _)).mul_left (4 ^ k)
    rw [show 4 ^ k * (inv * target) = (4 ^ k * inv) * target by ring] at h2
    exact h2.trans (by simpa using hinv.mul_right target)
  have hcong : 2 ^ k * (1 + 2 ^ k * w) ≡ 5641 * 3 ^ (k + 1) [MOD M] := by
    have e1 : 2 ^ k * (1 + 2 ^ k * w) = 2 ^ k + 4 ^ k * w := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← mul_pow]; norm_num
    rw [e1]
    have hsum : 2 ^ k + 4 ^ k * w ≡ 2 ^ k + target [MOD M] := hw_mod.add_left (2 ^ k)
    have hrem : (2 ^ k + target) % M = (5641 * 3 ^ (k + 1)) % M := by
      have hlt : 2 ^ k % M < M := Nat.mod_lt _ hMpos
      have eq : 2 ^ k % M + (5641 * 3 ^ (k + 1) + (M - 2 ^ k % M)) = 5641 * 3 ^ (k + 1) + M := by
        omega
      calc (2 ^ k + target) % M
          = (2 ^ k % M + target % M) % M := Nat.add_mod _ _ _
        _ = (2 ^ k % M + (5641 * 3 ^ (k + 1) + (M - 2 ^ k % M)) % M) % M := by
            dsimp [target]; rw [Nat.mod_mod]
        _ = ((2 ^ k % M) % M + (5641 * 3 ^ (k + 1) + (M - 2 ^ k % M)) % M) % M := by
            rw [Nat.mod_mod]
        _ = (2 ^ k % M + (5641 * 3 ^ (k + 1) + (M - 2 ^ k % M))) % M := (Nat.add_mod _ _ _).symm
        _ = (5641 * 3 ^ (k + 1) + M) % M := by rw [eq]
        _ = (5641 * 3 ^ (k + 1)) % M := Nat.add_mod_right _ _
    exact hsum.trans hrem
  have hdvd : 3 ^ (k + 1) ∣ 2 ^ k * (1 + 2 ^ k * w) := by
    have hsub : 3 ^ (k + 1) ∣ M := Nat.pow_dvd_pow 3 (by omega)
    have hm : (2 ^ k * (1 + 2 ^ k * w)) % 3 ^ (k + 1) = (5641 * 3 ^ (k + 1)) % 3 ^ (k + 1) :=
      hcong.of_dvd hsub
    have h0 : (5641 * 3 ^ (k + 1)) % 3 ^ (k + 1) = 0 := Nat.mul_mod_left _ _
    exact Nat.dvd_of_mod_eq_zero (hm.trans h0)
  have hcop2 : Nat.Coprime (3 ^ (k + 1)) (2 ^ k) :=
    (by decide : Nat.Coprime 3 2).pow (k + 1) k
  obtain ⟨zp, hzp⟩ := hcop2.dvd_of_dvd_mul_left hdvd
  have hzp_pos : 0 < zp := by
    rcases Nat.eq_zero_or_pos zp with h | h
    · subst h; simp at hzp
    · exact h
  let z : ℕ := 3 * zp
  have hzw : 3 ^ k * z = 1 + 2 ^ k * w := by
    dsimp [z]; rw [show 3 ^ k * (3 * zp) = 3 ^ (k + 1) * zp by rw [pow_succ]; ring, ← hzp]
  have hMsplit : M = 3 ^ (k + 1) * 6561 := by
    dsimp [M]; rw [show k + 9 = (k + 1) + 8 by omega, pow_add]; norm_num
  have hmod6561 : (2 ^ k * zp) % 6561 = 5641 := by
    have eq1 : 2 ^ k * (1 + 2 ^ k * w) = 3 ^ (k + 1) * (2 ^ k * zp) := by rw [hzp]; ring
    have eq2 : 5641 * 3 ^ (k + 1) = 3 ^ (k + 1) * 5641 := by ring
    have hcongEq : (3 ^ (k + 1) * (2 ^ k * zp)) % (3 ^ (k + 1) * 6561) =
        (3 ^ (k + 1) * 5641) % (3 ^ (k + 1) * 6561) := by
      rw [← eq1, ← eq2, ← hMsplit]; exact hcong
    have hp3 : 0 < 3 ^ (k + 1) := by positivity
    have hleft : (3 ^ (k + 1) * (2 ^ k * zp)) % (3 ^ (k + 1) * 6561) =
        3 ^ (k + 1) * ((2 ^ k * zp) % 6561) := Nat.mul_mod_mul_left _ _ _
    have hright : (3 ^ (k + 1) * 5641) % (3 ^ (k + 1) * 6561) =
        3 ^ (k + 1) * (5641 % 6561) := Nat.mul_mod_mul_left _ _ _
    have hm := Nat.eq_of_mul_eq_mul_left hp3 (hleft.symm.trans (hcongEq.trans hright))
    simpa using hm
  have hbig : 5641 ≤ 2 ^ k * zp := by
    have : 5641 ≤ 2 ^ k := (by decide : 5641 ≤ 2 ^ 54).trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
    nlinarith
  let t : ℕ := (2 ^ k * zp - 5641) / 6561
  have hmulz : 2 ^ k * z = 3 * (2 ^ k * zp) := by dsimp [z]; ring
  have ht_eq : 19683 * t + 16923 = 2 ^ k * z := by
    rw [hmulz]; dsimp [t]; omega
  exact ⟨t, z, w, hwr, hwpos, by dsimp [z]; omega, ht_eq, hzw⟩

/-- Zero-exception unbounded-clock two-parameter bank on the Row-303 exact walled height-4
    progression `row303Leaf t = 3456*t + 2971` (disjoint from `i ≡ 76 mod 576`):
    for every `m ≥ 25` (`k = 4 + 2*m ≥ 54`) and every `r : ℕ`, produces a parent whose upper
    arm climbs strictly above `B` through clock `7 + k` (evading every fixed clock), yet whose
    sole linked price `row303Price t` is paid at clocks `(7 + k, 7 + 2*k)` under original Three
    `Below`, proving `NativeCallback (row303Leaf t)` unconditionally. -/
theorem row303_height4_parametric_bank (m r : ℕ) (hm : 25 ≤ m) :
    let k := 4 + 2 * m
    ∃ t z w : ℕ, r ≤ w ∧
      TriplingNineStackedThree.Bottom (row303Leaf t) ∧
      (row303Leaf t) % 288 = 91 ∧
      (∃ i, row303Leaf t = 91 + 144 * i ∧ i % 24 = 20 ∧ ¬ 2 ^ 5 ∣ 272 + 432 * i) ∧
      (∀ j, j ≤ k → row303Leaf t < shortcutStep^[7 + j] (9 * row303Leaf t - 1)) ∧
      shortcutStep^[7 + k] (row303Leaf t) = 1 + 3 ^ (m + 1) * z ∧
      shortcutStep^[7 + 2 * k] (9 * row303Leaf t - 1) = w ∧
      1024 * (1 + 3 ^ (m + 1) * z) < row303Leaf t ∧
      0 < w ∧ 1024 * w < row303Leaf t ∧
      AsyncCash (ThreeWallet (row303Leaf t)) 0 (row303Price t) ∧
      NativeCallback (row303Leaf t) := by
  intro k
  obtain ⟨t, z, w, hwr, hwpos, hzpos, ht_eq, hzw⟩ := exists_height4_lift m r hm
  change 19683 * t + 16923 = 2 ^ k * z at ht_eq
  change 3 ^ k * z = 1 + 2 ^ k * w at hzw
  have hB7 := row303_leaf_seven t
  have hlo7 : shortcutStep^[7] (row303Leaf t) = 2 ^ k * z + 5 := by
    rw [hB7.1]; omega
  have hhi7 : shortcutStep^[7] (9 * row303Leaf t - 1) = 2 ^ k * z - 1 := by
    rw [hB7.2]; omega
  have hlo_drop : shortcutStep^[7 + k] (row303Leaf t) = 1 + 3 ^ (m + 1) * z := by
    rw [show 7 + k = k + 7 by omega, iterate_add_apply, hlo7]
    exact lower_plus_five m z
  have hhi_climb : ∀ j, j ≤ k →
      shortcutStep^[7 + j] (9 * row303Leaf t - 1) = 3 ^ j * 2 ^ (k - j) * z - 1 := by
    intro j hjk
    rw [show 7 + j = j + 7 by omega, iterate_add_apply, hhi7]
    have e2 : 2 ^ k * z = 2 ^ j * (2 ^ (k - j) * z) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
    rw [e2, FailedHelperTowerForm.tower j (2 ^ (k - j) * z) (Nat.mul_pos (by positivity) hzpos)]
    congr 1; ring
  have hhi_obs : ∀ j, j ≤ k → row303Leaf t < shortcutStep^[7 + j] (9 * row303Leaf t - 1) := by
    intro j hjk
    rw [hhi_climb j hjk]
    have hcoeff : 2 ^ k ≤ 3 ^ j * 2 ^ (k - j) := by
      have e : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hjk]
      rw [e]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) j)
    have hge : 2 ^ k * z ≤ 3 ^ j * 2 ^ (k - j) * z := Nat.mul_le_mul_right z hcoeff
    dsimp [row303Leaf]; omega
  have hhi_k : shortcutStep^[7 + k] (9 * row303Leaf t - 1) = 2 ^ k * w := by
    rw [hhi_climb k le_rfl]
    simp only [Nat.sub_self, pow_zero, Nat.mul_one]
    have h1 : 3 ^ k * z - 1 = 2 ^ k * w := by omega
    exact h1
  have hhi_drop : shortcutStep^[7 + 2 * k] (9 * row303Leaf t - 1) = w := by
    rw [show 7 + 2 * k = k + (7 + k) by omega, iterate_add_apply, hhi_k, halvings]
  have hB_scale : 729 * row303Leaf t + 285 = 128 * (2 ^ k * z) := by
    have h1 : 729 * (3456 * t + 2971) + 285 = 128 * (19683 * t + 16923) := by ring
    dsimp [row303Leaf]; rw [h1, ht_eq]
  have hlo_pay : 1024 * (1 + 3 ^ (m + 1) * z) < row303Leaf t := by
    have hgap : 1024 * 729 + 285 + 1024 * 729 * 3 ^ (m + 1) < 128 * 2 ^ k := by
      dsimp [k]
      obtain ⟨q, rfl⟩ : ∃ q, m = 25 + q := ⟨m - 25, by omega⟩
      have b0 : 1024 * 729 + 285 + 1024 * 729 * 3 ^ 26 < 128 * (2 : ℕ) ^ 54 := by decide +kernel
      have e2 : 2 ^ (4 + 2 * (25 + q)) = 2 ^ 54 * 4 ^ q := by
        rw [show 4 + 2 * (25 + q) = 54 + 2 * q by omega, pow_add, pow_mul]; norm_num
      have e3 : 3 ^ (25 + q + 1) = 3 ^ 26 * 3 ^ q := by
        rw [show 25 + q + 1 = 26 + q by omega, pow_add]
      have hstep : (3 : ℕ) ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by decide) q
      have hqpos : 0 < 4 ^ q := by positivity
      have hm1 := Nat.mul_lt_mul_of_pos_right b0 hqpos
      have hm2 := Nat.mul_le_mul_left (1024 * 729 * 3 ^ 26) hstep
      rw [e2, e3]
      nlinarith only [hm1, hm2, hqpos]
    have h729 : 729 * (1024 * (1 + 3 ^ (m + 1) * z)) + 285 < 128 * (2 ^ k * z) := by
      nlinarith only [hgap, hzpos]
    omega
  have hhi_pay : 1024 * w < row303Leaf t := by
    have hk54 : 54 ≤ k := by dsimp [k]; omega
    have hscale3 : 3 ^ k * (729 * row303Leaf t + 285) = 128 * 2 ^ k + 128 * 4 ^ k * w := by
      calc 3 ^ k * (729 * row303Leaf t + 285)
          = 3 ^ k * (128 * (2 ^ k * z)) := by rw [hB_scale]
        _ = 128 * (2 ^ k * (3 ^ k * z)) := by ring
        _ = 128 * (2 ^ k * (1 + 2 ^ k * w)) := by rw [hzw]
        _ = 128 * 2 ^ k + 128 * (2 ^ k * 2 ^ k) * w := by ring
        _ = 128 * 2 ^ k + 128 * 4 ^ k * w := by rw [← mul_pow]; norm_num
    have hp' := upper_bound_54 k hk54
    have hm2 : (1024 * 729 + 285) * 3 ^ k * w < 128 * 4 ^ k * w :=
      Nat.mul_lt_mul_of_pos_right hp' hwpos
    have h1 : 285 * 3 ^ k ≤ 285 * 3 ^ k * w := Nat.le_mul_of_pos_right _ hwpos
    have hexp : 3 ^ k * (729 * (1024 * w) + 285) = 1024 * 729 * 3 ^ k * w + 285 * 3 ^ k := by ring
    have hexp2 : (1024 * 729 + 285) * 3 ^ k * w = 1024 * 729 * 3 ^ k * w + 285 * 3 ^ k * w := by ring
    have hlt2 : 3 ^ k * (729 * (1024 * w) + 285) < 3 ^ k * (729 * row303Leaf t + 285) := by
      rw [hscale3, hexp]
      rw [hexp2] at hm2
      omega
    have hcancel := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hasync : AsyncCash (ThreeWallet (row303Leaf t)) 0 (row303Price t) := by
    refine Or.inl ⟨(7 + k) + 5, (7 + 2 * k) + 5, ?_, ?_⟩
    · change 0 < shortcutStep^[(7 + k) + 5] (3 ^ (0 + 2) * row303Price t - 1) ∧
        1024 * shortcutStep^[(7 + k) + 5] (3 ^ (0 + 2) * row303Price t - 1) < row303Leaf t
      have e : 3 ^ (0 + 2) * row303Price t - 1 = 9 * row303Price t - 1 := by ring_nf
      rw [e, iterate_add_apply, row303_leaf_lower5, hlo_drop]
      exact ⟨by omega, hlo_pay⟩
    · change 0 < shortcutStep^[(7 + 2 * k) + 5] (3 ^ (0 + 3) * row303Price t - 1) ∧
        1024 * shortcutStep^[(7 + 2 * k) + 5] (3 ^ (0 + 3) * row303Price t - 1) < row303Leaf t
      have e : 3 ^ (0 + 3) * row303Price t - 1 = 27 * row303Price t - 1 := by ring_nf
      rw [e, iterate_add_apply, row303_leaf_upper5, hhi_drop]
      exact ⟨hwpos, hhi_pay⟩
  exact ⟨t, z, w, hwr, row303Leaf_bottom t, (row303Leaf_height4 t).1, (row303Leaf_height4 t).2,
    hhi_obs, hlo_drop, hhi_drop, hlo_pay, hwpos, hhi_pay, hasync,
    row303_leaf_nativeCallback_of_asyncCash hasync⟩

open Classical in
/-- Parent-level transfer of `TowerOriginalPriceDensity.rate` to actual unresolved
    `NativeCallback` parents on the Row-303 exact walled height-4 progression
    `row303Leaf t = 3456*t + 2971`. -/
theorem row303_leaf_unresolved_parents_rate {n T : ℕ} (large : 16 ≤ n)
    (size : 2 ^ (300 * n) ≤ row303Leaf T) :
    let unresolved := (Icc T (T + T / 2)).filter fun t => ¬NativeCallback (row303Leaf t)
    2 ^ n * unresolved.card ≤ 17 * row303Leaf T := by
  intro unresolved
  have hcard : unresolved.card ≤ (TowerOriginalPriceDensity.unpaid (row303Leaf T)).card := by
    apply Finset.card_le_card_of_injOn row303Price
    · intro t ht
      simp only [unresolved, Finset.mem_coe, mem_filter, mem_Icc] at ht
      rw [Finset.mem_coe, TowerOriginalPriceDensity.mem_unpaid, mem_Icc]
      refine ⟨⟨by dsimp [row303Price]; omega, by dsimp [row303Price, row303Leaf]; omega⟩, ?_⟩
      intro paid
      apply ht.2
      have hmono : row303Leaf T ≤ row303Leaf t := by dsimp [row303Leaf]; omega
      obtain ⟨s, v, ov, eq, j, a, b, _⟩ := paid
      have h0 : s = 0 ∧ v = row303Price t := by
        have oP : Odd (row303Price t) := ⟨2048 * t + 1760, by dsimp [row303Price]; omega⟩
        have eq0 : 2 ^ 0 * row303Price t = 2 ^ s * v := by rw [pow_zero, one_mul]; exact eq
        have h := TowerReturnWords.odd_coordinates oP ov eq0
        exact ⟨h.1.symm, h.2.symm⟩
      rcases h0 with ⟨rfl, rfl⟩
      have cash : AsyncCash (ThreeWallet (row303Leaf t)) 0 (row303Price t) := by
        refine Or.inl ⟨j, j, ⟨a.1, by have := a.2; omega⟩, ?_⟩
        have mid : 3 ^ (0 + 3) * row303Price t = 3 * (3 ^ (0 + 2) * row303Price t) := by ring
        rw [mid]; exact ⟨b.1, by have := b.2; omega⟩
      exact row303_leaf_nativeCallback_of_asyncCash cash
    · intro a _ b _ eq
      dsimp [row303Price] at eq
      omega
  exact (Nat.mul_le_mul_left (2 ^ n) hcard).trans (TowerOriginalPriceDensity.rate large size)

open Classical in
theorem row303_leaf_unresolved_parents_zero (K : ℕ) :
    ∃ T₀, ∀ T ≥ T₀,
      K * ((Icc T (T + T / 2)).filter fun t => ¬NativeCallback (row303Leaf t)).card ≤ T := by
  let n := 60000 * K + 16
  refine ⟨2 ^ (300 * n) + 41, fun T hT => ?_⟩
  have large : 16 ≤ n := by dsimp [n]; omega
  have size : 2 ^ (300 * n) ≤ row303Leaf T := by dsimp [row303Leaf]; omega
  have hrate := row303_leaf_unresolved_parents_rate large size
  have hk : 60000 * K ≤ 2 ^ n :=
    (show 60000 * K ≤ n by dsimp [n]; omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have h1 := (Nat.mul_le_mul_right _ hk).trans hrate
  have hT41 : 41 ≤ T := (Nat.le_add_left 41 (2 ^ (300 * n))).trans hT
  have hB : 17 * row303Leaf T ≤ 60000 * T := by dsimp [row303Leaf]; omega
  rw [Nat.mul_assoc] at h1
  nlinarith only [h1, hB]

#print axioms original_ranks_async
#print axioms lower_arm_drop
#print axioms upper_middle_merge
#print axioms row303_obstructed_async_family
#print axioms row303_leaf_iff_single_tower
#print axioms row303_height4_parametric_bank
#print axioms row303_leaf_unresolved_parents_rate
#print axioms row303_leaf_unresolved_parents_zero

end CollatzConjecture.TowerOriginalAsyncBank
