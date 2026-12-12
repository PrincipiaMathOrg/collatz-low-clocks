import Collatz.Community.Ledger.Row314OwnOneSwaps
import Collatz.Community.Ledger.Row314CompSixRank

/-! Porting the 119 crossed own-height-one payments of `Row314OwnOneSwaps` (103 H1 helpers,
16 companion-five helpers) to both:
1. The hosted flat-fee joint rank `Row314CompSixRank.weight L` (the rank of
   `Row314CompSixCuts.open_steps_iff_two`): we prove `flat_compSixRank : FlatOnBoth (Row314CompSixRank.weight L)`
   and subtract `Row314OwnOneSwaps.Covered` from exactly the H1 callback of
   `Row314CompSixRank.open_steps_iff_row`, retaining `¬ Row314CommonRank.Paid`, the unchanged H2
   callback, and all previously paid cases.
2. Any tiered `ThreeRow314Price.weight L price mult` (such as `Row314RebookedFootprints` /
   `Row314MiddleFootprints`), where `FlatOnBoth` does not hold globally: we prove
   `receipt_at_tiered_weight` (requiring only `price c * c < price B * B` at the actual caller tier),
   `receipt_at_le_fee` (covering both `Shield × Shield` at fee `2^30` and `Shield × Floor` at fee `1 < 2^30`),
   `tiered_shield_callback_iff` (subtracting `TieredCovered W` from the H1 `Shield` branch alone),
   the exact fee obstructions `rebooked_off_shield_obstruction` (`pHelper ≥ 2^128`) and
   `rebooked_nonfloor_h2_obstruction` (`pHelper ≥ 2^65`), and `all_receipts_avoid_six`. -/

namespace CollatzConjecture.Row314OwnOneSwapsPort

open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314OwnOneSwaps (Receipt receipts FlatOnBoth Covered)
open private checked receipt_step live_at from Collatz.Community.Ledger.Row314OwnOneSwaps
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- `FlatOnBoth` holds for `Row314CompSixRank.weight L` (the rank of `Row314CompSixCuts`):
every live `c ≡ 82 (mod 576)` or `c ≡ 2098 (mod 2304)` avoiding `Row314OwnThreeFourFive.Raised`
also avoids `c % 4608 = 946`, so its fee is `1` and `weight L c = c`. -/
theorem flat_compSixRank (L : ℕ) : FlatOnBoth (Row314CompSixRank.weight L) := by
  intro c live phase notRaised
  have code : c % 288 = 82 := by rcases phase with e | e <;> omega
  have notSix : c % 4608 ≠ 946 := by rcases phase with e | e <;> omega
  change ThreeRow314Price.weight L Row314CompSixRank.price Row314CompSixRank.ceiling c = c
  rw [ThreeRow314Price.at_open314 live code]
  have cost : Row314CompSixRank.price c = 1 := by
    unfold Row314CompSixRank.price
    simp only [notRaised, notSix, ↓reduceIte]
  rw [cost, Nat.one_mul]

theorem covered_at_compSixRank {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ}
    (hit : Covered h)
    (below : TriplingAgreementBelowWith (Row314CompSixRank.weight L) P (82 + 288 * h)) :
    Q P (82 + 288 * h) :=
  Row314OwnOneSwaps.covered_step inv (flat_compSixRank L) hit below

private theorem only_one_or_compFive {h : ℕ}
    (guard : Row314CommonRank.Guard h)
    (h3 : h % 16 ≠ 3) (h5 : h % 8 ≠ 5) (h1 : h % 16 ≠ 1) (h9 : h % 32 ≠ 9) :
    h % 2 = 0 ∨ h % 8 = 7 := by
  by_contra bad
  have h25_or_11 : h % 32 = 25 ∨ h % 16 = 11 := by omega
  rcases h25_or_11 with h25 | h11
  · exact guard (Or.inl ⟨64 + 81 * (h / 32), by omega⟩)
  · exact guard (Or.inr (Or.inl ⟨19 + 27 * (h / 16), by omega⟩))

/-- Porting all 119 `Row314OwnOneSwaps.Covered` progressions into exactly the H1 callback of
`Row314CompSixRank.open_steps_iff_row`, retaining `¬ Row314CommonRank.Paid`, the unchanged H2
companion-five callback, and all previously paid cases. -/
theorem open_steps_iff_two_swaps_removed {L : ℕ} (big : 2 ^ 77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ((∀ h, h % 2 = 0 → Row314CommonRank.Guard h →
          ¬ Row314CommonRank.Paid (Row314CompSixRank.weight L) h →
          ¬ Covered h →
          TriplingAgreementBelowWith (Row314CompSixRank.weight L) ReachesOne (82 + 288 * h) →
          Q ReachesOne (82 + 288 * h)) ∧
       (∀ h, h % 8 = 7 → Row314CommonRank.Guard h → h % 32768 ≠ 20871 →
          ¬ Row314CommonRank.Paid (Row314CompSixRank.weight L) h →
          TriplingAgreementBelowWith (Row314CompSixRank.weight L) ReachesOne (82 + 288 * h) →
          Q ReachesOne (82 + 288 * h))) := by
  rw [Row314CompSixRank.open_steps_iff_row big]
  constructor
  · intro row
    exact ⟨fun h he g _ _ below => row h g (by omega) (by omega) (by omega) (by omega) (by omega) below,
           fun h h7 g hsp _ below => row h g (by omega) (by omega) (by omega) (by omega) hsp below⟩
  · rintro ⟨c1, c2⟩ h g h3 h5 h1 h9 hsp below
    by_cases hp : Row314CommonRank.Paid (Row314CompSixRank.weight L) h
    · exact Row314CommonRank.pay invariant hp below
    rcases only_one_or_compFive g h3 h5 h1 h9 with he | h7
    · by_cases hcov : Covered h
      · exact covered_at_compSixRank invariant hcov below
      · exact c1 h he g hp hcov below
    · exact c2 h h7 g hsp hp below

/-- Tiered-price receipt transfer: for any `ThreeRow314Price.weight L price mult` (not requiring
`FlatOnBoth`), receipt `r ∈ receipts` at parameter `t` discharges `Q P (value r.caller t)` whenever
`price (value r.helper t) * value r.helper t < price (value r.caller t) * value r.caller t`. -/
theorem receipt_at_tiered_weight {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L mult : ℕ} {price : ℕ → ℕ} {r : Receipt} (mem : r ∈ receipts) (t : ℕ)
    (fee : price (value r.helper t) * value r.helper t <
      price (value r.caller t) * value r.caller t)
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L price mult) P (value r.caller t)) :
    Q P (value r.caller t) := by
  have ok := checked r mem
  have callerLive := live_at ok.1 t
  have helperLive := live_at ok.2.1 t
  apply receipt_step inv ok t _ below
  rw [ThreeRow314Price.at_open314 helperLive.1 helperLive.2,
    ThreeRow314Price.at_open314 callerLive.1 callerLive.2]
  exact fee

/-- Sufficient tiered fee rule: whenever `price(helper) ≤ price(caller)` and `0 < price(caller)`,
`value r.helper t < value r.caller t` immediately gives `price(helper) * helper < price(caller) * caller`.
Covers both `Shield × Shield` (`2^30 ≤ 2^30`) and `Shield × Floor` (`1 ≤ 2^30`). -/
theorem receipt_at_le_fee {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L mult : ℕ} {price : ℕ → ℕ} {r : Receipt} (mem : r ∈ receipts) (t : ℕ)
    (le : price (value r.helper t) ≤ price (value r.caller t))
    (pos : 0 < price (value r.caller t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L price mult) P (value r.caller t)) :
    Q P (value r.caller t) := by
  obtain ⟨_, _, _, _, _, _, _, small, rate, _, _, _, _, _, _⟩ := checked r mem
  have hlt : value r.helper t < value r.caller t :=
    Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate)
  apply receipt_at_tiered_weight inv mem t _ below
  calc price (value r.helper t) * value r.helper t
      ≤ price (value r.caller t) * value r.helper t := Nat.mul_le_mul_right _ le
    _ < price (value r.caller t) * value r.caller t := Nat.mul_lt_mul_of_pos_left hlt pos

/-- Exact tiered-rank coverage predicate: caller `82 + 288 * h` is paid by some receipt `r ∈ receipts`
whose helper is strictly cheaper under `W`. -/
def TieredCovered (W : ℕ → ℕ) (h : ℕ) : Prop :=
  ∃ r ∈ receipts, ∃ t : ℕ, 82 + 288 * h = value r.caller t ∧ W (value r.helper t) < W (value r.caller t)

theorem tiered_covered_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} {h : ℕ} (hit : TieredCovered W h)
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) : Q P (82 + 288 * h) := by
  obtain ⟨r, mem, t, eq, cheaper⟩ := hit
  rw [eq] at below ⊢
  exact receipt_step inv (checked r mem) t cheaper below

/-- Subtracting `TieredCovered W` from ONLY the H1 `Shield` branch of the `Row314RebookedFootprints` /
`Row314MiddleFootprints` sparse callback, leaving the companion-five `Kept` branch and all guards unchanged. -/
theorem tiered_shield_callback_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six CheckedGuard : ℕ → Prop) :
    (∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
        h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ CheckedGuard h →
        TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)) ↔
    (∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h) ∧ ¬ TieredCovered W h) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
        h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ CheckedGuard h →
        TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)) := by
  constructor
  · intro orig h mask nspec nsix npaid nchk below
    apply orig h _ nspec nsix npaid nchk below
    rcases mask with ⟨he, hs, _⟩ | hk
    · exact Or.inl ⟨he, hs⟩
    · exact Or.inr hk
  · intro red h mask nspec nsix npaid nchk below
    rcases mask with ⟨he, hs⟩ | hk
    · by_cases hcov : TieredCovered W h
      · exact tiered_covered_step inv hcov below
      · exact red h (Or.inl ⟨he, hs, hcov⟩) nspec nsix npaid nchk below
    · exact red h (Or.inr hk) nspec nsix npaid nchk below

private theorem ratio_check :
    receipts.all (fun r =>
      decide (r.caller.constant < 38837 * r.helper.constant ∧
              r.caller.slope ≤ 38837 * r.helper.slope ∧
              (r.helper.constant % 2304 = 2098 →
                r.caller.constant < 683 * r.helper.constant ∧
                r.caller.slope ≤ 683 * r.helper.slope))) = true := by
  decide +kernel

theorem receipt_upper_ratio {r : Receipt} (mem : r ∈ receipts) (t : ℕ) :
    value r.caller t < 38837 * value r.helper t := by
  obtain ⟨hc, hs, _⟩ := of_decide_eq_true (List.all_eq_true.mp ratio_check r mem)
  have ht := Nat.mul_le_mul_right t hs
  unfold value
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem receipt_h2_upper_ratio {r : Receipt} (mem : r ∈ receipts)
    (hh2 : r.helper.constant % 2304 = 2098) (t : ℕ) :
    value r.caller t < 683 * value r.helper t := by
  obtain ⟨_, _, h2⟩ := of_decide_eq_true (List.all_eq_true.mp ratio_check r mem)
  obtain ⟨hc, hs⟩ := h2 hh2
  have ht := Nat.mul_le_mul_right t hs
  unfold value
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Exact Rebooked/Middle fee obstruction for off-`Shield` H1 helpers (`price ≥ 2^128`) against a
`Shield` caller (`price = 2^30`): fails across all 119 receipts because `B < 38837 * c` and
`2^30 * 38837 < 2^128`. -/
theorem rebooked_off_shield_obstruction {r : Receipt} (mem : r ∈ receipts) (t : ℕ) {pHelper : ℕ}
    (hi : 2 ^ 128 ≤ pHelper) :
    ¬ (pHelper * value r.helper t < 2 ^ 30 * value r.caller t) := by
  have hlt := receipt_upper_ratio mem t
  have h1 : 2 ^ 30 * value r.caller t < 2 ^ 30 * (38837 * value r.helper t) :=
    Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  have h2 : 2 ^ 30 * 38837 ≤ pHelper := le_trans (by norm_num) hi
  have h3 : 2 ^ 30 * (38837 * value r.helper t) ≤ pHelper * value r.helper t := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h2
  omega

/-- Exact Rebooked/Middle fee obstruction for non-`Floor` companion-five helpers (`price ≥ 2^65`:
`Middle \ Floor`, `Keep \ (Floor ∪ Middle)`, or `¬Keep`) against a `Shield` caller (`price = 2^30`):
fails across all 16 companion-five-helper receipts because `B < 683 * c` and `2^30 * 683 < 2^65`. -/
theorem rebooked_nonfloor_h2_obstruction {r : Receipt} (mem : r ∈ receipts)
    (hh2 : r.helper.constant % 2304 = 2098) (t : ℕ) {pHelper : ℕ}
    (hi : 2 ^ 65 ≤ pHelper) :
    ¬ (pHelper * value r.helper t < 2 ^ 30 * value r.caller t) := by
  have hlt := receipt_h2_upper_ratio mem hh2 t
  have h1 : 2 ^ 30 * value r.caller t < 2 ^ 30 * (683 * value r.helper t) :=
    Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
  have h2 : 2 ^ 30 * 683 ≤ pHelper := le_trans (by norm_num) hi
  have h3 : 2 ^ 30 * (683 * value r.helper t) ≤ pHelper * value r.helper t := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h2
  omega

private theorem ap_disjoint {a s r m : ℕ} (h : a % Nat.gcd s m ≠ r % Nat.gcd s m) (q t : ℕ) :
    a + s * q ≠ r + m * t := by
  intro eq
  set g := Nat.gcd s m with hg
  have hs : g ∣ s := hg ▸ Nat.gcd_dvd_left s m
  have hm : g ∣ m := hg ▸ Nat.gcd_dvd_right s m
  have h1 : (a + s * q) % g = a % g := by
    obtain ⟨k, hk⟩ := hs
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h2 : (r + m * t) % g = r % g := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact h (by rw [← h1, eq, h2])

private theorem six_disjoint_check :
    receipts.all (fun r =>
      let a := (r.caller.constant - 82) / 288
      let s := r.caller.slope / 288
      decide (82 + 288 * a = r.caller.constant ∧ 288 * s = r.caller.slope ∧
        a % Nat.gcd s 512 ≠ 226 % Nat.gcd s 512 ∧
        a % Nat.gcd s 2048 ≠ 307 % Nat.gcd s 2048 ∧
        a % Nat.gcd s 8192 ≠ 4775 % Nat.gcd s 8192 ∧
        a % Nat.gcd s 9216 ≠ 6661 % Nat.gcd s 9216 ∧
        a % Nat.gcd s 20736 ≠ 3921 % Nat.gcd s 20736 ∧
        a % Nat.gcd s 73728 ≠ 937 % Nat.gcd s 73728)) = true := by
  decide +kernel

/-- Every one of the 119 `Row314OwnOneSwaps.receipts` callers avoids all six explicit
`Row314CompSixCuts.Six` progressions. -/
theorem all_receipts_avoid_six {r : Receipt} (mem : r ∈ receipts) (q : ℕ) :
    let h := (value r.caller q - 82) / 288
    value r.caller q = 82 + 288 * h ∧
    ¬ (∃ t, h = 226 + 512 * t ∨ h = 307 + 2048 * t ∨ h = 4775 + 8192 * t ∨
            h = 6661 + 9216 * t ∨ h = 3921 + 20736 * t ∨ h = 937 + 73728 * t) := by
  obtain ⟨hb, hbs, h1, h2, h3, h4, h5, h6⟩ :=
    of_decide_eq_true (List.all_eq_true.mp six_disjoint_check r mem)
  have hB : value r.caller q =
      82 + 288 * ((r.caller.constant - 82) / 288 + r.caller.slope / 288 * q) := by
    unfold value
    calc r.caller.constant + r.caller.slope * q
        = (82 + 288 * ((r.caller.constant - 82) / 288)) + (288 * (r.caller.slope / 288)) * q := by
          rw [hb, hbs]
      _ = 82 + 288 * ((r.caller.constant - 82) / 288 + r.caller.slope / 288 * q) := by ring
  have hform : (value r.caller q - 82) / 288 =
      (r.caller.constant - 82) / 288 + r.caller.slope / 288 * q := by
    rw [hB, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨by rw [hform]; exact hB, ?_⟩
  rintro ⟨t, e | e | e | e | e | e⟩
  · exact ap_disjoint h1 q t (hform.symm.trans e)
  · exact ap_disjoint h2 q t (hform.symm.trans e)
  · exact ap_disjoint h3 q t (hform.symm.trans e)
  · exact ap_disjoint h4 q t (hform.symm.trans e)
  · exact ap_disjoint h5 q t (hform.symm.trans e)
  · exact ap_disjoint h6 q t (hform.symm.trans e)

#print axioms flat_compSixRank
#print axioms covered_at_compSixRank
#print axioms open_steps_iff_two_swaps_removed
#print axioms receipt_at_tiered_weight
#print axioms receipt_at_le_fee
#print axioms tiered_covered_step
#print axioms tiered_shield_callback_iff
#print axioms receipt_upper_ratio
#print axioms receipt_h2_upper_ratio
#print axioms rebooked_off_shield_obstruction
#print axioms rebooked_nonfloor_h2_obstruction
#print axioms all_receipts_avoid_six

end CollatzConjecture.Row314OwnOneSwapsPort
