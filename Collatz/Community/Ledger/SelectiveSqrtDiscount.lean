import Collatz.Community.Ledger.SublinearPhiCatalogueBridge

/-! # Selective square-root discount of the actual one-family rank

`W c = c − ⌊√c⌋` on the class `H : c ≡ 82 (mod 576)` and `W c = V c` everywhere else, where `V` is
the actual one-family rank `OneFamilyChainEndToEnd.V` (`c` on S, `1769481 c` off S).

* `W_at_S`: on genuine S, `W B = V B = B`.
* `replay`: every strict original comparison `V c < V B` at a genuine S buyer survives at `W`.
* `added_iff`: the new comparisons at an S buyer are exactly the H units `c` with
  `c − ⌊√c⌋ < B ≤ 1769481 c` (the discounted comparison is cast to `ℤ`).
* `gain_at_large_S`, `cofinal_gain`: arbitrarily large size excess `c − B` at genuine S buyers,
  from the canonical Mersenne progression and the threshold `(576(N+2)+1)² ≤ B`.
* `not_size_like`: along the off-S, off-H progression `c = 1 + 576 t`, `W c = 1769481 c`,
  so `W` is not `n + o(n)` there. Only the H class is discounted.
* `below_iff`: Below at `W` is the original Below at `V` plus the added H labels, which remain
  hypotheses (`AddedBelow`); `stepOnS_of_discounted` needs both. -/

namespace CollatzConjecture.SelectiveSqrtDiscount

open SublinearPhiGainDichotomy (SRow H VH Below H_disjoint_S H_positive_unit)
open SublinearPhiCatalogueBridge (actual_row actual_rank_at_S actual_rank_off_S
  actual_rank_floor)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V StepOnS)

/-- The selectively discounted rank. -/
def W (c : ℕ) : ℤ := if H c then (c : ℤ) - (Nat.sqrt c : ℤ) else (V c : ℤ)

theorem W_of_H {c : ℕ} (hc : H c) : W c = (c : ℤ) - (Nat.sqrt c : ℤ) := by
  simp [W, hc]

theorem W_of_not_H {c : ℕ} (hc : ¬H c) : W c = V c := by
  simp [W, hc]

theorem not_S_of_H {c : ℕ} (hc : H c) : ¬S c := fun s => H_disjoint_S hc (actual_row s)

/-- On genuine S the discount does nothing: `W B = V B = B`. -/
theorem W_at_S {B : ℕ} (s : S B) : W B = B ∧ V B = B := by
  have nh : ¬H B := fun h => not_S_of_H h s
  exact ⟨by rw [W_of_not_H nh, actual_rank_at_S s], actual_rank_at_S s⟩

theorem W_le_V (c : ℕ) : W c ≤ V c := by
  unfold W
  split_ifs
  · have := actual_rank_floor c
    have : (c : ℤ) ≤ V c := by exact_mod_cast this
    have : (0:ℤ) ≤ (Nat.sqrt c : ℤ) := by positivity
    linarith
  · exact le_rfl

/-- Every strict original comparison at a genuine S buyer survives. -/
theorem replay {B c : ℕ} (s : S B) (afford : V c < V B) : W c < W B := by
  rw [(W_at_S s).1]
  rw [actual_rank_at_S s] at afford
  exact (W_le_V c).trans_lt (by exact_mod_cast afford)

/-- The exact new comparisons at a genuine S buyer. -/
theorem added_iff {B c : ℕ} (s : S B) :
    (W c < W B ∧ V B ≤ V c) ↔
      H c ∧ (c : ℤ) - (Nat.sqrt c : ℤ) < B ∧ B ≤ 1769481 * c := by
  rw [(W_at_S s).1, actual_rank_at_S s]
  by_cases hc : H c
  · rw [W_of_H hc, actual_rank_off_S (not_S_of_H hc)]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · rw [W_of_not_H hc]
    simp only [hc, false_and, iff_false, not_and, not_le]
    intro lt
    exact_mod_cast lt

theorem W_eq_VH_of_H {c : ℕ} (hc : H c) : W c = VH c := by
  rw [W_of_H hc]
  unfold VH SublinearPhiGainDichotomy.phiH
  rw [if_pos hc]; ring

theorem W_eq_VH_at_S {B : ℕ} (s : S B) : W B = VH B := by
  have nh : ¬H B := fun h => not_S_of_H h s
  rw [(W_at_S s).1]
  unfold VH SublinearPhiGainDichotomy.phiH
  rw [if_neg nh]; ring

/-- Above any sufficiently large genuine S buyer there is an H unit with prescribed minimum size
    excess that is a new comparison at `W`. -/
theorem gain_at_large_S {B : ℕ} (s : S B) (N : ℕ)
    (large : (576*(N+2)+1)^2 ≤ B) : ∃ c : ℕ, H c ∧ B < c ∧ N < c-B ∧
      W c < W B ∧ V B ≤ V c := by
  obtain ⟨c, hc, order, gap, gain, price⟩ :=
    SublinearPhiCatalogueBridge.gain_at_large_S s N large
  exact ⟨c, hc, order, gap, by rw [W_eq_VH_of_H hc, W_eq_VH_at_S s]; exact gain, price⟩

/-- Arbitrarily large gains at arbitrarily large genuine S members. -/
theorem cofinal_gain (N M : ℕ) : ∃ B c : ℕ, M < B ∧ S B ∧ H c ∧ B < c ∧
    N < c-B ∧ W c < W B ∧ V B ≤ V c := by
  obtain ⟨B, c, big, s, hc, order, gap, gain, price⟩ :=
    SublinearPhiCatalogueBridge.cofinal_actual_gain N M
  exact ⟨B, c, big, s, hc, order, gap,
    by rw [W_eq_VH_of_H hc, W_eq_VH_at_S s]; exact gain, price⟩

/-- `W` is not `n + o(n)`: on the off-S, off-H progression `1 + 576 t` it is `1769481 n`. -/
theorem not_size_like (t : ℕ) :
    ¬H (1 + 576*t) ∧ ¬S (1 + 576*t) ∧ W (1 + 576*t) = 1769481 * (1 + 576*t) := by
  have nh : ¬H (1 + 576*t) := by change ¬((1 + 576*t) % 576 = 82); omega
  have ns : ¬S (1 + 576*t) := fun s => by
    have : (1 + 576*t) % 144 = 10 := actual_row s
    omega
  refine ⟨nh, ns, ?_⟩
  rw [W_of_not_H nh, actual_rank_off_S ns]
  push_cast; ring

theorem not_size_like_excess (t : ℕ) :
    W (1 + 576*t) - (1 + 576*t : ℕ) = 1769480 * (1 + 576*t : ℕ) := by
  rw [(not_size_like t).2.2]; push_cast; ring

/-- The added labels at `W`, beyond the original Below at `V`. They remain hypotheses. -/
def AddedBelow (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → H c → (c : ℤ) - (Nat.sqrt c : ℤ) < B → B ≤ 1769481 * c → Q P c

theorem below_iff {P : ℕ → Prop} {B : ℕ} (s : S B) :
    Below W (Q P) B ↔ TriplingAgreementBelowWith V P B ∧ AddedBelow P B := by
  constructor
  · intro below
    refine ⟨fun c pos unit pay => below c pos unit (replay s pay), ?_⟩
    intro c pos hc gap price
    have unit := (H_positive_unit hc).2
    have := (added_iff s).2 ⟨hc, gap, price⟩
    exact below c pos unit this.1
  · rintro ⟨below, added⟩ c pos unit pay
    by_cases h : V c < V B
    · exact below c pos unit h
    · obtain ⟨hc, gap, price⟩ := (added_iff s).1 ⟨pay, Nat.le_of_not_gt h⟩
      exact added c pos hc gap price

/-- The discounted callback at genuine S buyers. -/
def DiscountedStepOnS : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B →
    Below W (Q P) B → Q P B

/-- Discharge of the added H labels from the original induction hypothesis. -/
def AddedRule : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B →
    TriplingAgreementBelowWith V P B → AddedBelow P B

theorem stepOnS_of_discounted (catalogue : DiscountedStepOnS) (added : AddedRule) :
    StepOnS := by
  intro P inv B pos s below
  exact catalogue P inv B pos s ((below_iff s).2 ⟨below, added P inv B pos s below⟩)


end CollatzConjecture.SelectiveSqrtDiscount
