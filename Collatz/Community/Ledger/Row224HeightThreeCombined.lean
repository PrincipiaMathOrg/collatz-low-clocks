import Collatz.Community.Ledger.Row224HeightThreeDirectMerge
import Collatz.Community.Ledger.Row224HeightThreeSignedTransfer
import Collatz.Community.Ledger.OriginalZeroFrontier
import Collatz.Community.Ledger.Row224Original303Transfers

namespace CollatzConjecture.Row224HeightThreeCombined
open ThreeLowPairRank (Q)
open TriplingNineStackedThree (Bottom)
open CollatzSingleHeightReduction (SingleHeight weight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

open Row224HeightThreeSignedTransfer (Receipt Centre old centres)

private def Aligned (r : Receipt) : Prop := 2^26 ∣ r.period ∧ r.seed % 2^26 = 67108862

private instance (r : Receipt) : Decidable (Aligned r) := by
  unfold Aligned
  infer_instance

private theorem aligned_centres : centres.all (fun c => decide (Aligned c.receipt)) = true := by
  decide +kernel

private theorem aligned_residue {t : ℕ} (hit : Row224HeightThreeSignedTransfer.covered t = true) :
    t % 2^26 = 67108862 := by
  have use {r : Receipt} (h : Aligned r) (matchHit : r.matches t = true) :
      t % 2^26 = 67108862 := by
    have ht : t % r.period = r.seed := of_decide_eq_true matchHit
    rw [← Nat.mod_mod_of_dvd t h.1, ht, h.2]
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact use (by decide : Aligned old) h
  · obtain ⟨c,mem,matchHit⟩ := List.any_eq_true.mp h
    exact use (of_decide_eq_true (List.all_eq_true.mp aligned_centres c mem)) matchHit

theorem disjoint {t : ℕ} (hit : Row224HeightThreeSignedTransfer.covered t = true) :
    Row224HeightThreeDirectMerge.covered 26 t = false := by
  rw [←Row224HeightThreeDirectMerge.period 26 t, aligned_residue hit]
  decide +kernel

theorem outside_power_family {y : ℕ} (pos : 0 < y) (a : ℕ) :
    2^51 * 9 * y - 908 + 12 ≠ 2^a := by
  have shape : 2^51 * 9 * y - 908 + 12 = 256 * (2^43 * 9 * y - 4) + 128 := by omega
  intro eq
  by_cases small : a ≤ 7
  · have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) small
    omega
  · have dvd : (256 : ℕ) ∣ 2^a := Nat.pow_dvd_pow 2 (show 8 ≤ a by omega)
    rw [←eq,shape] at dvd
    have modZero := Nat.dvd_iff_mod_eq_zero.mp dvd
    omega

def Remaining (d L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, Row224HeightThreeDirectMerge.covered d t = false →
    Row224HeightThreeSignedTransfer.covered t = false →
    TriplingAgreementBelowWith (weight L) P (244 + 576 * t) → Q P (244 + 576 * t)

theorem single_height_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (d L : ℕ) :
    SingleHeight L P ↔ Remaining d L P := by
  constructor
  · intro all t _ _ below
    exact all t below
  · intro pay
    apply (Row224HeightThreeSignedTransfer.single_height_iff_remaining inv L).mpr
    intro t signed below
    cases free : Row224HeightThreeDirectMerge.covered d t with
    | true => exact Row224HeightThreeDirectMerge.paid inv free
    | false => exact pay t free signed below

theorem open_steps_iff_remaining {L : ℕ} (big : 2 ^ 31 < L) (d : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining d L ReachesOne :=
  (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (single_height_iff_remaining invariant d L)

open EvenCoverActualParent (W)

def extra (b : ℕ) : Bool :=
  decide (b % 576 = 244) &&
    ((Row224HeightThreeDirectMerge.covered 26 (b / 576) ||
      Row224HeightThreeSignedTransfer.covered (b / 576)) || Row224Original303Transfers.covered (b / 576))

def additions (b : ℕ) : Bool :=
  (OriginalSinglePurchase.covers b || OriginalZeroFrontier.covers b) || extra b

def originalRoot (b : ℕ) : Bool := MixedCurrentParentUnion.root b || additions b

def originalFrontier := BoundedRepresentativePurchase.guarded originalRoot
  MixedCurrentParentUnion.callbacks ReverseTypedFrontier.size

theorem retains_original {b : ℕ} (hit : OriginalZeroFrontier.root b = true) :
    originalRoot b = true := by
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl h)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inl h)))

private theorem extra_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (hit : extra b = true) (below : TriplingAgreementBelowWith W P b) : Q P b := by
  obtain ⟨row,hit⟩ := Bool.and_eq_true_iff.mp hit
  have phase : b % 576 = 244 := of_decide_eq_true row
  have eq : Row224HeightThreeSignedTransfer.caller (b / 576) = b := by
    unfold Row224HeightThreeSignedTransfer.caller
    omega
  have use : TriplingAgreementBelowWith W P (Row224HeightThreeSignedTransfer.caller (b / 576)) := by
    rw [eq]
    exact below
  rw [← eq]
  rcases Bool.or_eq_true_iff.mp hit with earlier | old303
  · rcases Bool.or_eq_true_iff.mp earlier with free | signed
    · exact Row224HeightThreeDirectMerge.paid inv free
    · exact Row224HeightThreeSignedTransfer.original_covered_paid inv _ signed use
  · exact Row224Original303Transfers.paid inv old303 use

theorem original_criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ originalFrontier b, Q P d) := by
  apply MixedCurrentParentUnion.extend (IndependentParentFrontier.refl _)
    (fun b _ => ReverseTypedFrontier.short b) ReverseTypedFrontier.supports inv additions
  intro b _ below hit
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact OriginalSinglePurchase.pay inv h below
    · exact OriginalZeroFrontier.pay inv h below
  · exact extra_paid inv h below

#print axioms open_steps_iff_remaining
#print axioms disjoint
#print axioms outside_power_family
#print axioms retains_original
#print axioms original_criterion
end CollatzConjecture.Row224HeightThreeCombined
