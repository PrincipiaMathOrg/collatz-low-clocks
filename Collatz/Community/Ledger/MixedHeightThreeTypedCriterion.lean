import Collatz.Community.Ledger.MixedHeightThreeRank
import Collatz.Community.Ledger.DeepTypedPurchase

namespace CollatzConjecture.MixedHeightThreeTypedCriterion
open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle Helpers)
open MixedNamedEvenHelper (a c)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private named_price from Collatz.Community.Ledger.EightGateOuterPurchase
open private not_old not_smaller from Collatz.Community.Ledger.ScaledPersistentGates
open private shapes dom Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Discharge the newest exact even frontier at the preserved actual
caller. All its old gates spend the same W₁ wallet. -/
theorem buy_frontier {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bot : Bottom B) (below : TriplingAgreementBelowWith W P B)
    (holes : ∀ d∈DeepTypedPurchase.frontier B, P d ↔ P (9*d-1)) :
    P B ↔ P (9*B-1) := by
  apply ScaledOuterWallet.bottom inv bot below
  apply ScaledResidualRecursion.close inv bot below
  intro d mem
  by_cases bought : d%3456=298 ∧ W d ≤ 128*W B
  · have form : d=EightGateMixedRow.source (d/3456) := by unfold EightGateMixedRow.source;omega
    rw [form] at bought ⊢
    exact EightGateOuterPurchase.pay inv bought.2 below
  by_cases deep : d%3456=298 ∧ W d ≤ DeepTypedWords.gain (d/3456)*W B
  · let q := d/3456
    have form : d=EightGateMixedRow.source q := by dsimp [q,EightGateMixedRow.source];omega
    have fit : W (EightGateMixedRow.source q) ≤ DeepTypedWords.gain q*W B := form ▸ deep.2
    rw [form]
    exact DeepTypedPurchase.pay inv fit below
  exact holes d (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,bought⟩,deep⟩)

private theorem expensive {B d : ℕ} (bottom : Bottom B) (pos : 0 < d)
    (size : B ≤ 64*d) (fee : W d=ExactEvenGatePrice.rate*d) :
    5120*W B < W d := by
  have limit:=cap_rank 1 B (by decide)
  rw [ThreeOriginalPrices.rank_bottom B bottom] at limit
  change W B ≤ 2097152000*B at limit
  have space : (5120*64:ℕ)*2097152000 < ExactEvenGatePrice.rate := by decide +kernel
  have strict := Nat.mul_lt_mul_of_pos_right space pos
  calc
    _ ≤ 5120*(2097152000*B) := Nat.mul_le_mul_left _ limit
    _ ≤ 5120*(2097152000*(64*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = (5120*64*2097152000)*d := by ring
    _ < _ := by rwa [fee]

private theorem gate_member {B : ℕ} (bot : Bottom B) (t : ℕ)
    (inside : c t < 196609*B) (pos : 0 < c t) (size : B ≤ 64*c t) :
    c t ∈ DeepTypedPurchase.frontier B := by
  have pr := expensive bot pos size (named_price t)
  have upper := (ScaledOuterTrajectories.compact bot).2.1
  have row : c t%288=10 := by rw [MixedNamedEvenHelper.named];omega
  have cap : c t < 196609*ScaledOuterTrajectories.top B :=
    inside.trans_le (Nat.mul_le_mul_left _ upper)
  have old : c t ∈ ScaledResidualRecursion.frontier B :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr cap,row,by omega,not_old t⟩,not_smaller t⟩
  have eight : c t ∈ EightGateOuterPurchase.frontier B := mem_filter.mpr
    ⟨old,fun f => Nat.not_lt_of_ge
      (f.2.trans (Nat.mul_le_mul_right _ (by decide : (128:ℕ) ≤ 5120))) pr⟩
  have gain : DeepTypedWords.gain (c t/3456) ≤ 5120 := by
    unfold DeepTypedWords.gain
    split <;> decide
  exact mem_filter.mpr ⟨eight,fun f => Nat.not_lt_of_ge
    (f.2.trans (Nat.mul_le_mul_right _ gain)) pr⟩

/-- An explicit still-open exact gate at every relevant old caller.
A changed rank therefore drops no complete purchase from that criterion. -/
theorem frontier_nonempty {B : ℕ} (bot : Bottom B) (size : (2:ℕ)^810 ≤ B) :
    (DeepTypedPurchase.frontier B).Nonempty := by
  by_cases large : (2:ℕ)^830 ≤ B
  · have pos : 0 < B := (Nat.two_pow_pos 810).trans_le size
    let t := (B.log2-830)/6+10
    have lg := (Nat.le_log2 pos.ne').mpr large
    have low : a t ≤ B.log2 := by dsimp [t,a];omega
    have high : B.log2+1 ≤ a t+6 := by dsimp [t,a];omega
    have bfit : 2^(a t) ≤ B := (Nat.le_log2 pos.ne').mp low
    have large_pow : (2:ℕ)^10 ≤ 2^(a t) := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    have h : B < 64*2^(a t) := by
      have e : B < 2^(a t+6) := Nat.lt_log2_self.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) high)
      rw [pow_add (2:ℕ) (a t) 6] at e
      change B < 2^(a t)*64 at e
      omega
    have lowc : 64*2^(a t) ≤ c t := by unfold c;omega
    have highc : c t < 196609*B := by unfold c;omega
    exact ⟨c t,gate_member bot t highc (by omega) (by omega)⟩
  · have low : (2:ℕ)^824 ≤ c 8 := by
      change (2:ℕ)^824 ≤ 72*2^818-854
      rw [show (824:ℕ)=818+6 by decide,pow_add (2:ℕ) 818 6]
      have h : (2:ℕ)^10 ≤ 2^818 := Nat.pow_le_pow_right (by decide) (by decide)
      change (2:ℕ)^818*64 ≤ 72*2^818-854
      omega
    have high : c 8 ≤ (2:ℕ)^825 := by
      change 72*(2:ℕ)^818-854 ≤ 2^825
      rw [show (825:ℕ)=818+7 by decide,pow_add (2:ℕ) 818 7]
      change 72*(2:ℕ)^818-854 ≤ 2^818*128
      omega
    have bound : B ≤ 64*c 8 := calc
      _ ≤ (2:ℕ)^830 := by omega
      _ = 64*2^824 := by rw [show (830:ℕ)=6+824 by decide,pow_add];rfl
      _ ≤ _ := Nat.mul_le_mul_left _ low
    have inside : c 8 < 196609*B := calc
      _ ≤ 2^825 := high
      _ = 32768*2^810 := by rw [show (825:ℕ)=15+810 by decide,pow_add];rfl
      _ < 196609*2^810 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      _ ≤ _ := Nat.mul_le_mul_left _ size
    exact ⟨c 8,gate_member bot 8 inside ((Nat.two_pow_pos _).trans_le low) bound⟩

private theorem initial_size (k v : ℕ) (g : 73 ≤ k) (p : 0 < v) :
    (2:ℕ)^810 ≤ MixedBundleTrajectory.B k v ∧
    (2:ℕ)^810 ≤ MixedThreeHelperTrajectory.c1 k v ∧
    (2:ℕ)^810 ≤ MixedThreeHelperTrajectory.c2 k v ∧
    (2:ℕ)^810 ≤ MixedThreeHelperTrajectory.c3 k v := by
  have low : (2:ℕ)^803 ≤ 2^(11*k)*v :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ p)
  have base : 0 < (2:ℕ)^803 := Nat.two_pow_pos _
  obtain ⟨lo,h1,h2,h3⟩ := shapes k v
  have r : (2:ℕ)^810=128*2^803 := by rw [show (810:ℕ)=7+803 by decide,pow_add];rfl
  rw [r,lo,h1,h2,h3]
  omega

theorem discounted_frontier {B : ℕ} (bot : Bottom B) (paid : Discount B) :
    (DeepTypedPurchase.frontier B).Nonempty := by
  apply frontier_nonempty bot
  obtain ⟨t,i,_,cases⟩:=paid.1
  obtain ⟨g,p⟩:=dom t i
  obtain ⟨_,h1,h2,h3⟩:=initial_size _ _ g p
  rcases cases with rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3

theorem eliminated_frontier (t i : ℕ) :
    (DeepTypedPurchase.frontier (MixedBundleHeight.parent t i)).Nonempty := by
  have row := MixedBundleHeight.row t i
  apply frontier_nonempty (Or.inl (by omega))
  obtain ⟨g,p⟩:=dom t i
  exact (initial_size _ _ g p).1

/-- Only discounted callers need direct comparisons. The other remaining
callers use the newest finite gate frontier and the original W₁ prices. -/
def Obligation (P : ℕ→Prop) (B : ℕ) : Prop :=
  (Discount B → (P B ↔ P (9*B-1))) ∧
  (¬Discount B → ∀ d∈DeepTypedPurchase.frontier B, P d ↔ P (9*d-1))

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬SeparateWalletCriterion.passes (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    TriplingAgreementBelowWith R P (244+288*k) → Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬SeparateWalletCriterion.passes (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬SeparateWalletCriterion.passes (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro all
    have each {B : ℕ} (bot : Bottom B) (pos : 0 < B) (unit : B%9=1)
        (below : TriplingAgreementBelowWith R P B) : Obligation P B :=
      ⟨fun _ => all B pos unit,fun unchanged =>
        (DeepTypedPurchase.criterion inv).mp all B bot
          (MixedThreeHelperRank.below_at_unchanged unchanged below)⟩
    exact ⟨fun _ _ _ _ _ => each (Or.inl (by omega)) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inl (by omega))) (by omega) (by omega),
      fun _ _ _ => each (Or.inr (Or.inr (by omega))) (by omega) (by omega)⟩
  intro ⟨r224,r303,r314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B) (below : TriplingAgreementBelowWith R P B)
      (req : Obligation P B) : P B ↔ P (9*B-1) := by
    by_cases discounted : Discount B
    · exact req.1 discounted
    exact buy_frontier inv bot (MixedThreeHelperRank.below_at_unchanged discounted below)
      (req.2 discounted)
  exact ⟨fun k ha hs ht hb below => discharge (Or.inl (by omega)) below (r224 k ha hs ht hb below),
    fun i ha hs below => discharge (Or.inr (Or.inl (by omega))) below (r303 i ha hs below),
    fun h ha hs below => discharge (Or.inr (Or.inr (by omega))) below (r314 h ha hs below)⟩

#print axioms frontier_nonempty
#print axioms discounted_frontier
#print axioms eliminated_frontier
#print axioms criterion
end CollatzConjecture.MixedHeightThreeTypedCriterion
