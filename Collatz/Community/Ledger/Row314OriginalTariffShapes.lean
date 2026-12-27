import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314OriginalWallet

namespace CollatzConjecture.Row314OriginalTariffShapes

set_option exponentiation.threshold 3000

namespace PriceIsolation
def Light (W : ℕ → ℕ) (n : ℕ) : Prop :=
  n % 576 = 82 ∧ W n = n

def ExternalLight (W : ℕ → ℕ) (K n : ℕ) : Prop :=
  n % 576 = 370 ∧ W n = K*n

def Heavy (W : ℕ → ℕ) (K n : ℕ) : Prop :=
  n % 576 = 82 ∧ W n = (K*2^30)*n

def Bulk (W : ℕ → ℕ) (n : ℕ) : Prop :=
  (2:ℕ)^32 ∣ W n

private theorem mod_four {n r : ℕ} (row : n % 576 = r) : n % 4 = r % 4 := by
  rw [←row, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 576)]

private theorem external_residue {W : ℕ → ℕ} {K n : ℕ} (scale : K % 576 = 1)
    (form : ExternalLight W K n) : W n % 576 = 370 := by
  rw [form.2, Nat.mul_mod, scale, form.1]

private theorem heavy_residue {W : ℕ → ℕ} {K n : ℕ} (scale : K % 576 = 1)
    (form : Heavy W K n) : W n % 2^32 = 2^31 := by
  have k : K % 4 = 1 := mod_four scale
  have nn : n % 4 = 2 := mod_four form.1
  have prod : (K*n) % 4 = 2 := by
    rw [Nat.mul_mod, k, nn]
  let d := (K*n)/4
  have decompose : K*n = 4*d+2 := by
    dsimp [d]
    omega
  have eq : W n = 2^32*d+2^31 := by
    calc
      W n = 2^30*(K*n) := by rw [form.2]; ring
      _ = 2^32*d+2^31 := by rw [decompose]; ring
  rw [eq]
  norm_num [Nat.add_mod]

private theorem heavy_mod_four {W : ℕ → ℕ} {K n : ℕ}
    (form : Heavy W K n) : W n % 4 = 0 := by
  rw [form.2]
  rw [show K*2^30*n = 4*(K*2^28*n) by ring]
  exact Nat.mul_mod_right _ _

private theorem bulk_mod_four {W : ℕ → ℕ} {n : ℕ} (form : Bulk W n) : W n % 4 = 0 :=
  Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ (2:ℕ)^32).trans form)

/-- Once the four exact tariff shapes and the two live shapes are known,
    each live original fee has a singleton fibre among all indices. -/
theorem unique {W : ℕ → ℕ} {K b c : ℕ} (scale : K % 576 = 1)
    (buyer : Light W b ∨ Heavy W K b)
    (helper : Light W c ∨ ExternalLight W K c ∨ Heavy W K c ∨ Bulk W c)
    (same : W c = W b) : c = b := by
  rcases buyer with light | heavy
  · have bm : W b % 576 = 82 := by simpa only [light.2] using light.1
    have b4 : W b % 4 = 2 := mod_four bm
    rcases helper with cl | ex | hc | bulk
    · exact cl.2.symm.trans (same.trans light.2)
    · have cm := external_residue scale ex
      omega
    · have h4 := heavy_mod_four hc
      omega
    · have h4 := bulk_mod_four bulk
      omega
  · have b4 := heavy_mod_four heavy
    have b32 := heavy_residue scale heavy
    rcases helper with cl | ex | ch | bulk
    · have cm : W c % 576 = 82 := by simpa only [cl.2] using cl.1
      have c4 : W c % 4 = 2 := mod_four cm
      omega
    · have c4 : W c % 4 = 2 := mod_four (external_residue scale ex)
      omega
    · have kpos : 0 < K := by omega
      have factor : 0 < K*2^30 := by positivity
      have prod : (K*2^30)*c = (K*2^30)*b := ch.2.symm.trans (same.trans heavy.2)
      exact Nat.eq_of_mul_eq_mul_left factor prod
    · have c32 : W c % 2^32 = 0 := Nat.mod_eq_zero_of_dvd bulk
      omega

#print axioms unique
end PriceIsolation

namespace ExactFeeShapes
def FeeShape (b fee : ℕ) : Prop :=
  (b%576=370 ∧ fee=1) ∨ (b%576=82 ∧ fee=2^30) ∨ (2:ℕ)^32 ∣ fee

set_option exponentiation.threshold 3000

private theorem grade_divisible (k : ℕ) : (2:ℕ)^32 ∣ Row314FootRank.factor k := by
  unfold Row314FootRank.factor
  exact Nat.pow_dvd_pow 2 (by omega)

private theorem foot_shape (G : ℕ → ℕ) {b : ℕ} (row : b%288=82) :
    FeeShape b (Row314FootRank.price G b) := by
  classical
  unfold Row314FootRank.price
  split_ifs with raised six one foot
  · exact .inr (.inr (dvd_mul_of_dvd_left (by decide +kernel) _))
  · exact .inr (.inr (by decide +kernel))
  · exact .inr (.inl ⟨one, rfl⟩)
  · exact .inr (.inr (grade_divisible _))
  · exact .inl ⟨by omega, rfl⟩

private theorem stratified_shape (A X : ℕ → Prop) (G : ℕ → ℕ) {b : ℕ} (row : b%288=82) :
    FeeShape b (Row314StratifiedPrice.price A X G b) := by
  classical
  by_cases five : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b
  · rw [Row314StratifiedPrice.price, ite_eq_left five]
    by_cases keep : Row314StratifiedPrice.Keep A X b
    · rw [ite_eq_right (not_not_intro keep)]
      by_cases floor : Row314StratifiedPrice.Floor A b
      · rw [ite_eq_left floor]
        have address := five.1
        exact .inl ⟨by omega, rfl⟩
      · rw [ite_eq_right floor]
        split
        · exact .inr (.inr (by decide +kernel))
        · exact .inr (.inr (by decide +kernel))
    · rw [ite_eq_left keep]
      have div : (2:ℕ)^32 ∣ Row314StratifiedPrice.highCharge :=
        dvd_mul_of_dvd_left (by decide +kernel : (2:ℕ)^32 ∣ Row314StratifiedPrice.baseCharge) _
      exact .inr (.inr div)
  · rw [Row314StratifiedPrice.price, ite_eq_right five]
    exact foot_shape G row

private theorem flexible_shape (S A X : ℕ → Prop) (G : ℕ → ℕ) {b : ℕ} (row : b%288=82) :
    FeeShape b (Row314FlexiblePrice.price S A X G b) := by
  classical
  unfold Row314FlexiblePrice.price
  split_ifs with one shield
  · exact .inr (.inl ⟨one, rfl⟩)
  · exact .inr (.inr (grade_divisible _))
  · exact stratified_shape A X G row

theorem fee_shape (R S A X : ℕ → Prop) (G : ℕ → ℕ) {b : ℕ} (row : b%288=82) :
    FeeShape b (Row314TwoFamilyPrice.price R S A X G b) := by
  classical
  unfold Row314TwoFamilyPrice.price
  split
  · exact .inr (.inr (by decide +kernel))
  · exact flexible_shape S A X G row

#print axioms fee_shape
end ExactFeeShapes

open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314ResidualBuyerRank (Live)
open Row314TwoFamilyIndependentPointed (fee)

/-- Every old-fee entry lies in one of the four numerical tariff strata. -/
theorem original_shape (c : ℕ) :
    PriceIsolation.Light old c ∨ PriceIsolation.ExternalLight old K c ∨
      PriceIsolation.Heavy old K c ∨ PriceIsolation.Bulk old c := by
  classical
  let selected := Thin43Transport.Mark
  let cap := Row314TariffBottom.ceiling Row314FootRank.high
  by_cases gate : ThreeRow224Price.Live c ∧ c%288=82
  · have price : old c = Row314OwnTwoLift.subsetFee selected fee K c * c :=
      ThreeRow314Price.at_open314 gate.1 gate.2
    by_cases hit : selected c
    · exact .inl ⟨hit.1.1, Thin43Transport.marked hit⟩
    · have retained : old c = (K * fee c) * c := by
        simpa only [Row314OwnTwoLift.subsetFee, ite_eq_right hit] using price
      have shape : ExactFeeShapes.FeeShape c (fee c) := ExactFeeShapes.fee_shape _ _ _ _ _ gate.2
      rcases shape with light | heavy | multiple
      · exact .inr (.inl ⟨light.1, by simpa only [light.2, Nat.mul_one] using retained⟩)
      · exact .inr (.inr (.inl ⟨heavy.1, by simpa only [heavy.2] using retained⟩))
      · right
        right
        right
        unfold PriceIsolation.Bulk
        rw [retained]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right multiple _) _
  · have price : old c = (K*cap) * Row224FourHeights.weight ThreeRow224Closed.scale c :=
      ThreeRow314Price.at_protected gate
    have capMultiple : (2:ℕ)^32 ∣ cap :=
      dvd_mul_of_dvd_left (by decide +kernel : (2:ℕ)^32 ∣ Row314FootRank.high) _
    right
    right
    right
    unfold PriceIsolation.Bulk
    rw [price]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right capMultiple _) _

/-- The live original fee strata are the marked face and the retained
    H1 shield fee. Their fibres exclude every other natural index. -/
theorem live_price_isolated {b c : ℕ} (buyer : Live b) (same : old c = old b) : c=b := by
  obtain ⟨h, rfl, source⟩ := buyer
  have phase : Row314CommonRank.parent h % 576 = 82 :=
    (Row314ResidualBuyerRank.live_facts ⟨h, rfl, source⟩).1
  have buyerFee : PriceIsolation.Light old (Row314CommonRank.parent h) ∨
                  PriceIsolation.Heavy old K (Row314CommonRank.parent h) := by
    classical
    by_cases mark : Thin43Transport.Mark (Row314CommonRank.parent h)
    · exact .inl ⟨phase, Thin43Transport.marked mark⟩
    · exact .inr ⟨phase, by
        simpa only [Nat.mul_assoc] using (Thin43Transport.source_price source mark).2.2⟩
  exact PriceIsolation.unique (by decide +kernel : K%576=1) buyerFee (original_shape c) same

#print axioms original_shape
#print axioms live_price_isolated

open Row314CertifiedBudgetRank (Supports weight)
open Row314ResidualBuyerRank (rank)
open Row314ExternalBudget (previous)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

private theorem equal_previous_of_tied {b c : ℕ} (buyer : Live b)
    (tied : rank c = rank b) : previous c = previous b := by
  classical
  have head : rank b = 2 * previous b + 1 :=
    Row314CertifiedBudgetRank.at_protected (not_not_intro buyer : ¬¬Live b)
  by_cases discounted : Row314CertifiedBudgetRank.Discounted previous (fun n => ¬Live n) c
  · have even : rank c = 2 * Row314CertifiedBudgetRank.budget previous (fun n => ¬Live n) c := by
      change weight previous (fun n => ¬Live n) c = _
      simp [Row314CertifiedBudgetRank.weight, discounted]
    omega
  · have tail : rank c = 2 * previous c + 1 := by
      change weight previous (fun n => ¬Live n) c = _
      simp [Row314CertifiedBudgetRank.weight, discounted]
    omega

/-- Global replay of the strict old comparison order cannot prove an
    actual failed callback at the original-price live buyer. A new
    tied request is either impossible or already has prepaid support. -/
theorem failed_replay_iff {V : ℕ → ℕ} {b : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (buyer : Live b)
    (replay : ∀ x y, rank x < rank y → V x < V y) :
    (Below V P b ∧ ¬Q P b) ↔ (Below rank P b ∧ ¬Q P b) := by
  classical
  constructor
  · rintro ⟨new, fail⟩
    exact ⟨fun c cp cu oldFee => new c cp cu (replay c b oldFee), fail⟩
  · rintro ⟨base, fail⟩
    have retained := Row314OriginalWallet.failed_retains inv base fail
    have previousBelow : Below previous P b := by
      intro y positive unit fee
      exact base y positive unit
        ((Row314BudgetRankFusion.edge (not_not_intro buyer : ¬¬Live b)).mpr (.inl fee))
    refine ⟨?_, fail⟩
    intro c positive unit new
    rcases lt_trichotomy (rank c) (rank b) with oldFee | tied | reversed
    · exact base c positive unit oldFee
    · have equalFee := equal_previous_of_tied buyer tied
      by_cases same : previous c = old c
      · have address := live_price_isolated buyer (same.symm.trans (equalFee.trans retained))
        subst c
        exact (lt_irrefl _ new).elim
      · have prepaid : c ≤ old c ∧ Row314PrepaidRank.Certificate old c := by
          by_contra absent
          apply same
          change Row314PrepaidRank.weight old c = old c
          simp [Row314PrepaidRank.weight, absent]
        have absolute : previous b=c :=
          equalFee.symm.trans (Row314PrepaidRank.at_prepaid prepaid.1 prepaid.2)
        have oldSupport : Supports old c (previous b) := by
          rw [absolute]
          exact prepaid.2
        exact (Row314OriginalWallet.supports_iff.mpr oldSupport) P inv previousBelow
    · exact (lt_asymm new (replay b c reversed)).elim

/-- No global retention theorem on all Source entries is needed for
    the exact callback obstruction to strict-order-preserving repricing. -/
theorem callback_replay_iff {V : ℕ → ℕ} {b : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (buyer : Live b)
    (replay : ∀ x y, rank x < rank y → V x < V y) :
    (Below V P b → Q P b) ↔ (Below rank P b → Q P b) := by
  classical
  constructor
  · intro complete base
    by_contra fail
    exact fail (complete ((failed_replay_iff inv buyer replay).mpr ⟨base, fail⟩).1)
  · intro complete new
    exact complete (fun c positive unit fee => new c positive unit (replay c b fee))

#print axioms failed_replay_iff
#print axioms callback_replay_iff

end CollatzConjecture.Row314OriginalTariffShapes
