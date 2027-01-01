import Collatz.Community.Ledger.Row314CheapOneCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.Row314Shield226Buyer

namespace CollatzConjecture.Row314Floor127Window
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

/-- Stock-rank version of `Row314CheapOne.cheap_leaf`: the gate is bought at
    price 1 via the Floor clause (instead of the FootRank LowForm price), while
    the caller still costs at least `low = 2^30`. -/
theorem stock_leaf {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (book : Row314CheapOne.Book f clock gs) (t : ℕ)
    (live : Live (value f t))
    (below : TriplingAgreementBelowWith
      (Row314TwoFamilyIndependentFootprints.weight L) P (value f t))
    (gatefloor : ∀ g ∈ gs, Row314StratifiedPrice.Floor LowDonors (value g.form t)) :
    Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t % 288 = 82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have floor := gatefloor g hg
  have keep : Row314StratifiedPrice.Keep LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (value g.form t) :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor)
  have paid : Row314TwoFamilyPrice.price Row314TwoFamilyIndependentFootprints.CheapSix
      Row314TwoFamilyIndependentFootprints.Shield LowDonors
      Row314TwoFamilyIndependentFootprints.Donors grade (value g.form t) = 1 := by
    rw [Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade gc (low_at lo t) keep floor
  have callerprice : low ≤ Row314TwoFamilyPrice.price
      Row314TwoFamilyIndependentFootprints.CheapSix
      Row314TwoFamilyIndependentFootprints.Shield LowDonors
      Row314TwoFamilyIndependentFootprints.Donors grade (value f t) := by
    rw [Row314TwoFamilyPrice.off_six grade (by omega)]
    by_cases hit : Row314TwoFamilyIndependentFootprints.Shield (value f t)
    · rw [Row314FlexiblePrice.at_low grade br hit]
    · rw [Row314FlexiblePrice.at_grade grade br hit]
      exact (Nat.le_mul_of_pos_right low (by decide : 0 < Row314CompSixRank.scale)).trans
        (Row314FootRank.factor_ge _)
  have size : value g.form t < low * value f t := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  show Row314TwoFamilyIndependentFootprints.weight L (value g.form t) <
    Row314TwoFamilyIndependentFootprints.weight L (value f t)
  simp only [Row314TwoFamilyIndependentFootprints.weight, Row314TwoFamilyPrice.weight,
    Row314TariffBottom.weight, ThreeRow314Price.at_open314 gl gr,
    ThreeRow314Price.at_open314 live (by omega), paid, Nat.one_mul]
  exact size.trans_le (Nat.mul_le_mul_right _ callerprice)

/-- The buyer progression for ray 136 at z = 9u meets the CompanionBook gate
    b729_54[16] exactly on u = 20838 (mod 177147), giving Foot. -/
theorem foot_buyer_136 (v : ℕ) :
    Row314FootRank.Foot (16727698 + 4831838208 * (20838 + 177147 * v)) := by
  refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54,
    ⟨⟨14031830674,13060694016⟩,13,false⟩, by simp [Row314FootRank.b729_54.eq_1], ?_⟩
  show (16727698 + 4831838208 * (20838 + 177147 * v)) % 13060694016 =
    14031830674 % 13060694016
  have h : 16727698 + 4831838208 * (20838 + 177147 * v) =
      971136658 + 13060694016 * (7709 + 65536 * v) := by ring
  rw [h, Nat.add_mul_mod_self_left]

theorem foot_buyer_4094 (v : ℕ) :
    Row314FootRank.Foot (4020305554 + 38654705664 * (166256 + 177147 * v)) := by
  refine ⟨Row314FootRank.b729_54, Row314FootRank.CompanionBook.of729_54,
    ⟨⟨14031830674,13060694016⟩,13,false⟩, by simp [Row314FootRank.b729_54.eq_1], ?_⟩
  show (4020305554 + 38654705664 * (166256 + 177147 * v)) % 13060694016 =
    14031830674 % 13060694016
  have h : 4020305554 + 38654705664 * (166256 + 177147 * v) =
      971136658 + 13060694016 * (492055 + 524288 * v) := by ring
  rw [h, Nat.add_mul_mod_self_left]

/-- Floor127 subclass purchase, ray 136: caller h = 136 + 39366*(20838+177147v),
    i.e. h = 820308844 + 6973568802*v, bought at the stock weight. -/
theorem ray136_floor127 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (v : ℕ) (live : Live (39250 + 1259712 * (9 * (20838 + 177147 * v))))
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight L) P
      (39250 + 1259712 * (9 * (20838 + 177147 * v)))) :
    Q P (39250 + 1259712 * (9 * (20838 + 177147 * v))) := by
  apply stock_leaf inv (f := ⟨39250,1259712⟩) (clock := 6)
    (gs := [⟨⟨9409330,301989888⟩,25,false⟩]) (by decide +kernel)
    (9 * (20838 + 177147 * v)) live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  refine Or.inr (Or.inl ⟨113 + 32768 * (20838 + 177147 * v), ?_, ?_⟩)
  · show 9409330 + 301989888 * (9 * (20838 + 177147 * v)) =
      82 + 288 * (127 + 288 * (113 + 32768 * (20838 + 177147 * v)))
    ring
  · have h : 82 + 288 * (226 + 512 * (113 + 32768 * (20838 + 177147 * v))) =
        16727698 + 4831838208 * (20838 + 177147 * v) := by ring
    change Row314FootRank.Foot (82 + 288 * (226 + 512 * (113 + 32768 * (20838 + 177147 * v))))
    rw [h]
    exact foot_buyer_136 v

theorem ray4094_floor127 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (v : ℕ) (live : Live (1179154 + 1259712 * (9 * (166256 + 177147 * v))))
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight L) P
      (1179154 + 1259712 * (9 * (166256 + 177147 * v)))) :
    Q P (1179154 + 1259712 * (9 * (166256 + 177147 * v))) := by
  apply stock_leaf inv (f := ⟨1179154,1259712⟩) (clock := 6)
    (gs := [⟨⟨2261421874,2415919104⟩,28,false⟩]) (by decide +kernel)
    (9 * (166256 + 177147 * v)) live below
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  refine Or.inr (Or.inl ⟨27264 + 262144 * (166256 + 177147 * v), ?_, ?_⟩)
  · show 2261421874 + 2415919104 * (9 * (166256 + 177147 * v)) =
      82 + 288 * (127 + 288 * (27264 + 262144 * (166256 + 177147 * v)))
    ring
  · have h : 82 + 288 * (226 + 512 * (27264 + 262144 * (166256 + 177147 * v))) =
        4020305554 + 38654705664 * (166256 + 177147 * v) := by ring
    change Row314FootRank.Foot (82 + 288 * (226 + 512 * (27264 + 262144 * (166256 + 177147 * v))))
    rw [h]
    exact foot_buyer_4094 v

#print axioms stock_leaf
#print axioms ray136_floor127
#print axioms ray4094_floor127
end CollatzConjecture.Row314Floor127Window
