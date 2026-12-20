import Collatz.Community.Ledger.Cell28InteriorPrice
import Collatz.Community.Ledger.AffineHelperChain

/-! Cell 28, deep side-entrant Interior class t = 212651 mod 2^18 (n-797c2a5beb, part
lean-ebd9cde90c3d). Caller B = TwoHelperCatalog.B 4 (212651 + 2^18 z) and helper
H z = 36769282507581608427653170 + 2^25·3^38 z, crossed contacts
T^59 B = T^21 (9H−1) and T^59 (9B−1) = T^21 H. H lies in Interior gate b41472_22194[0]
(161613874 mod 301989888), B is a Called gate (Cell28InteriorPrice.reverse_edge), so both cost 1
at the MiddleFootprints and BuyerFootprints weights and W H < W B: the crossed purchase
`Original54CrossedRank.Swapped` holds and one old-below comparison buys B's tripling pair. -/

namespace CollatzConjecture.Cell28DeepInterior18
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open AffineHelperChain (Chain Hop)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- The chain literal: caller lower arm at clock 59 enters H on its upper arm (clock 21) and
leaves on its lower arm (clock 21) into the caller's upper arm at clock 59. -/
def cell28_deep18 : Chain :=
  ⟨⟨107358425129128812223364146, 2^63*3^15⟩, 59,
    [⟨⟨36769282507581608427653170, 2^25*3^38⟩, true, 21, 21⟩], 59⟩

theorem valid : cell28_deep18.Valid := by decide +kernel
theorem small : cell28_deep18.Small := by decide +kernel

def tz (z : ℕ) : ℕ := 212651 + 262144*z
def H (z : ℕ) : ℕ := 36769282507581608427653170 + 45327062102741611286888448*z

theorem caller_eq (z : ℕ) : TwoHelperCatalog.B 4 (tz z) = value cell28_deep18.caller z := by
  show 19051242651603663922+504857282956046106624*(212651 + 262144*z) =
    107358425129128812223364146 + 2^63*3^15*z
  norm_num; omega

theorem helper_eq (z : ℕ) : H z = value ⟨36769282507581608427653170, 2^25*3^38⟩ z := by
  show _ = 36769282507581608427653170 + 2^25*3^38*z
  unfold H; norm_num

theorem interior (z : ℕ) : Row314JointInterior.Donors (H z) := by
  refine ⟨Row314JointInterior.b41472_22194,.b41472_22194Path,
    Row314JointInterior.b41472_22194[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (36769282507581608427653170 + 45327062102741611286888448*z) % 301989888 = 463603762 % 301989888
  omega

theorem helper_five (z : ℕ) : H z % 2304 = 2098 ∧ ¬Row314OwnThreeFourFive.Raised (H z) ∧
    0 < H z ∧ H z % 9 = 1 := by
  unfold H Row314OwnThreeFourFive.Raised; omega

theorem buyer_five (z : ℕ) : TwoHelperCatalog.B 4 (tz z) % 2304 = 2098 ∧
    ¬Row314OwnThreeFourFive.Raised (TwoHelperCatalog.B 4 (tz z)) := by
  change (19051242651603663922+504857282956046106624*tz z)%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised (19051242651603663922+504857282956046106624*tz z)
  generalize tz z = x
  unfold Row314OwnThreeFourFive.Raised
  omega

theorem buyer_called (z : ℕ) : Row314FootCallerCheap.Called (TwoHelperCatalog.B 4 (tz z)) :=
  Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge (tz z))

theorem lt (z : ℕ) : H z < TwoHelperCatalog.B 4 (tz z) := by
  change H z < 19051242651603663922+504857282956046106624*(212651 + 262144*z)
  unfold H; omega

/-- Unit price of H and B at any `MiddleRaise` weight (Middle and Buyer alike). -/
theorem donor_unit (E : ℕ → Prop) (L z : ℕ) : Row314MiddleRaise.weight E L (H z) = H z := by
  obtain ⟨five, ordinary, _, _⟩ := helper_five z
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inr (Or.inl (interior z))))) L).trans
    (Cell28InteriorPrice.unit_price _ _ Row314OwnOneFullGradeTable.grade L _ five ordinary
      (Or.inr (Or.inl (interior z))))

theorem buyer_unit (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (TwoHelperCatalog.B 4 (tz z)) = TwoHelperCatalog.B 4 (tz z) := by
  obtain ⟨five, ordinary⟩ := buyer_five z
  exact (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inl (buyer_called z)))) L).trans
    (Cell28InteriorPrice.unit_price _ _ Row314OwnOneFullGradeTable.grade L _ five ordinary
      (Or.inl (buyer_called z)))

theorem cheaper (E : ℕ → Prop) (L z : ℕ) :
    Row314MiddleRaise.weight E L (H z) < Row314MiddleRaise.weight E L (TwoHelperCatalog.B 4 (tz z)) := by
  rw [donor_unit, buyer_unit]; exact lt z

private theorem join {f g : Form} {i j : ℕ} (hf : 2^i ∣ f.slope) (hg : 2^j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (t : ℕ) :
    shortcutStep^[i] (value f t) = shortcutStep^[j] (value g t) := by
  rw [endpoint_value f i t hf, endpoint_value g j t hg, e]

theorem contacts (z : ℕ) :
    shortcutStep^[59] (9*TwoHelperCatalog.B 4 (tz z)-1) = shortcutStep^[21] (H z) ∧
    shortcutStep^[59] (TwoHelperCatalog.B 4 (tz z)) = shortcutStep^[21] (9*H z-1) := by
  rw [caller_eq, helper_eq]
  refine ⟨?_, ?_⟩
  · rw [← upper_value _ z (by decide)]
    exact join (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  · rw [← upper_value _ z (by decide)]
    exact join (by decide +kernel) (by decide +kernel) (by decide +kernel) z

/-- The crossed purchase at every `MiddleRaise` weight `E`: this covers MiddleFootprints
(`E = Allowed`) and BuyerFootprints (`weight L = Row314MiddleRaise.weight (Allowed L) L`). -/
theorem swapped (E : ℕ → Prop) (L z : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleRaise.weight E L) (TwoHelperCatalog.B 4 (tz z)) := by
  obtain ⟨_, _, pos, m9⟩ := helper_five z
  exact ⟨H z, 59, 21, 59, 21, pos, m9, cheaper E L z, (contacts z).1, (contacts z).2⟩

theorem middle_swapped (L z : ℕ) :
    Original54CrossedRank.Swapped (Row314MiddleFootprints.weight L) (TwoHelperCatalog.B 4 (tz z)) :=
  swapped _ L z

/-- The guarded implication through the chain literal at the MiddleFootprints weight. -/
theorem middle {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (TwoHelperCatalog.B 4 (tz z))) :
    P (TwoHelperCatalog.B 4 (tz z)) ↔ P (9*TwoHelperCatalog.B 4 (tz z)-1) :=
  Original54CrossedRank.buy inv (middle_swapped L z) below

#print axioms valid
#print axioms small
#print axioms middle_swapped
#print axioms middle
end CollatzConjecture.Cell28DeepInterior18
