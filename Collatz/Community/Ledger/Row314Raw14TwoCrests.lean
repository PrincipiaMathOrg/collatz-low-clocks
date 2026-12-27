import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw14TwoCrests
open Function
open Row314Raw53NativePhases (Row raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314DirectAffineCoupons (Form val upper)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry buyer source donor)
open Row314RegisteredCarryWallet (registrationFits original_price)
open Row314SignedCarryBuyer (Sign Crest signedAgree sourceForm sourceForm_val sourceForm_upper_val
  val_upper donor_unit meet_of_signedAgree)
open Row314RunOneSourceOriginalClient (Witness)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

/-- The original registered signed route, checked at the caller's true source clock. -/
def supported (hc : ℕ) (c : Chart) (lo hi : Sign) : Bool :=
  registrationFits c.foot c.used c.index c.unitIndex &&
  decide (2^30*(donor c).1 < 2^65*(sourceForm c).1 ∧
    2^30*(donor c).2 < 2^65*(sourceForm c).2) &&
  (if c.crossed then
    signedAgree lo hc c.donorClock (sourceForm c) (upper (donor c)) &&
    signedAgree hi hc c.donorClock (upper (sourceForm c)) (donor c)
  else
    signedAgree lo hc c.donorClock (sourceForm c) (donor c) &&
    signedAgree hi hc c.donorClock (upper (sourceForm c)) (upper (donor c)))

theorem grant (hc : ℕ) (c : Chart) (lo hi : Sign) (ok : supported hc c lo hi = true) (k : ℕ)
    (low : lo.Admits (shortcutStep^[hc] (val source (c.residue+c.modulus*k))))
    (high : hi.Admits (shortcutStep^[hc] (9*val source (c.residue+c.modulus*k)-1))) :
    Witness (val source (c.residue+c.modulus*k)) := by
  unfold supported at ok
  obtain ⟨front, heads⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨registered, numbers⟩ := Bool.and_eq_true_iff.mp front
  obtain ⟨constant, slope⟩ := of_decide_eq_true numbers
  obtain ⟨positive, unit, first⟩ := donor_unit c registered k
  have source_at := sourceForm_val c k
  have upper_source := sourceForm_upper_val c k
  have upper_donor := val_upper (donor c) first k
  have cheaper : 2^30*val (donor c) k < 2^65*val source (c.residue+c.modulus*k) := by
    rw [← source_at]
    have slopes := Nat.mul_le_mul_right k slope.le
    have left : 2^30*val (donor c) k = 2^30*(donor c).1+2^30*(donor c).2*k := by
      show 2^30*((donor c).1+(donor c).2*k) = _
      ring
    have right : 2^65*val (sourceForm c) k =
        2^65*(sourceForm c).1+2^65*(sourceForm c).2*k := by
      show 2^65*((sourceForm c).1+(sourceForm c).2*k) = _
      ring
    rw [left, right]
    exact Nat.add_lt_add_of_lt_of_le constant slopes
  have price := original_price c.foot c.used c.index c.unitIndex registered k
  refine ⟨val (donor c) k, positive, unit, lt_of_le_of_lt (le_of_eq price) cheaper, ?_⟩
  split at heads
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k (by rw [source_at]; exact low)
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at, upper_donor] at m₁
    rw [upper_source] at m₂
    exact Or.inr ⟨m₁, m₂⟩
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k (by rw [source_at]; exact low)
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at] at m₁
    rw [upper_source, upper_donor] at m₂
    exact Or.inl ⟨m₁, m₂⟩

private def foot_b2187_2182_0 : FootEntry :=
  ⟨⟨20133298,10077696⟩, Row314FootRank.b2187_2182[0]'(by decide +kernel),
    ⟨Row314FootRank.b2187_2182, .b2187_2182, .of2187_2182, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_632_11 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_632[11]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_632, .breplace729_632, List.getElem_mem (by decide +kernel)⟩⟩

private def lowerCrest : Chart := ⟨foot_b2187_2182_0,unit_replace729_632_11,(4258455807011,474989023199232),(99807557975,11132555231232),19058,2125764,70,false⟩
private def foot_b81_19_0 : FootEntry :=
  ⟨⟨461746,373248⟩, Row314FootRank.b81_19[0]'(by decide +kernel),
    ⟨Row314FootRank.b81_19, .b81_19, .of81_19, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_335_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_335[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_335, .breplace729_335, List.getElem_mem (by decide +kernel)⟩⟩

private def upperCrest : Chart := ⟨foot_b81_19_0,unit_replace729_335_0,(338702378195965083801,37778931862957161709568),(31753347955871726605,3541774862152233910272),19058,2125764,88,false⟩

theorem both_charts : supported 26 lowerCrest .zero .minus = true ∧
    supported 26 upperCrest .zero .plus=true := by decide +kernel

private theorem alternatives (x : ℕ) : Crest x 1 ∨ Crest x 3 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have unit : 3^e*m % 2=1 := Nat.odd_iff.mp ((Odd.pow (by decide)).mul odd)
  have choice : 3^e*m%4=1 ∨ 3^e*m%4=3 := by omega
  rcases choice with h|h
  · exact Or.inl ⟨e,m,fac,Nat.odd_iff.mp odd,h⟩
  · exact Or.inr ⟨e,m,fac,Nat.odd_iff.mp odd,h⟩

abbrev rawParameter (j : ℕ) := 19058+2125764*j
abbrev native (j : ℕ) := 4764+531441*j
private abbrev g14 : Guard := guards[1]'(by decide +kernel)

/-- Both genuine upper signs are funded, irrespective of the valuation of the physical head. -/
theorem witness (j : ℕ) : Witness (val source (rawParameter j)) := by
  rcases alternatives (shortcutStep^[26] (9*val source (rawParameter j)-1)) with h|h
  · exact grant 26 lowerCrest .zero .minus both_charts.1 j trivial h
  · exact grant 26 upperCrest .zero .plus both_charts.2 j trivial h

theorem raw_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (rawParameter j))) :
    ThreeLowPairRank.Q P (buyer (rawParameter j)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*rawParameter j) _ inv prior
  intro a t ha ht
  have hr : t=rawParameter j := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness ha (Row314RunOneSourceOriginalClient.selected_stock _) (witness j)

/-- Literal native run-14 buyer for every ternary lift. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g14 (native j))) :
    ThreeLowPairRank.Q P (signedBuyer g14 (native j)) := by
  have mem : g14 ∈ guards := List.getElem_mem (by decide +kernel)
  rw [same_buyer _ mem] at prior ⊢
  have align : raw g14.nativeRow (native j) = rawParameter j := by
    change 2+4*(4764+531441*j)=19058+2125764*j
    omega
  rw [align] at prior ⊢
  exact raw_original j inv prior

theorem original_at (i : ℕ) (trit : i%531441=4764) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g14 i)) :
    ThreeLowPairRank.Q P (signedBuyer g14 i) := by
  have eq : i=native (i/531441) := by unfold native; omega
  rw [eq] at prior ⊢
  exact original _ inv prior

#print axioms both_charts
#print axioms grant
#print axioms witness
#print axioms original_at
end CollatzConjecture.Row314Raw14TwoCrests
