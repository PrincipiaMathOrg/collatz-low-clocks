import Collatz.Community.Ledger.Row314SuccessorRankCore

/-!
# No ties and the exact successor rank at every Live buyer

Part lean-101012ddbb24, second half of n-9a3acb154c. Every old price is one of
`x` (`x = 82 mod 576`), `K x` (`x = 370 mod 576`), `K 2^30 x` (`x = 82 mod 576`), or a multiple
of `K 2^32`. With `K = 1 mod 576` and `K > 558` this separates the budget of a Live buyer from
every other price, which is the hypothesis `Sep` of `Row314SuccessorRankCore`.

Nothing here asserts that a Live buyer exists, and no comparison is proved at one.
-/

namespace CollatzConjecture.Row314SuccessorRank

open Row314SuccessorRankCore (Sep)
open Row314FundedBasin (Path)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open private Extra Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option exponentiation.threshold 10000
set_option maxRecDepth 20000

/-! ### Arithmetic of the four price forms -/

/-- The possible prices `w` of the number `x`. -/
def Cell (K x w : ℕ) : Prop :=
  (w = x ∧ x % 576 = 82) ∨ (w = K * x ∧ x % 576 = 370) ∨
    (w = K * (2 ^ 30 * x) ∧ x % 576 = 82) ∨ ∃ m, w = K * (2 ^ 32 * m)

theorem cell_of_stock {K x s : ℕ}
    (h : (s = x ∧ x % 576 = 370) ∨ (s = 2 ^ 30 * x ∧ x % 576 = 82) ∨ ∃ m, s = 2 ^ 32 * m) :
    Cell K x (K * s) := by
  rcases h with ⟨e, r⟩ | ⟨e, r⟩ | ⟨m, e⟩
  · exact Or.inr (Or.inl ⟨by rw [e], r⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [e], r⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨m, by rw [e]⟩))

theorem unit_mod {K x : ℕ} (hK : K % 576 = 1) : (K * x) % 576 = x % 576 := by
  rw [Nat.mul_mod, hK, Nat.one_mul, Nat.mod_mod]

theorem shield_mod {b : ℕ} (hb : b % 576 = 82) : (2 ^ 30 * b) % 576 = 64 := by
  have h2 : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  rw [h2]
  omega

/-- Prices around a buyer whose budget is its own size. -/
theorem near_low {K b x w : ℕ} (hK : K % 576 = 1) (hb : b % 576 = 82) (c : Cell K x w) :
    (w = b → x = b) ∧ (w < b → w + 18 ≤ b) ∧ (b < w → b + 46 ≤ w) := by
  rcases c with ⟨e, hx⟩ | ⟨e, hx⟩ | ⟨e, -⟩ | ⟨m, e⟩
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega
  · have r : w % 576 = 370 := by rw [e, unit_mod hK, hx]
    clear e
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega
  · have r : w = 64 * (2 ^ 24 * (K * x)) := by rw [e]; ring
    clear e
    generalize 2 ^ 24 * (K * x) = z at r
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega
  · have r : w = 64 * (2 ^ 26 * (K * m)) := by rw [e]; ring
    clear e
    generalize 2 ^ 26 * (K * m) = z at r
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega

theorem mul_gap {K u v : ℕ} (big : 558 < K) :
    (K * u = K * v → u = v) ∧ (K * u < K * v → K * u + 558 ≤ K * v) ∧
      (K * v < K * u → K * v + 18 ≤ K * u) := by
  have step : ∀ s t : ℕ, K * s < K * t → K * s + K ≤ K * t := by
    intro s t h
    have h' : s < t := Nat.lt_of_mul_lt_mul_left h
    calc K * s + K = K * (s + 1) := (Nat.mul_succ K s).symm
      _ ≤ K * t := Nat.mul_le_mul_left K h'
  refine ⟨fun h => Nat.eq_of_mul_eq_mul_left (by omega) h, fun h => ?_, fun h => ?_⟩
  · exact (Nat.add_le_add_left big.le _).trans (step u v h)
  · exact (Nat.add_le_add_left (by omega : 18 ≤ K) _).trans (step v u h)

/-- Prices around a buyer whose budget is `K 2^30 b`. -/
theorem near_high {K b x w : ℕ} (hK : K % 576 = 1) (big : 558 < K) (hb : b % 576 = 82)
    (c : Cell K x w) :
    (w = K * (2 ^ 30 * b) → x = b) ∧
      (w < K * (2 ^ 30 * b) → w + 558 ≤ K * (2 ^ 30 * b)) ∧
      (K * (2 ^ 30 * b) < w → K * (2 ^ 30 * b) + 18 ≤ w) := by
  have hv := shield_mod hb
  rcases c with ⟨e, hx⟩ | ⟨e, hx⟩ | ⟨e, -⟩ | ⟨m, e⟩
  · have hp : (K * (2 ^ 30 * b)) % 576 = 64 := by rw [unit_mod hK, hv]
    generalize K * (2 ^ 30 * b) = p at hp ⊢
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> omega
  · rw [e]
    obtain ⟨g1, g2, g3⟩ := mul_gap (u := x) (v := 2 ^ 30 * b) big
    refine ⟨fun h => ?_, g2, g3⟩
    have h1 := g1 h
    rw [h1, hv] at hx
    exact absurd hx (by decide)
  · rw [e]
    obtain ⟨g1, g2, g3⟩ := mul_gap (u := 2 ^ 30 * x) (v := 2 ^ 30 * b) big
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 30) (g1 h), g2, g3⟩
  · rw [e]
    obtain ⟨g1, g2, g3⟩ := mul_gap (u := 2 ^ 32 * m) (v := 2 ^ 30 * b) big
    refine ⟨fun h => ?_, g2, g3⟩
    have h1 : 2 ^ 30 * (4 * m) = 2 ^ 30 * b := by
      rw [← g1 h]
      ring
    have h2 : 4 * m = b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 30) h1
    omega

/-- The separation hypothesis of the core, from the price forms alone. -/
theorem sep_of_cells {W : ℕ → ℕ} {L : ℕ → Prop} {K b p : ℕ} (hK : K % 576 = 1)
    (big : 558 < K) (cells : ∀ x, Cell K x (W x)) (slots : ∀ x, L x → x % 576 = 82)
    (hb : b % 576 = 82) (hp : p = b ∨ p = K * (2 ^ 30 * b)) :
    Sep W L b p (if p = b then 18 else 558) (if p = b then 46 else 18) := by
  have slot : ∀ x, L x → Cell K x x := fun x l => Or.inl ⟨rfl, slots x l⟩
  by_cases h : p = b
  · rw [if_pos h, if_pos h, h]
    exact ⟨by omega, by omega, fun x => (near_low hK hb (cells x)).1,
      fun x => (near_low hK hb (cells x)).2.1, fun x => (near_low hK hb (cells x)).2.2,
      fun x l => (near_low hK hb (slot x l)).1, fun x l => (near_low hK hb (slot x l)).2.1,
      fun x l => (near_low hK hb (slot x l)).2.2⟩
  · rw [if_neg h, if_neg h, hp.resolve_left h]
    have room : 558 ≤ K * (2 ^ 30 * b) + 1 := by
      have pos : 0 < 2 ^ 30 * b := Nat.mul_pos (Nat.two_pow_pos 30) (by omega)
      have le : K ≤ K * (2 ^ 30 * b) := Nat.le_mul_of_pos_right K pos
      exact (big.le.trans le).trans (Nat.le_succ _)
    exact ⟨by omega, room, fun x => (near_high hK big hb (cells x)).1,
      fun x => (near_high hK big hb (cells x)).2.1, fun x => (near_high hK big hb (cells x)).2.2,
      fun x l => (near_high hK big hb (slot x l)).1,
      fun x l => (near_high hK big hb (slot x l)).2.1,
      fun x l => (near_high hK big hb (slot x l)).2.2⟩

/-! ### Classification of the actual fee -/

theorem high_split : Row314FootRank.high = 2 ^ 32 * 2 ^ 608 := by decide +kernel

theorem factor_split (k : ℕ) :
    Row314FootRank.factor k = 2 ^ 32 * 2 ^ (64 + 32 * min 15 k) := by
  show 2 ^ (96 + 32 * min 15 k) = 2 ^ 32 * 2 ^ (64 + 32 * min 15 k)
  rw [← pow_add]
  congr 1
  omega

/-- On the row `82 mod 288` the fee is `1` off height one, `2^30` on a height-one member of `S`,
or a multiple of `2^32`. -/
theorem fee_cases (R S A X : ℕ → Prop) (G : ℕ → ℕ) {x : ℕ} (row : x % 288 = 82) :
    (Row314TwoFamilyPrice.price R S A X G x = 1 ∧ x % 576 = 370) ∨
      (Row314TwoFamilyPrice.price R S A X G x = 2 ^ 30 ∧ x % 576 = 82) ∨
      ∃ k, Row314TwoFamilyPrice.price R S A X G x = 2 ^ 32 * k := by
  classical
  by_cases one : x % 576 = 82
  · have off : x % 4608 ≠ 946 := by omega
    rw [Row314TwoFamilyPrice.off_six G off]
    by_cases s : S x
    · exact Or.inr (Or.inl ⟨Row314FlexiblePrice.at_low G one s, one⟩)
    · refine Or.inr (Or.inr ⟨2 ^ (64 + 32 * min 15 (G (Row314FootRank.idx x))), ?_⟩)
      rw [Row314FlexiblePrice.at_grade G one s]
      exact factor_split _
  have half : x % 576 = 370 := by omega
  by_cases six : x % 4608 = 946
  · right
    right
    by_cases r : R x
    · exact ⟨2 ^ 62, (Row314TwoFamilyPrice.low_six G six r).trans (by decide +kernel)⟩
    · exact ⟨2 ^ 568, (Row314TwoFamilyPrice.high_six G six r).trans (by decide +kernel)⟩
  rw [Row314TwoFamilyPrice.off_six G six, Row314FlexiblePrice.at_not_one G one]
  by_cases raised : Row314OwnThreeFourFive.Raised x
  · refine Or.inr (Or.inr ⟨2 ^ 608 * Row314CompSixRank.price x, ?_⟩)
    rw [Row314StratifiedPrice.at_protected G raised, Row314FootRank.price, if_pos raised,
      high_split, Nat.mul_assoc]
  by_cases five : x % 2304 = 2098
  · by_cases keep : Row314StratifiedPrice.Keep A X x
    · by_cases floor : Row314StratifiedPrice.Floor A x
      · exact Or.inl ⟨Row314StratifiedPrice.at_floor G five raised keep floor, half⟩
      · right
        right
        rw [Row314StratifiedPrice.price, if_pos ⟨five, raised⟩, if_neg (not_not_intro keep),
          if_neg floor]
        by_cases mid : Row314StratifiedPrice.Middle x
        · rw [if_pos mid]
          exact ⟨2 ^ 33, by decide +kernel⟩
        · rw [if_neg mid]
          exact ⟨2 ^ 62, by decide +kernel⟩
    · refine Or.inr (Or.inr ⟨2 ^ 568 * Row314CompFiveHigh.unit, ?_⟩)
      rw [Row314StratifiedPrice.at_high G five raised keep]
      decide +kernel
  · left
    refine ⟨?_, half⟩
    rw [Row314StratifiedPrice.at_noncomp5 G five, Row314FootRank.price, if_neg raised,
      if_neg six, if_neg one]

/-! ### The actual old price -/

theorem K_mod : Row314CostedPointed.K % 576 = 1 := by decide +kernel

theorem K_big : 558 < Row314CostedPointed.K := by decide +kernel

noncomputable abbrev cost (extra : ℕ → Prop) : ℕ → ℕ :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

noncomputable abbrev stock : ℕ → ℕ :=
  ThreeRow314Price.weight ThreeRow224Closed.scale fee
    (Row314TariffBottom.ceiling Row314FootRank.high)

theorem stock_cases (x : ℕ) :
    (stock x = x ∧ x % 576 = 370) ∨ (stock x = 2 ^ 30 * x ∧ x % 576 = 82) ∨
      ∃ m, stock x = 2 ^ 32 * m := by
  by_cases act : ThreeRow224Price.Live x ∧ x % 288 = 82
  · have e : stock x = fee x * x := ThreeRow314Price.at_open314 act.1 act.2
    rcases fee_cases Row314TwoFamilyIndependentFootprints.CheapSix Shield
        Row314LocalizedFootprints.LowDonors Row314TwoFamilyIndependentFootprints.Donors grade
        act.2 with ⟨h, r⟩ | ⟨h, r⟩ | ⟨k, h⟩
    · have h' : fee x = 1 := h
      exact Or.inl ⟨by rw [e, h', Nat.one_mul], r⟩
    · have h' : fee x = 2 ^ 30 := h
      exact Or.inr (Or.inl ⟨by rw [e, h'], r⟩)
    · have h' : fee x = 2 ^ 32 * k := h
      exact Or.inr (Or.inr ⟨k * x, by rw [e, h', Nat.mul_assoc]⟩)
  · right
    right
    have e : stock x = Row314TariffBottom.ceiling Row314FootRank.high *
        Row224FourHeights.weight ThreeRow224Closed.scale x := ThreeRow314Price.at_protected act
    refine ⟨2 ^ 608 * (Row314CompSixRank.ceiling *
      Row224FourHeights.weight ThreeRow224Closed.scale x), ?_⟩
    rw [e, Row314TariffBottom.ceiling, high_split, Nat.mul_assoc, Nat.mul_assoc]

/-- **Price classification**, for any auxiliary `extra`. -/
theorem cost_cell (extra : ℕ → Prop) (x : ℕ) :
    Cell Row314CostedPointed.K x (cost extra x) := by
  classical
  by_cases cheap : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra x
  · exact Or.inl ⟨(show cost extra x = x from Row314CostlyTerminalLift.at_discount cheap),
      cheap.1.1⟩
  · have e : cost extra x = Row314CostedPointed.K * stock x :=
      Row314CostlyTerminalLift.at_retained cheap
    rw [e]
    exact cell_of_stock (stock_cases x)

/-- The old price of a Live buyer. -/
theorem old_buyer {b : ℕ} (live : Row314ResidualBuyerRank.Live b) :
    old b = b ∨ old b = Row314CostedPointed.K * (2 ^ 30 * b) := by
  classical
  obtain ⟨h, rfl, src⟩ := live
  by_cases cheap : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
      (Row314CommonRank.parent h)
  · left
    exact (show cost Extra (Row314CommonRank.parent h) = _ from
      Row314CostlyTerminalLift.at_discount cheap)
  right
  have cb : Callback h := src.callback
  rcases cb with ⟨res, own⟩ | d
  · have one : (82 + 288 * h) % 576 = 82 := own.1
    rcases res.1 with ⟨-, sh⟩ | ⟨seven, -⟩
    · have off : Row314CommonRank.parent h % 4608 ≠ 946 := by
        show (82 + 288 * h) % 4608 ≠ 946
        omega
      have hfee : fee (Row314CommonRank.parent h) = 2 ^ 30 :=
        (Row314TwoFamilyPrice.off_six grade off).trans (Row314FlexiblePrice.at_low grade own.1 sh)
      have lv : ThreeRow224Price.Live (Row314CommonRank.parent h) :=
        ⟨Or.inr (Or.inr ⟨h, rfl, src.guard⟩), Or.inr (by
          show (82 + 288 * h) % 288 = 82
          omega)⟩
      have e : cost Extra (Row314CommonRank.parent h) =
          Row314CostedPointed.K * stock (Row314CommonRank.parent h) :=
        Row314CostlyTerminalLift.at_retained cheap
      have s : stock (Row314CommonRank.parent h) =
          fee (Row314CommonRank.parent h) * Row314CommonRank.parent h :=
        ThreeRow314Price.at_open314 lv (by
          show (82 + 288 * h) % 288 = 82
          omega)
      rw [hfee] at s
      rw [s] at e
      exact e
    · exfalso
      omega
  · exact (cheap d).elim

theorem previous_buyer {b : ℕ} (live : Row314ResidualBuyerRank.Live b) :
    previous b = b ∨ previous b = Row314CostedPointed.K * (2 ^ 30 * b) := by
  classical
  by_cases pre : b ≤ old b ∧ Row314PrepaidRank.Certificate old b
  · exact Or.inl (Row314PrepaidRank.at_prepaid pre.1 pre.2)
  · have e : previous b = old b := by
      show Row314PrepaidRank.weight old b = old b
      unfold Row314PrepaidRank.weight
      exact if_neg pre
    rw [e]
    exact old_buyer live

/-! ### The statements of the part -/

/-- Backward distance `a`: `18` if the budget is the buyer itself, else `558`. -/
noncomputable def back (b : ℕ) : ℕ := if previous b = b then 18 else 558

/-- Forward distance `f`: `46` if the budget is the buyer itself, else `18`. -/
noncomputable def fwd (b : ℕ) : ℕ := if previous b = b then 46 else 18

theorem sep {b : ℕ} (live : Row314ResidualBuyerRank.Live b) :
    Sep old Row314ResidualBuyerRank.Live b (previous b) (back b) (fwd b) :=
  sep_of_cells K_mod K_big (fun x => cost_cell Extra x)
    (fun _ l => (Row314ResidualBuyerRank.live_facts l).1)
    (Row314ResidualBuyerRank.live_facts live).1 (previous_buyer live)

/-- Old prices around the budget of a Live buyer. -/
theorem price_separation {b : ℕ} (live : Row314ResidualBuyerRank.Live b) (x : ℕ) :
    (old x = previous b → x = b) ∧ (old x < previous b → old x + back b ≤ previous b) ∧
      (previous b < old x → previous b + fwd b ≤ old x) :=
  ⟨(sep live).eq x, (sep live).lo x, (sep live).hi x⟩

theorem gap_below {b x : ℕ} (live : Row314ResidualBuyerRank.Live b)
    (h : Row314ResidualBuyerRank.rank x < Row314ResidualBuyerRank.rank b) :
    Row314ResidualBuyerRank.rank x + (2 * back b - 1) ≤ Row314ResidualBuyerRank.rank b :=
  Row314SuccessorRankCore.gap_below (sep live) live rfl h

/-- **No ties at a Live buyer.** -/
theorem no_ties {b x : ℕ} (live : Row314ResidualBuyerRank.Live b) :
    Row314ResidualBuyerRank.rank x = Row314ResidualBuyerRank.rank b ↔ x = b :=
  Row314SuccessorRankCore.no_ties (sep live) live rfl

theorem gap_above {b x : ℕ} (live : Row314ResidualBuyerRank.Live b)
    (h : Row314ResidualBuyerRank.rank b < Row314ResidualBuyerRank.rank x) :
    Row314ResidualBuyerRank.rank x = Row314ResidualBuyerRank.rank b + 1 ∨
      Row314ResidualBuyerRank.rank b + 2 * fwd b ≤ Row314ResidualBuyerRank.rank x :=
  Row314SuccessorRankCore.gap_above (sep live) live rfl h

/-- **Exact successor rank.** -/
theorem successor_iff {b x : ℕ} (live : Row314ResidualBuyerRank.Live b) (xp : 0 < x)
    (xu : x % 9 = 1) (nl : ¬Row314ResidualBuyerRank.Live x) :
    Row314ResidualBuyerRank.rank x = Row314ResidualBuyerRank.rank b + 1 ↔
      Path old (previous b + 1) x (9 * x - 1) ∧ ¬Path old (previous b) x (9 * x - 1) :=
  Row314SuccessorRankCore.successor_iff (sep live) live rfl xp xu nl

end CollatzConjecture.Row314SuccessorRank

#print axioms CollatzConjecture.Row314SuccessorRank.cost_cell
#print axioms CollatzConjecture.Row314SuccessorRank.price_separation
#print axioms CollatzConjecture.Row314SuccessorRank.gap_below
#print axioms CollatzConjecture.Row314SuccessorRank.no_ties
#print axioms CollatzConjecture.Row314SuccessorRank.gap_above
#print axioms CollatzConjecture.Row314SuccessorRank.successor_iff
