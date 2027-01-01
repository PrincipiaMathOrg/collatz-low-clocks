import Collatz.Community.Ledger.OriginalSparsePairedWords
import Mathlib.Algebra.Order.Archimedean.Basic

/-! The three synchronized blocks and their balance and prefix bounds. -/
namespace CollatzConjecture.Profile214ReceiptBlocks

open OriginalSparsePairedWords
open TriplingPhysicalBitHorizonWords (odds offset)

def starter : Block where
  lo := [false,true,false,false,false,true,false,false,false,false,true,true,false,false,false]
  hi := [true,false,true,true,false,false,false,false,false,false,false,false,false,false,true]
  hi_length := by decide +kernel
  hi_odds := by decide +kernel
  paired := by decide +kernel

def expanding : Block where
  lo := [true,true,true,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,false,false,false]
  hi := [false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,true,true]
  hi_length := by decide +kernel
  hi_odds := by decide +kernel
  paired := by decide +kernel

def returning : Block where
  lo := [false,true,false,false,true,true,true,true,false,true,false,false,false,false,true,true,false,false,false]
  hi := [true,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,true]
  hi_length := by decide +kernel
  hi_odds := by decide +kernel
  paired := by decide +kernel

abbrev sigma : ℚ := 81/32768
abbrev lambda : ℚ := 4782969/4194304
abbrev mu : ℚ := 6561/524288
abbrev upperFloor : ℚ := sigma*(2187/8192)
abbrev clocks (u v : ℕ) : ℕ := 15+22*u+19*v
abbrev oddSteps (u v : ℕ) : ℕ := 4+14*u+8*v

theorem starter_data : starter.lo.length=15 ∧ odds starter.lo=4 ∧
    offset starter.lo=5462 ∧ offset starter.hi=16471 := by decide +kernel

theorem expanding_data : expanding.lo.length=22 ∧ odds expanding.lo=14 ∧
    offset expanding.lo=4947833 ∧ offset expanding.hi=45119162 := by decide +kernel

theorem returning_data : returning.lo.length=19 ∧ odds returning.lo=8 ∧
    offset returning.lo=118982 ∧ offset returning.hi=553111 := by decide +kernel

theorem starter_slope : slope starter.lo=sigma := by decide +kernel
theorem expanding_slope : slope expanding.lo=lambda := by decide +kernel
theorem returning_slope : slope returning.lo=mu := by decide +kernel

private theorem floor_of_fin {w : List Bool} {p : ℚ}
    (check : ∀ i : Fin (w.length+1), p ≤ slope (w.take i.val)) : PrefixFloor w p :=
  fun i hi => check ⟨i, Nat.lt_succ_of_le hi⟩

theorem starter_lower : PrefixFloor starter.lo sigma := floor_of_fin (by decide +kernel)
theorem starter_upper : PrefixFloor starter.hi (27/16384) := floor_of_fin (by decide +kernel)
theorem expanding_lower : PrefixFloor expanding.lo 1 := floor_of_fin (by decide +kernel)
theorem expanding_upper : PrefixFloor expanding.hi (2187/8192) := floor_of_fin (by decide +kernel)
theorem returning_lower : PrefixFloor returning.lo mu := floor_of_fin (by decide +kernel)
theorem returning_upper : PrefixFloor returning.hi ((2/3)*mu) := floor_of_fin (by decide +kernel)

def words (u v : ℕ) : Block :=
  (starter.append (expanding.repeat u)).append (returning.repeat v)

theorem lo_length (u v : ℕ) : (words u v).lo.length=clocks u v := by
  simp only [words,Block.append,List.length_append,Block.repeat_length,starter_data.1,
    expanding_data.1,returning_data.1]

theorem lo_odds (u v : ℕ) : odds (words u v).lo=oddSteps u v := by
  simp only [words,Block.append,odds_append,Block.repeat_odds,starter_data.2.1,
    expanding_data.2.1,returning_data.2.1]

abbrev balance (u v : ℕ) : ℚ := sigma*lambda^u*mu^v

theorem lo_slope (u v : ℕ) : slope (words u v).lo=balance u v := by
  simp only [words,Block.append,slope_append,Block.repeat_slope,starter_slope,expanding_slope,
    returning_slope]

theorem slope_is_ratio (u v : ℕ) : balance u v=(3:ℚ)^(oddSteps u v)/2^(clocks u v) := by
  simp only [←lo_slope, OriginalSparsePairedWords.slope, lo_odds,lo_length]

theorem exists_least_balance (v : ℕ) :
    ∃ u, (64:ℚ) ≤ balance u v ∧ balance u v < 74 ∧ ∀ u' < u, balance u' v < 64 := by
  classical
  let factor := sigma*mu^v
  have fp : 0 < factor := by dsimp [factor,sigma,mu]; positivity
  obtain ⟨n,large⟩ := pow_unbounded_of_one_lt (64/factor) (show (1:ℚ)<lambda by decide +kernel)
  have existsGood : ∃ u, (64:ℚ) ≤ balance u v := by
    refine ⟨n, le_of_lt ?_⟩
    have h := (div_lt_iff₀ fp).mp large
    simpa only [factor,balance,mul_assoc,mul_left_comm,mul_comm] using h
  let u := Nat.find existsGood
  have reaches : (64:ℚ) ≤ balance u v := Nat.find_spec existsGood
  have minimal (u' : ℕ) (small : u' < u) : balance u' v < 64 :=
    lt_of_not_ge (Nat.find_min existsGood small)
  have before : balance 0 v < 64 := by
    have le : mu^v ≤ (1:ℚ) := pow_le_one₀ (show 0 ≤ mu by decide +kernel) (show mu ≤ 1 by decide +kernel)
    have h := mul_le_of_le_one_right (show 0 ≤ sigma by decide +kernel) le
    have factorSmall : sigma < (64:ℚ) := by decide +kernel
    exact (by simpa only [balance,pow_zero,mul_one] using h : balance 0 v ≤ sigma).trans_lt factorSmall
  have uPos : 0 < u := by
    by_contra! no
    have eq : u=0 := by omega
    rw [eq] at reaches
    exact (not_le_of_gt before) reaches
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero uPos.ne'
  have step : balance u v=balance k v*lambda := by rw [eq]; simp only [balance,pow_succ]; ring
  have below : balance k v < 64 := minimal k (by omega)
  have bound := mul_lt_mul_of_pos_right below (show 0 < lambda by decide +kernel)
  refine ⟨u,reaches,?_,minimal⟩
  rw [step]
  exact bound.trans (show 64*lambda < (74:ℚ) by decide +kernel)

private theorem lower_until_returns (u : ℕ) : PrefixFloor (starter.lo++repeatWord expanding.lo u) sigma := by
  apply prefix_floor_append starter_lower
    (repeat_floor_grow expanding.lo u le_rfl expanding_lower (by rw [expanding_slope]; decide +kernel) zero_le_one)
    le_rfl
  simp only [starter_slope,mul_one,le_refl]

theorem all_lower {u v : ℕ} (enough : (64:ℚ) ≤ balance u v) : PrefixFloor (words u v).lo sigma := by
  have returns : PrefixFloor (repeatWord returning.lo v) (mu^v) := by
    simpa only [returning_slope,one_mul] using
      repeat_floor_shrink returning.lo v (p := 1) le_rfl
        (by simpa only [one_mul,returning_slope] using returning_lower)
        (by rw [returning_slope]; decide +kernel) zero_le_one
  change PrefixFloor ((starter.lo++(expanding.repeat u).lo)++(returning.repeat v).lo) sigma
  rw [Block.repeat_lo,Block.repeat_lo]
  apply prefix_floor_append (lower_until_returns u) returns le_rfl
  rw [slope_append,repeatWord_slope,starter_slope,expanding_slope]
  exact (show sigma ≤ (64:ℚ) by decide +kernel).trans enough

private theorem upper_until_returns (u : ℕ) :
    PrefixFloor (starter.hi++repeatWord expanding.hi u) upperFloor := by
  apply prefix_floor_append starter_upper
    (repeat_floor_grow expanding.hi u (show (2187/8192:ℚ) ≤ 1 by decide +kernel) expanding_upper
      (by rw [Block.slope_hi,expanding_slope]; decide +kernel) (by decide +kernel))
    (by decide +kernel)
  rw [Block.slope_hi,starter_slope]

theorem all_upper {u v : ℕ} (enough : (64:ℚ) ≤ balance u v) : PrefixFloor (words u v).hi upperFloor := by
  have returns : PrefixFloor (repeatWord returning.hi v) ((2/3)*mu^v) := by
    simpa only [Block.slope_hi,returning_slope] using
      repeat_floor_shrink returning.hi v (p := 2/3) (by decide +kernel)
        (by simpa only [Block.slope_hi,returning_slope] using returning_upper)
        (by rw [Block.slope_hi,returning_slope]; decide +kernel) (by decide +kernel)
  change PrefixFloor ((starter.hi++(expanding.repeat u).hi)++(returning.repeat v).hi) upperFloor
  rw [Block.repeat_hi,Block.repeat_hi]
  apply prefix_floor_append (upper_until_returns u) returns le_rfl
  have much := mul_le_mul_of_nonneg_left enough (show 0 ≤ (2/3:ℚ) by decide +kernel)
  refine (show upperFloor ≤ (2/3:ℚ)*64 by decide +kernel).trans (much.trans_eq ?_)
  rw [slope_append,repeatWord_slope,Block.slope_hi,Block.slope_hi,starter_slope,expanding_slope]
  unfold balance
  ring

#print axioms exists_least_balance
#print axioms all_lower
#print axioms all_upper
end CollatzConjecture.Profile214ReceiptBlocks
