import Mathlib
import Collatz.Community.Ledger.TriplingChargedClassRank
import Collatz.Community.Ledger.TriplingNineStackedThree

/-! # A native interval at the stacked rank from a bottom-only cover

`TriplingNineStackedThree.rank` gives a bottom parent (rows 224, 303, 314) its own value, a tier
parent a weight times its value, and a charged parent `w5 * 152` times its value. The landed
interval at a bottom parent `B` is `P n ↔ P 1` for `38 * w5 * n < B`.

* `blB`: the Nine marks, row 225 and the five tier classes. A form avoiding all of them consists of
  numbers whose stacked rank is their value (`prices_blB`).
* `interval_of_budget`: `TriplingChargedClassRank.interval_of` with the budget `38` replaced by any
  `F` (`gSafe_sound` is already generic).
* `native_interval`: a cover accepted by `gSafe blB F F` at `(2,1)` gives `P n ↔ P 1` for
  `F * n < rank B`, from the agreement below `B` at the stacked rank. Gates are bought only at
  bottom parents below `F * n`.
* `tower_leaf_163`: with bottom-only gates and budget `163`, every `n ≡ -1 (mod 2^19)` is one
  word leaf, with no condition modulo a power of three. The word buys the comparison at two
  parents of row 224, of sizes about `144 n` and `162 n`, and ends at `(3 n - 1) / 4`.

No cover of all integers is proved here: `native_interval` is conditional on one. -/

namespace CollatzConjecture.TriplingBottomNativeInterval
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingLowClockTree (NCover)

/-- Nine marks, row 225, and the five tier classes. -/
def blB : List (ℕ × ℕ) :=
  TriplingClockTwoNine.marks ++ [(288,28),(144,10),(144,46),(288,118),(576,568),(576,460)]

/-- The interval of `TriplingChargedClassRank.interval_of` at an arbitrary budget `F`. -/
theorem interval_of_budget {bl : List (ℕ × ℕ)} {t : NCover} {F : ℕ}
    (ht : TriplingChargedClassRank.gSafe bl F F t 2 1 = true)
    {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : TriplingChargedClassRank.Prices bl V)
    {B n : ℕ} (below : TriplingAgreementBelowWith V P B)
    (pos : 0 < n) (fee : F*n < V B) : P n ↔ P 1 := by
  apply TriplingAffineRoute.initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  have e : 2+1*(x-2)=x := by omega
  have budget : F*(2+1*(x-2)) ≤ V B := by
    rw [e]
    exact ((Nat.mul_le_mul_left F bound).trans_lt fee).le
  obtain ⟨y,ypos,ylt,lab⟩ :=
    TriplingChargedClassRank.gSafe_sound hp price below t 2 1 (x-2) ht budget
  rw [e] at ylt lab
  exact ⟨y,ypos,Nat.lt_of_mul_lt_mul_left ylt,lab⟩

/-- A form avoiding `blB` costs its value at the stacked rank. -/
theorem prices_blB : TriplingChargedClassRank.Prices blB TriplingNineStackedThree.rank := by
  intro x k h
  have fr := TriplingChargedClassRank.permit_free h k
  have f9 : TriplingNineStackedThree.Free9 (value x k) :=
    fun c hc => fr c (List.mem_append_left _ hc)
  have h28 : value x k % 288 ≠ 28 := fr (288,28) (by simp [blB])
  have h10 : value x k % 144 ≠ 10 := fr (144,10) (by simp [blB])
  have h46 : value x k % 144 ≠ 46 := fr (144,46) (by simp [blB])
  have h118 : value x k % 288 ≠ 118 := fr (288,118) (by simp [blB])
  have h568 : value x k % 576 ≠ 568 := fr (576,568) (by simp [blB])
  have h460 : value x k % 576 ≠ 460 := fr (576,460) (by simp [blB])
  have free : TriplingNineStackedThree.Free (value x k) := ⟨f9,h28⟩
  have t0 : TriplingNineStackedThree.tier (value x k) = 0 := by
    simp [TriplingNineStackedThree.tier,h10,h46,h118,h568,h460]
  have hw : TriplingNineStackedThree.weight 0 = 1 := by decide
  simp only [TriplingNineStackedThree.rank, if_pos free, t0, hw]
  omega

/-- The native interval at budget `F` for the stacked rank, from a bottom-only cover. -/
theorem native_interval {t : NCover} {F : ℕ}
    (ht : TriplingChargedClassRank.gSafe blB F F t 2 1 = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (pos : 0 < n) (fee : F*n < TriplingNineStackedThree.rank B) : P n ↔ P 1 :=
  interval_of_budget ht hp prices_blB below pos fee

/-- The tower word: moves `0..5` are `D, H, O, I, G, R` of `TriplingIntervalRoute`. -/
def towerWord : List ℕ :=
  [2,2,2,0,0,0,0,3,0,0,4,2,2,1,1,2,1,2,1,2,2,1,1,1,2,1,1,2,2,1,1,2,1,2,0,0,3,3,0,0,3,0,0,0,3,3,0,3,0,3,0,0,3,3,5,1,1,2,1,1,1,1,3,3,3,3]

/-- With bottom-only gates and budget 163, the class `-1 mod 2^19` is one word leaf. -/
theorem tower_leaf_163 :
    TriplingChargedClassRank.gSafe blB 163 163 (.word towerWord) (2^19-1) (2^19) = true := by
  decide +kernel

#print axioms interval_of_budget
#print axioms prices_blB
#print axioms native_interval
#print axioms tower_leaf_163
end CollatzConjecture.TriplingBottomNativeInterval
