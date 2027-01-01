import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Exact62Wallet00
import Collatz.Community.Ledger.Row314Exact62Wallet01
import Collatz.Community.Ledger.Row314Exact62Wallet05

/-!
# Two whole raw classes from pairs of signed Floor tickets

For `r = 6020614` and `r = 9032113` and every natural `k`, the original comparison `Q` at the
buyer of `s = r + 14348907 * k`, with no wallet and no sign hypothesis.

Each class holds two fee-one tickets of opposite upper sign. The upper source head `X` has
`X + 1 = 2^e * m` with `m` odd, and `3^e * m` is odd, so its crest is `1` or `3` modulo 4
(`crest_cases`): the expansion ticket of the class pays the lifts with crest 3 and the
contraction ticket pays those with crest 1.

* expansion for `6020614`: donor `donorA`, crossed, clocks 24/81, wallet
  `Row314Exact62Coupons.wallet3` at `1889651679486680 + 4503599627370496 * k`;
* expansion for `9032113`: donor `donorB`, straight, clocks 24/87, wallet
  `Row314Exact62Coupons.wallet122` at `2834851601280488 + 4503599627370496 * k`;
* contraction for both: the wider class `17299 + 19683 * j`, donor `donorM`, straight, clocks
  24/84, wallet `Row314Exact62Coupons.wallet36` at `3958187997788884 + 4503599627370496 * j`,
  read at `j = 305 + 729 * k` and `j = 458 + 729 * k`.
-/
namespace CollatzConjecture.Row314SignedFloorPairs
open Function
open Row314RegisteredCarryCharts (source buyer)
open Row314DirectAffineCoupons (Form val stock)
open Row314SignedCarryBuyer (Sign Crest)
open Row314SignedFloorBuyer (check original)
set_option autoImplicit false
set_option maxRecDepth 50000

/-- Every head has crest `1` or `3` modulo 4. -/
theorem crest_cases (X : ℕ) : Crest X 1 ∨ Crest X 3 := by
  obtain ⟨e, m, odd, h⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero X)
  have hm : m % 2 = 1 := Nat.odd_iff.mp odd
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have parity : 3^e*m % 2 = 1 := Nat.odd_iff.mp whole
  have split : 3^e*m % 4 = 1 ∨ 3^e*m % 4 = 3 := by omega
  rcases split with c | c
  · exact Or.inl ⟨e, m, h, hm, c⟩
  · exact Or.inr ⟨e, m, h, hm, c⟩

/-- Expansion donor of `6020614 mod 14348907`. -/
def donorA : Form := (9130491184755113200841266, 21760664753063325144711168)

/-- Expansion donor of `9032113 mod 14348907`. -/
def donorB : Form := (876642833988930920871690802, 1392682544196052809261514752)

/-- Contraction donor of `17299 mod 19683`. -/
def donorM : Form := (153002592017306810222644018, 174085318024506601157689344)

theorem walletA (k : ℕ) : stock (val donorA k) = val donorA k := by
  have landed := Row314Exact62Coupons.wallet3 (1889651679486680+4503599627370496*k)
  have shape : val donorA k =
      2949771826+4831838208*(1889651679486680+4503599627370496*k) := by
    show 9130491184755113200841266+21760664753063325144711168*k = _
    omega
  rw [shape]
  exact landed

theorem walletB (k : ℕ) : stock (val donorB k) = val donorB k := by
  have landed := Row314Exact62Coupons.wallet122 (2834851601280488+4503599627370496*k)
  have shape : val donorB k =
      127701418546+309237645312*(2834851601280488+4503599627370496*k) := by
    show 876642833988930920871690802+1392682544196052809261514752*k = _
    omega
  rw [shape]
  exact landed

theorem walletM (j : ℕ) : stock (val donorM j) = val donorM j := by
  have landed := Row314Exact62Coupons.wallet36 (3958187997788884+4503599627370496*j)
  have shape : val donorM j =
      16391605042+38654705664*(3958187997788884+4503599627370496*j) := by
    show 153002592017306810222644018+174085318024506601157689344*j = _
    omega
  rw [shape]
  exact landed

theorem checkedA : check 6020614 14348907 donorA 81 true .plus = true := by decide +kernel

theorem checkedB : check 9032113 14348907 donorB 87 false .plus = true := by decide +kernel

theorem checkedM : check 17299 19683 donorM 84 false .minus = true := by decide +kernel

/-- The contraction ticket on its native class `17299 + 19683 * j`. -/
theorem minus_17299 (j : ℕ)
    (side : Crest (shortcutStep^[24] (9*val source (17299+19683*j)-1)) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (17299+19683*j))) :
    ThreeLowPairRank.Q P (buyer (17299+19683*j)) :=
  original 17299 19683 donorM 84 false .minus walletM checkedM j side inv prior

/-- The original buyer of every `s = 6020614 + 14348907 * k`. -/
theorem buyer_6020614 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (6020614+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (6020614+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (6020614+14348907*k)-1)) with c | c
  · have wide : 6020614+14348907*k = 17299+19683*(305+729*k) := by omega
    rw [wide] at c prior ⊢
    exact minus_17299 (305+729*k) c inv prior
  · exact original 6020614 14348907 donorA 81 true .plus walletA checkedA k c inv prior

/-- The original buyer of every `s = 9032113 + 14348907 * k`. -/
theorem buyer_9032113 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (9032113+14348907*k))) :
    ThreeLowPairRank.Q P (buyer (9032113+14348907*k)) := by
  rcases crest_cases (shortcutStep^[24] (9*val source (9032113+14348907*k)-1)) with c | c
  · have wide : 9032113+14348907*k = 17299+19683*(458+729*k) := by omega
    rw [wide] at c prior ⊢
    exact minus_17299 (458+729*k) c inv prior
  · exact original 9032113 14348907 donorB 87 false .plus walletB checkedB k c inv prior

#print axioms crest_cases
#print axioms walletA
#print axioms walletB
#print axioms walletM
#print axioms checkedA
#print axioms checkedB
#print axioms checkedM
#print axioms buyer_6020614
#print axioms buyer_9032113
end CollatzConjecture.Row314SignedFloorPairs
