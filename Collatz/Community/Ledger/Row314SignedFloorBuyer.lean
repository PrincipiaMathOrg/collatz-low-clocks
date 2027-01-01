import Collatz.Community.Ledger.Row314SignedCarryBuyer

/-!
# Signed Floor buyers on row 314

The fee-one companion of `Row314SignedCarryBuyer`. A donor form `d` whose original stock is
its own value (`wallet`) is compared with the source progression `r + m * k` at source clock
`24` and donor clock `h`. The lower source arm meets its donor arm on every lift; the upper
source arm meets up to the sign `z`, an expansion or a contraction, on the lifts `z` admits.

`check` is the finite part: the donor is positive and one modulo nine on every lift, its
constant is strictly below the source's at the original price `2^65`, its slope is affordable,
and the two head equations hold, in straight or crossed order. `witness` gives the literal
`Row314RunOneSourceOriginalClient.Witness` and `original` the original comparison `Q` at the
same buyer, from shortcut invariance and the buyer's own original `Below`.

The wallet is a hypothesis of this module. `witness_of_le` and `original_of_le` need only
`stock (val d k) ≤ val d k`.
-/
namespace CollatzConjecture.Row314SignedFloorBuyer
open Function
open Row314RegisteredCarryCharts (source buyer)
open Row314DirectAffineCoupons (Form val cut upper val_cut stock)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SignedCarryBuyer (Sign signedAgree meet_of_signedAgree val_upper)
set_option autoImplicit false

/-- The source progression `r + m * k` as an affine form in the lift. -/
abbrev sourceForm (r m : ℕ) : Form := cut source r m

theorem sourceForm_val (r m k : ℕ) : val (sourceForm r m) k = val source (r+m*k) :=
  val_cut source r m k

theorem sourceForm_upper_val (r m k : ℕ) :
    val (upper (sourceForm r m)) k = 9*val source (r+m*k)-1 := by
  have pos : 0 < (sourceForm r m).1 := by
    show 0 < 273737926450+990677827584*r
    omega
  rw [val_upper _ pos, sourceForm_val]

/-- The finite check of one signed Floor chart: positivity and unit of the donor, the strict
initial original price, an affordable slope, and the two head equations at clocks `24` and
`h`: sign `0` on the lower source arm and sign `z` on the upper one. -/
def check (r m : ℕ) (d : Form) (h : ℕ) (crossed : Bool) (z : Sign) : Bool :=
  decide (0 < d.1 ∧ d.1 % 9 = 1 ∧ d.2 % 9 = 0 ∧
    d.1 < 2^65*(sourceForm r m).1 ∧ d.2 ≤ 2^65*(sourceForm r m).2) &&
  (if crossed then
    signedAgree .zero 24 h (sourceForm r m) (upper d) &&
    signedAgree z 24 h (upper (sourceForm r m)) d
  else
    signedAgree .zero 24 h (sourceForm r m) d &&
    signedAgree z 24 h (upper (sourceForm r m)) (upper d))

/-- The literal original witness from a wallet bound `stock (val d k) ≤ val d k`. -/
theorem witness_of_le (r m : ℕ) (d : Form) (h : ℕ) (crossed : Bool) (z : Sign)
    (wallet : ∀ k, stock (val d k) ≤ val d k)
    (ok : check r m d h crossed z = true) (k : ℕ)
    (high : z.Admits (shortcutStep^[24] (9*val source (r+m*k)-1))) :
    Witness (val source (r+m*k)) := by
  unfold check at ok
  obtain ⟨numbers, heads⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨first, unit, stride, constant, slope⟩ := of_decide_eq_true numbers
  have source_at := sourceForm_val r m k
  have upper_source := sourceForm_upper_val r m k
  have upper_donor := val_upper d first k
  have positive : 0 < val d k := Nat.add_pos_left first _
  have one : val d k % 9 = 1 := by
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero stride
    show (d.1+d.2*k) % 9 = 1
    rw [hq, Nat.mul_assoc]
    omega
  have cheaper : val d k < 2^65*val source (r+m*k) := by
    rw [← source_at]
    have slopes := Nat.mul_le_mul_right k slope
    have right : 2^65*val (sourceForm r m) k =
        2^65*(sourceForm r m).1+2^65*(sourceForm r m).2*k := by
      show 2^65*((sourceForm r m).1+(sourceForm r m).2*k) = _
      ring
    rw [right]
    show d.1+d.2*k < _
    exact Nat.add_lt_add_of_lt_of_le constant slopes
  refine ⟨val d k, positive, one, lt_of_le_of_lt (wallet k) cheaper, ?_⟩
  split at heads
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k trivial
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at, upper_donor] at m₁
    rw [upper_source] at m₂
    exact Or.inr ⟨m₁, m₂⟩
  · obtain ⟨lower, higher⟩ := Bool.and_eq_true_iff.mp heads
    have m₁ := meet_of_signedAgree lower k trivial
    have m₂ := meet_of_signedAgree higher k (by rw [upper_source]; exact high)
    rw [source_at] at m₁
    rw [upper_source, upper_donor] at m₂
    exact Or.inl ⟨m₁, m₂⟩

/-- The original comparison `Q` from a wallet bound `stock (val d k) ≤ val d k`. -/
theorem original_of_le (r m : ℕ) (d : Form) (h : ℕ) (crossed : Bool) (z : Sign)
    (wallet : ∀ k, stock (val d k) ≤ val d k)
    (ok : check r m d h crossed z = true) (k : ℕ)
    (high : z.Admits (shortcutStep^[24] (9*val source (r+m*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*k))) :
    ThreeLowPairRank.Q P (buyer (r+m*k)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(r+m*k)) _ inv prior
  intro g v addr param
  have ev : v=r+m*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _)
    (witness_of_le r m d h crossed z wallet ok k high)

/-- The literal original witness of a signed Floor chart: the fee-one donor, its original stock
below the source's and both physical meetings, on every lift the upper sign admits. -/
theorem witness (r m : ℕ) (d : Form) (h : ℕ) (crossed : Bool) (z : Sign)
    (wallet : ∀ k, stock (val d k) = val d k)
    (ok : check r m d h crossed z = true) (k : ℕ)
    (high : z.Admits (shortcutStep^[24] (9*val source (r+m*k)-1))) :
    Witness (val source (r+m*k)) :=
  witness_of_le r m d h crossed z (fun k => (wallet k).le) ok k high

/-- The reusable signed Floor buyer. One checked chart with a fee-one wallet gives the original
comparison `Q` at the buyer of every lift its upper sign admits, from shortcut invariance and
the buyer's own original `Below`. -/
theorem original (r m : ℕ) (d : Form) (h : ℕ) (crossed : Bool) (z : Sign)
    (wallet : ∀ k, stock (val d k) = val d k)
    (ok : check r m d h crossed z = true) (k : ℕ)
    (high : z.Admits (shortcutStep^[24] (9*val source (r+m*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*k))) :
    ThreeLowPairRank.Q P (buyer (r+m*k)) :=
  original_of_le r m d h crossed z (fun k => (wallet k).le) ok k high inv prior

#print axioms witness_of_le
#print axioms original_of_le
#print axioms witness
#print axioms original
end CollatzConjecture.Row314SignedFloorBuyer
