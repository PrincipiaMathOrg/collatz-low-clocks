import Collatz.Community.Ledger.Row314CarryOriginalAtlas
import Collatz.Community.Ledger.Row314SignedCarryBuyer

namespace CollatzConjecture.Row314WideSixSignedAtlas
open Function
open Row314CarryOriginalAtlas (Chart donor caller)
open Row314DirectAffineCoupons (Form val stock cut upper val_cut)
open Row314RegisteredCarryCharts (source buyer onForm onForm_val)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SignedCarryBuyer (Sign signedAgree meet_of_signedAgree val_upper)
set_option autoImplicit false

def registered (c : Chart) : Bool :=
  decide (caller c = onForm c.used.ticket.gate.form c.unitIndex ∧
          (caller c).1%4608=946 ∧ (caller c).2%4608=0 ∧
          (donor c).1%576=82 ∧ (donor c).2%576=0)

/-- The cited original Carry wallet determines the actual stock for every lift. -/
theorem original_price (c : Chart) (ok : registered c = true) (j : ℕ) :
    stock (val (donor c) j) = 2^30 * val (donor c) j := by
  obtain ⟨same,cp,cs,dp,ds⟩ := of_decide_eq_true ok
  have unitPhase : val (caller c) j % 4608 = 946 := by simp [val,Nat.add_mod,Nat.mul_mod,cp,cs]
  have phase : val (donor c) j % 576 = 82 := by simp [val,Nat.add_mod,Nat.mul_mod,dp,ds]
  obtain ⟨gs,reg,hm⟩ := c.entry.registered
  obtain ⟨us,used,um⟩ := c.used.registered
  have gift : Row314TwoFamilyIndependentOne.SixDonor (val (caller c) j) :=
    ⟨unitPhase,us,used,c.used.ticket,um,val c.unitIndex j,
      by rw [same]; exact onForm_val _ _ _⟩
  have edge : Row314CarrySix.Edge (val (caller c) j) (val (donor c) j) :=
    ⟨_,_,reg,c.entry.helper,hm,val c.index j,onForm_val _ _ _,onForm_val _ _ _⟩
  apply Row314Shared54Coupons.carry_price phase
  exact (Row314ShieldCarryCriterion.shield_iff _ _).mpr
    (Or.inl ⟨phase,Or.inr ⟨_,Or.inl gift,edge⟩⟩)
/-- The source progression of a chart as an affine form in the lift. -/
abbrev sourceForm (c : Chart) : Form := cut source c.residue c.modulus

theorem sourceForm_val (c : Chart) (k : ℕ) :
    val (sourceForm c) k = val source (c.residue+c.modulus*k) :=
  val_cut source c.residue c.modulus k

theorem sourceForm_upper_val (c : Chart) (k : ℕ) :
    val (upper (sourceForm c)) k = 9*val source (c.residue+c.modulus*k)-1 := by
  have pos : 0 < (sourceForm c).1 := by
    show 0 < 273737926450+990677827584*c.residue
    omega
  rw [val_upper _ pos, sourceForm_val]

/-- The finite check of one signed chart: its original Carry registration, both strict price
inequalities at the original fee `2^30`, and the two signed head equations at clocks `24` and
`c.donorClock`, in straight or crossed order. `lo` and `hi` are the signs of the lower and the
upper source arm. -/
def check (c : Chart) (lo hi : Sign) : Bool :=
  registered c &&
  decide (2^30*(donor c).1 < 2^65*(sourceForm c).1 ∧
    2^30*(donor c).2 < 2^65*(sourceForm c).2) &&
  (if c.crossed then
    signedAgree lo 24 c.donorClock (sourceForm c) (upper (donor c)) &&
    signedAgree hi 24 c.donorClock (upper (sourceForm c)) (donor c)
  else
    signedAgree lo 24 c.donorClock (sourceForm c) (donor c) &&
    signedAgree hi 24 c.donorClock (upper (sourceForm c)) (upper (donor c)))

/-- A registered donor is positive and one modulo nine on every lift. -/
theorem donor_unit (c : Chart)
    (registered : registered c = true) (k : ℕ) :
    0 < val (donor c) k ∧ val (donor c) k % 9 = 1 ∧ 0 < (donor c).1 := by
  obtain ⟨-, -, -, phase', stride'⟩ := of_decide_eq_true registered
  have phase : (donor c).1 % 576 = 82 := phase'
  have stride : (donor c).2 % 576 = 0 := stride'
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero stride
  have spread : val (donor c) k = (donor c).1+576*(q*k) := by
    show (donor c).1+(donor c).2*k = (donor c).1+576*(q*k)
    rw [hq, Nat.mul_assoc]
  rw [spread]
  generalize (donor c).1 = d₁ at phase ⊢
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The literal original witness: the donor of a signed chart, with its original stock below
the source's and both physical meetings, on every lift the two signs admit. -/
theorem witness (c : Chart) (lo hi : Sign) (ok : check c lo hi = true) (k : ℕ)
    (low : lo.Admits (shortcutStep^[24] (val source (c.residue+c.modulus*k))))
    (high : hi.Admits (shortcutStep^[24] (9*val source (c.residue+c.modulus*k)-1))) :
    Witness (val source (c.residue+c.modulus*k)) := by
  unfold check at ok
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
  have price := original_price c registered k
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

/-- The reusable signed Carry buyer. One checked chart gives the original comparison `Q` at
the buyer of every lift its two signs admit, from shortcut invariance and the buyer's own
original `Below`. -/
theorem original (c : Chart) (lo hi : Sign) (ok : check c lo hi = true) (k : ℕ)
    (low : lo.Admits (shortcutStep^[24] (val source (c.residue+c.modulus*k))))
    (high : hi.Admits (shortcutStep^[24] (9*val source (c.residue+c.modulus*k)-1)))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (c.residue+c.modulus*k))) :
    ThreeLowPairRank.Q P (buyer (c.residue+c.modulus*k)) := by
  apply Row314RunOneSourceOriginalClient.consume
    (321148848+1162261467*(c.residue+c.modulus*k)) _ inv prior
  intro h v addr param
  have ev : v=c.residue+c.modulus*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) (witness c lo hi ok k low high)


#print axioms original_price
#print axioms witness
#print axioms original
end CollatzConjecture.Row314WideSixSignedAtlas
