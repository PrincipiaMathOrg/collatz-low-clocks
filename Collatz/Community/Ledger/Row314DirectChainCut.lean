import Collatz.Community.Ledger.Row314DirectChainPrices
import Collatz.Community.Ledger.Row314MiddleFootprints

/-! # A generic Middle cut for DirectSupport-helper affine chains

For an `AffineHelperChain.Chain` `C` that is `Valid` and `Small`, whose every hop fits one of
the 13 `Row314DirectChainPrices.tickets` (`Hops C`), and whose caller form is `Safe` and on
row 314 (`Caller C`, no companion-five requirement), `pay` buys the caller's tripling pair at
`Row314MiddleRaise.weight E L` for every promotion `E` and scale `L`: each helper has unit
weight (`Row314DirectChainPrices.unit`), the live caller has weight at least itself.

`Remaining book L P` is `Row314MiddleFootprints.Remaining L P` with every `h` whose parent is
some caller value of some chain of `book` cut out; `remaining_iff` proves the two equivalent
given `Good book`, keeping `¬Paid` and all other guards explicit.
This packages `Row314Cell27AtMiddle` and the cell-32 draft for arbitrary certified data.
-/

namespace CollatzConjecture.Row314DirectChainCut
open AffineHelperChain (Chain)
open ThreeHeightSixGateCertificates (Form value Safe safe_at)
open Row314CommonRank (Paid)
open Row314TariffBottom (parent)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- Every hop is inside a physical DirectSupport ticket ray. -/
def Hops (C : Chain) : Bool :=
  C.hops.all (fun h => Row314DirectChainPrices.tickets.any (fun g => Row314DirectChainPrices.fits g h.form))

/-- The caller form is safe and lies on row 314. -/
def Caller (C : Chain) : Bool :=
  decide (C.caller.constant % 288 = 82 ∧ C.caller.slope % 288 = 0 ∧ Safe C.caller)

theorem donor {g : Row314DirectChainPrices.Ticket} {f : Form}
    (ok : Row314DirectChainPrices.fits g f = true) (z : ℕ) :
    Row314DirectSupport.Donors (value f z) := by
  obtain ⟨le,⟨p,hp⟩,⟨q,hq⟩⟩ := of_decide_eq_true ok
  have base : f.constant = g.base+g.stride*p := by omega
  have eq : value f z = g.base+g.stride*(p+q*z) := by
    unfold value
    rw [base,hq]
    ring
  rw [eq]
  exact g.sound _

theorem caller_floor {C : Chain} (caller : Caller C = true) (E : ℕ → Prop) (L z : ℕ) :
    value C.caller z ≤ Row314MiddleRaise.weight E L (value C.caller z) := by
  obtain ⟨res,per,safe⟩ := of_decide_eq_true caller
  have row : value C.caller z % 288 = 82 := mod_val C.caller z _ _ res per
  have live : ThreeRow224Price.Live (value C.caller z) :=
    ThreeRow224Price.live_of_cheap (safe_at safe z).1 (Or.inr row)
  change _ ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price E) _ _
  rw [ThreeRow314Price.at_open314 live row]
  exact Nat.le_mul_of_pos_left _ (Row314MiddleRaise.positive E _)

/-- A certified DirectSupport chain buys its caller at every Middle promotion rank. -/
theorem pay {C : Chain} (geometry : C.Valid) (small : C.Small) (hops : Hops C = true)
    (caller : Caller C = true) (E : ℕ → Prop) (L z : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (value C.caller z)) :
    P (value C.caller z) ↔ P (9 * value C.caller z - 1) := by
  apply AffineHelperChain.Chain.pay_small inv geometry small z _ below
  intro h mem
  obtain ⟨g,_,fit⟩ := List.any_eq_true.mp (List.all_eq_true.mp hops h mem)
  rw [Row314DirectChainPrices.unit (donor fit z) E L]
  exact (AffineHelperChain.Chain.small_values small z h mem).2.1.trans_le (caller_floor caller E L z)

/-- Every chain of the book is certified. -/
def Good (book : List Chain) : Prop :=
  ∀ C ∈ book, C.Valid ∧ C.Small ∧ Hops C = true ∧ Caller C = true

/-- `h` is the index of some caller value of some chain of the book. -/
def Selected (book : List Chain) (h : ℕ) : Prop :=
  ∃ C ∈ book, ∃ z, parent h = value C.caller z

/-- The MiddleFootprints obligation with all the book's caller progressions removed. -/
def Remaining (book : List Chain) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314MiddleFootprints.Explicit h → ¬ Paid (Row314MiddleFootprints.weight L) h →
    ¬ Selected book h → TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (parent h) →
      (P (parent h) ↔ P (9 * parent h - 1))

theorem selected_pay {book : List Chain} (good : Good book) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (E : ℕ → Prop) (L : ℕ) {h : ℕ} (cut : Selected book h)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight E L) P (parent h)) :
    P (parent h) ↔ P (9 * parent h - 1) := by
  obtain ⟨C,mem,z,e⟩ := cut
  obtain ⟨geometry,small,hops,caller⟩ := good C mem
  rw [e] at below ⊢
  exact pay geometry small hops caller E L z inv below

theorem remaining_iff {book : List Chain} (good : Good book) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining book L P := by
  constructor
  · intro old h ex paid _ below
    exact old h ex.1 ex.2.1 ex.2.2.1 paid ex.2.2.2 below
  · intro next h tight sp six paid extra below
    by_cases cut : Selected book h
    · exact selected_pay good inv Row314MiddleFootprints.Allowed L cut below
    · exact next h ⟨tight,sp,six,extra⟩ paid cut below

theorem open_steps_iff_remaining {book : List Chain} (good : Good book) {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining book L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans
    (remaining_iff good OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L)

#print axioms donor
#print axioms pay
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314DirectChainCut
