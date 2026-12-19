import Collatz.Community.Ledger.Row314FloorTable

namespace CollatzConjecture.Row314TicketChecker

open ThreeHeightSixGateCertificates (Form value Gate Avoids)
open Row314FootInterior (Receipt)
open Row314FootRank (Foot CompanionBook)
open Row314PositiveFloor (Ticket)
open Row314JointInterior (PathData)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314FootCallerCheap (Paired)
open Row314FloorTable (Low Align sub)

/-- Boolean form of the landed decidable `Low` guard
    (residue checks plus the four `Avoids` conditions). -/
def lowOK (x : Form) : Bool := decide (Low x)

lemma lowOK_iff {x : Form} : lowOK x = true ↔ Low x := by
  simp [lowOK]

/-- Boolean form of the landed `Align` guard. -/
def alignOK (x f : Form) : Bool := decide (Align x f)

lemma alignOK_iff {x f : Form} : alignOK x f = true ↔ Align x f := by
  simp [alignOK]

/-- Interior alignment check of one candidate form against a fixed receipt list. -/
def interiorsOK (x : Form) (rs : List Receipt) : Bool :=
  rs.all fun r => alignOK x r.gate.form

lemma interiorsOK_iff {x : Form} {rs : List Receipt} :
    interiorsOK x rs = true ↔ ∀ r ∈ rs, Align x r.gate.form := by
  simp [interiorsOK, alignOK_iff, List.all_eq_true]

/-- Companion-book alignment check of one candidate form against a fixed gate list. -/
def footsOK (x : Form) (bs : List Gate) : Bool :=
  bs.all fun e => alignOK x e.form

lemma footsOK_iff {x : Form} {bs : List Gate} :
    footsOK x bs = true ↔ ∀ e ∈ bs, Align x e.form := by
  simp [footsOK, alignOK_iff, List.all_eq_true]

/-- Whole fixed-list checker: every candidate label passes `Low` and both
    alignment checks against the fixed receipt list and companion book. -/
def coverOK (xs : List Form) (rs : List Receipt) (bs : List Gate) : Bool :=
  xs.all fun x => lowOK x && interiorsOK x rs && footsOK x bs

lemma coverOK_iff {xs : List Form} {rs : List Receipt} {bs : List Gate} :
    coverOK xs rs bs = true ↔
      ∀ x ∈ xs, Low x ∧ (∀ r ∈ rs, Align x r.gate.form) ∧
        (∀ e ∈ bs, Align x e.form) := by
  simp only [coverOK, List.all_eq_true, Bool.and_eq_true, lowOK_iff,
    interiorsOK_iff, footsOK_iff]
  constructor
  · intro h x hx
    exact ⟨(h x hx).1.1, (h x hx).1.2, (h x hx).2⟩
  · intro h x hx
    exact ⟨⟨(h x hx).1, (h x hx).2.1⟩, (h x hx).2.2⟩

/-- `R_d = 0` for a fixed label list, formalized as checker acceptance:
    every label in the list passes `Low` and both alignment checks. -/
def RdZero (xs : List Form) (rs : List Receipt) (bs : List Gate) : Prop :=
  coverOK xs rs bs = true

/-- Soundness via the landed `pay` route: a checked candidate with a
    `Floor LowDonors` price-layer witness at `value x n` is a `Ticket`.
    The `Floor` hypothesis is the Shield-price layer
    (`Row314StratifiedPrice.Floor`); the boolean checker decides the
    `Low`/`Align` guards only. -/
theorem ticket_of_pay_check {x : Form} (hx : lowOK x = true) {n : ℕ}
    (hfl : Floor LowDonors (value x n)) : Ticket (value x n) :=
  Row314FloorTable.pay (lowOK_iff.mp hx) hfl

/-- Soundness via the landed `interior` route: a checked candidate aligned
    with one receipt of a `PathData` book is a `Ticket` at every parameter. -/
theorem ticket_of_interior_check {x : Form} {rs : List Receipt} {r : Receipt}
    (tag : PathData rs) (mem : r ∈ rs) (hx : lowOK x = true)
    (hxs : interiorsOK x rs = true) (n : ℕ) : Ticket (value x n) :=
  Row314FloorTable.interior tag mem (lowOK_iff.mp hx)
    ((interiorsOK_iff.mp hxs) r mem) n

/-- Soundness via the landed `foot` route: a checked candidate aligned with
    one companion-book gate gives `Foot` at every parameter. -/
theorem foot_of_check {x : Form} {bs : List Gate} {e : Gate}
    (tag : CompanionBook bs) (mem : e ∈ bs)
    (hxs : footsOK x bs = true) (n : ℕ) : Foot (value x n) :=
  Row314FloorTable.foot tag mem ((footsOK_iff.mp hxs) e mem) n

/-- Soundness via the landed `direct` route. -/
theorem ticket_of_direct_check {a x p : Form} {n : ℕ}
    (tag : ∀ u, Row314DirectSupport.Donors (value a u))
    (hx : lowOK x = true) (aff : x = sub a p) :
    Ticket (value x n) :=
  Row314FloorTable.direct tag p (lowOK_iff.mp hx) aff n

/-- Soundness via the landed `paired` (cheap-caller) route. -/
theorem ticket_of_paired_check {a x p : Form} {gs bs : List Gate}
    {g e : Gate} {n : ℕ}
    (tag : Paired a gs) (mem : g ∈ gs) (book : CompanionBook bs) (pick : e ∈ bs)
    (hx : lowOK x = true) (aff : x = sub g.form p)
    (hok : alignOK (sub a p) e.form = true) :
    Ticket (value x n) :=
  Row314FloorTable.paired tag mem book pick p (lowOK_iff.mp hx) aff
    (alignOK_iff.mp hok) n

/-- Label-graph soundness, pay route: if `R_d = 0` (checker acceptance on the
    fixed label list) and every label carries its `Floor` price-layer witness,
    then every label value is a `Ticket`. -/
theorem coverOK_sound_ticket {xs : List Form} {rs : List Receipt} {bs : List Gate}
    (h : RdZero xs rs bs)
    (hfl : ∀ x ∈ xs, ∀ n, Floor LowDonors (value x n)) :
    ∀ x ∈ xs, ∀ n, Ticket (value x n) := by
  intro x hx n
  have hl : Low x := ((coverOK_iff.mp h) x hx).1
  exact Row314FloorTable.pay hl (hfl x hx n)

/-- Label-graph soundness, interior route: under `R_d = 0` and a `PathData`
    book, every label aligned with a chosen receipt is a `Ticket`. -/
theorem coverOK_sound_interior {xs : List Form} {rs : List Receipt} {bs : List Gate}
    (h : RdZero xs rs bs) (tag : PathData rs) {r : Receipt} (mem : r ∈ rs) :
    ∀ x ∈ xs, ∀ n, Ticket (value x n) := by
  intro x hx n
  have h1 := (coverOK_iff.mp h) x hx
  exact Row314FloorTable.interior tag mem h1.1 (h1.2.1 r mem) n

/-- Label-graph soundness, foot route: under `R_d = 0` and a companion book,
    every label aligned with a chosen gate gives `Foot`. -/
theorem coverOK_sound_foot {xs : List Form} {rs : List Receipt} {bs : List Gate}
    (h : RdZero xs rs bs) (tag : CompanionBook bs) {e : Gate} (mem : e ∈ bs) :
    ∀ x ∈ xs, ∀ n, Foot (value x n) := by
  intro x hx n
  have h1 := (coverOK_iff.mp h) x hx
  exact Row314FloorTable.foot tag mem (h1.2.2 e mem) n

#print axioms ticket_of_pay_check
#print axioms ticket_of_interior_check
#print axioms coverOK_sound_ticket
#print axioms coverOK_sound_interior
#print axioms coverOK_sound_foot

end CollatzConjecture.Row314TicketChecker
