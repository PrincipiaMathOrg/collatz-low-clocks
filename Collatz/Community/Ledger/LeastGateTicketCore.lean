import Collatz.Community.Ledger.LeastGateBudgetCore

/- Least gate, terminal ticket interval slice
   (lean-8cf5e0562693).  Distinct from
   LeastGateStockCore (gate c < 0.351 a, least
   minimality) and LeastGateBudgetCore (256/729
   budget band): the half-open terminal ticket
   interval, its contact/overlap criterion, and
   move iff ticket contact and the gate holds.
   Kstock instantiation (owner/donor unmarked
   old = Kstock) remains an explicit unproved
   input; remainder released. -/

namespace LeastGateTicketCore

/-- A terminal ticket `t` contacts the half-open
    interval `[lo, hi)`. -/
def Ticket (lo hi t : Nat) : Prop :=
  lo ≤ t ∧ t < hi

theorem ticket_iff {lo hi t : Nat} :
    Ticket lo hi t ↔ lo ≤ t ∧ t < hi :=
  Iff.rfl

/-- No ticket below the interval contacts it. -/
theorem not_ticket_of_lt {lo hi t : Nat}
    (h : t < lo) : ¬ Ticket lo hi t :=
  fun ht => absurd ht.1 (by omega)

/-- No ticket at or above the right endpoint
    contacts the half-open interval; the endpoint
    itself is excluded. -/
theorem not_ticket_of_ge {lo hi t : Nat}
    (h : hi ≤ t) : ¬ Ticket lo hi t :=
  fun ht => absurd ht.2 (by omega)

/-- An empty or inverted interval has no ticket:
    contact forces `lo < hi`. -/
theorem lo_lt_hi_of_ticket {lo hi t : Nat}
    (h : Ticket lo hi t) : lo < hi := by
  obtain ⟨h1, h2⟩ := h
  omega

/-- Ticket contact is invariant under a common
    shift of interval and ticket. -/
theorem ticket_shift {lo hi t k : Nat} :
    Ticket (lo + k) (hi + k) (t + k) ↔
      Ticket lo hi t := by
  constructor <;> intro h <;> obtain ⟨h1, h2⟩ := h <;> constructor <;> omega

/-- Contact is monotone under widening the
    interval on both sides. -/
theorem ticket_mono {lo₁ hi₁ lo₂ hi₂ t : Nat}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    (h : Ticket lo₁ hi₁ t) :
    Ticket lo₂ hi₂ t := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> omega

/-- Two ticket intervals have a common ticket iff
    they overlap: `max lo₁ lo₂ < min hi₁ hi₂`.
    The least common ticket is `max lo₁ lo₂`. -/
theorem overlap_iff {lo₁ hi₁ lo₂ hi₂ : Nat} :
    (∃ t, Ticket lo₁ hi₁ t ∧ Ticket lo₂ hi₂ t) ↔
      max lo₁ lo₂ < min hi₁ hi₂ := by
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨ha, hb⟩ := h1
    obtain ⟨hc, hd⟩ := h2
    omega
  · intro h
    exact ⟨max lo₁ lo₂, by constructor <;> omega,
      by constructor <;> omega⟩

/-- Intervals that merely touch at an endpoint,
    or are separated, share no ticket: component
    contact excludes endpoint-only contact. -/
theorem no_common_of_le {lo₁ hi₁ lo₂ hi₂ : Nat}
    (h : hi₁ ≤ lo₂) :
    ¬ ∃ t, Ticket lo₁ hi₁ t ∧ Ticket lo₂ hi₂ t := by
  rintro ⟨t, h1, h2⟩
  obtain ⟨ha, hb⟩ := h1
  obtain ⟨hc, hd⟩ := h2
  omega

/-- A move: terminal ticket contact together with
    the 0.351 gate `1000 * c < 351 * a`. -/
def Move (lo hi t a c : Nat) : Prop :=
  Ticket lo hi t ∧ 1000 * c < 351 * a

theorem move_iff {lo hi t a c : Nat} :
    Move lo hi t a c ↔
      Ticket lo hi t ∧ 1000 * c < 351 * a :=
  Iff.rfl

/-- No contact, no move, whatever the gate. -/
theorem no_move_of_not_ticket {lo hi t a c : Nat}
    (h : ¬ Ticket lo hi t) :
    ¬ Move lo hi t a c :=
  fun hm => h hm.1

/-- Gate failure excludes a move even with ticket
    contact: contact alone does not pay. -/
theorem no_move_of_gate_failure {lo hi t a c : Nat}
    (h : ¬ 1000 * c < 351 * a) :
    ¬ Move lo hi t a c :=
  fun hm => h hm.2

/-- A move pays the improved budget: contact plus
    gate implies `729 * c < 256 * a` for `a > 0`,
    by the landed budget slice. -/
theorem move_implies_budget {lo hi t a c : Nat}
    (ha : 0 < a) (h : Move lo hi t a c) :
    729 * c < 256 * a :=
  LeastGateBudgetCore.gate_implies_budget ha h.2

/-- Assembly with the Kstock identification kept
    as an explicit unproved input: a move plus
    Kstock gives contact, budget, and Kstock. -/
theorem package (kstock : Prop) (hk : kstock)
    {lo hi t a c : Nat} (ha : 0 < a)
    (h : Move lo hi t a c) :
    kstock ∧ Ticket lo hi t ∧ 729 * c < 256 * a :=
  ⟨hk, h.1, move_implies_budget ha h⟩

end LeastGateTicketCore
