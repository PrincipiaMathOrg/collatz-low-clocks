import Collatz.Community.Ledger.Row314TransferComponents
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314CircuitPayments

open AffineHelperChain (Chain Hop chainOK)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open Row314BuyerFootprints (weight)
open Row314OrientedTransfers (Available)
open Row314TariffBottom (parent Goal)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- An even number of the displayed tripling comparisons disagree. -/
def EvenFailures (P : ℕ → Prop) : List ℕ → Prop
  | [] => True
  | b :: bs => Q P b ↔ EvenFailures P bs

private theorem even_append (P : ℕ → Prop) (xs ys : List ℕ) :
    EvenFailures P (xs ++ ys) ↔ (EvenFailures P xs ↔ EvenFailures P ys) := by
  induction xs with
  | nil => simp [EvenFailures]
  | cons x xs ih =>
    simp only [List.cons_append, EvenFailures, ih]
    tauto

private theorem even_perm {P : ℕ → Prop} {xs ys : List ℕ} (p : xs.Perm ys) :
    EvenFailures P xs ↔ EvenFailures P ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [EvenFailures, ih]
  | swap x y xs => simp only [EvenFailures]; tauto
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem hop_agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : Hop} (ok : h.Valid) (z : ℕ) :
    (P (value h.entry z) ↔ P (value h.exit z)) ↔ Q P (value h.form z) := by
  obtain ⟨positive, entry, exit⟩ := ok
  obtain ⟨l₁,u₁⟩ := endpoints_labels inv (k := z) positive entry
  obtain ⟨l₂,u₂⟩ := endpoints_labels inv (k := z) positive exit
  cases direction : h.backwards <;>
    simp only [Hop.entry, Hop.exit, direction, Bool.false_eq_true, ite_false, ite_true,
      ThreeLowPairRank.Q] <;> tauto

private theorem path_agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (hs : List Hop) (x y : Form)
    (valid : (hs.all fun h => decide h.Valid) = true) (path : chainOK x hs y = true) :
    (P (value x z) ↔ P (value y z)) ↔ EvenFailures P (hs.map fun h => value h.form z) := by
  induction hs generalizing x with
  | nil =>
    have eq : x = y := of_decide_eq_true path
    simp [eq, EvenFailures]
  | cons h hs ih =>
    obtain ⟨vh,vt⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨eh,et⟩ := Bool.and_eq_true_iff.mp path
    have eq : x = h.entry := of_decide_eq_true eh
    have front := hop_agreement inv (of_decide_eq_true vh) z
    have rest := ih h.exit vt et
    rw [eq]
    simp only [List.map_cons, EvenFailures]
    tauto

def boundary (c : Chain) (z : ℕ) : List ℕ :=
  value c.caller z :: c.hops.map (fun h => value h.form z)

/-- A checked chain gives the exact parity of its boundary, even when none
of the individual helper comparisons is known at the caller's weight. -/
theorem chain_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : Chain} (ok : c.Valid) (z : ℕ) : EvenFailures P (boundary c z) := by
  obtain ⟨pos, start, finish, hops, path⟩ := ok
  obtain ⟨lo,_⟩ := endpoints_labels inv (k := z) pos start
  obtain ⟨_,hi⟩ := endpoints_labels inv (k := z) pos finish
  have mid := path_agreement inv z _ _ _ hops path
  change (P (value c.caller z) ↔ P (9*value c.caller z-1)) ↔ _
  exact (iff_congr lo hi).trans mid

/-- All rank tests in a derivation use the same original buyer b. Geometric
chain rows can be combined before any of their remaining terms is priced. -/
inductive Receipt (L b : ℕ) : List ℕ → Prop
  | chart {c : Chain} (ok : c.Valid) (z : ℕ) : Receipt L b (boundary c z)
  | bought {x} : Available L b x → Receipt L b [x]
  | linked {x y} : Row314H2PortBank.Link x y → Receipt L b [x,y]
  | append {xs ys} : Receipt L b xs → Receipt L b ys → Receipt L b (xs ++ ys)
  | perm {xs ys} : xs.Perm ys → Receipt L b xs → Receipt L b ys
  | cancel {x xs} : Receipt L b (x :: x :: xs) → Receipt L b xs
  | spend {x xs} : Available L b x → Receipt L b (x :: xs) → Receipt L b xs

theorem sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L b xs}
    (below : TriplingAgreementBelowWith (weight L) P b) (r : Receipt L b xs) :
    EvenFailures P xs := by
  induction r with
  | chart ok z => exact chain_even inv ok z
  | bought a => simpa [EvenFailures] using Row314OrientedTransfers.sound inv below a
  | linked hit =>
    simp only [EvenFailures, iff_true]
    exact ⟨Row314H2PortBank.transport inv (Row314TransferComponents.symm hit),
      Row314H2PortBank.transport inv hit⟩
  | append _ _ a c => exact (even_append ..).2 (iff_of_true a c)
  | perm p _ ih => exact (even_perm p).1 ih
  | cancel _ ih => simp only [EvenFailures] at ih; tauto
  | spend a _ ih => exact ih.mp (Row314OrientedTransfers.sound inv below a)

def Covered (L h : ℕ) : Prop := Receipt L (parent h) [parent h]

theorem previously_closed {L h} (old : Row314OrientedTransfers.Closed L h) : Covered L h :=
  .bought old

theorem covered_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h}
    (hit : Covered L h) : Goal (weight L) P h := by
  intro below
  simpa [EvenFailures] using sound inv below hit

#print axioms chain_even
#print axioms covered_pay
end CollatzConjecture.Row314CircuitPayments
