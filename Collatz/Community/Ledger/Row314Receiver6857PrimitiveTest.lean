import Collatz.Community.Ledger.Row314BoardB16IssuerTest
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314Receiver6857PrimitiveTest
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (Used book)
open Row314BoardB16IssuerTest (apart miss)
def row0 : Form := ⟨3949714,75497472⟩
def row3 : Form := ⟨18105490,75497472⟩
def gate0 : Form := ⟨2660157375634,12524124635136⟩
def gate3 : Form := ⟨4849943698,38654705664⟩
def helper1 : Form := ⟨41564958994,195689447424⟩
def helper2 : Form := ⟨374084631442,1761205026816⟩
def helper3 : Form := ⟨498779507602,2348273369088⟩

def sample (i : ℕ) : Bool := match book.get i with
  | none => true
  | some n => n.edges.all fun e => e.prior.isSome ||
    ((apart e.gate.form row0 || decide (i=929 ∧ e.gate.form=gate0)) &&
     (apart e.gate.form row3 || decide (i=1846 ∧ e.gate.form=gate3)))
def Good (a n : ℕ) := ∀ i, a ≤ i → i < a+n → sample i=true
theorem page {a n : ℕ} (ok : (List.range n).all (fun t => sample (a+t))=true) : Good a n := by
  intro i lo hi
  have r := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [show a+(i-a)=i by omega] using r

theorem join {a n m : ℕ} (x : Good a n) (y : Good (a+n) m) : Good a (n+m) := by
  intro i lo hi
  by_cases h : i < a+n
  · exact x i lo h
  · exact y i (by omega) (by omega)

private theorem within {i : ℕ} {n : Node} (has : book.get i=some n) : i<4865 := by
  by_contra h
  have eqn : i-4865+4865=i := by omega
  have e := Row314BoardTernaryGraphClosed.after_end (i-4865)
  rw [eqn,has] at e
  contradiction

def listed (f : Form) : Bool := match book.get 929 with
  | none => false
  | some n => n.edges.any fun e => e.prior.isNone && decide (e.gate.form=f)
theorem listed_used {f : Form} (yes : listed f=true) (v : ℕ) : Used 929 v (value f v) := by
  cases h : book.get 929 with
  | none => simp [listed,h] at yes
  | some n =>
    simp [listed,h] at yes
    obtain ⟨e,hm,bare,eq⟩ := yes
    rw [←eq]
    exact Row314AffineTerminals.Terminal.primitive h hm bare

theorem from0 (ok : Good 0 4865) {i v b : ℕ} (path : Used i v b) :
    ∀ k, b=value row0 k → ∃ t, b=value gate0 t ∧
      Used i v (value helper1 t) ∧ Used i v (value helper2 t) ∧ Used i v (value helper3 t) := by
  induction path with
  | @primitive i v n e found member bare =>
    intro k addr
    have whole := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at whole
    have good := List.all_eq_true.mp whole _ member
    simp only [bare,Option.isSome_none,Bool.false_or,Bool.and_eq_true_iff] at good
    rcases Bool.or_eq_true_iff.mp good.1 with out|right
    · exact (miss out v k addr).elim
    obtain ⟨rfl,eq⟩ := of_decide_eq_true right
    exact ⟨v, congrArg (fun f => value f v) eq, listed_used (by decide +kernel) v,
      listed_used (by decide +kernel) v,listed_used (by decide +kernel) v⟩
  | @via i v n e refNo child j b found mem ref dep link hdr prior_ ih =>
    intro k eq
    obtain ⟨t,et,h1,h2,h3⟩ := ih k eq
    exact ⟨t,et,Row314AffineTerminals.Terminal.via found mem ref dep link hdr h1,
      Row314AffineTerminals.Terminal.via found mem ref dep link hdr h2,
      Row314AffineTerminals.Terminal.via found mem ref dep link hdr h3⟩

theorem from3 (ok : Good 0 4865) {i v b : ℕ} (path : Used i v b) :
    ∀ k, b=value row3 k → ∃ t, b=value gate3 t := by
  induction path with
  | @primitive i v n e found member bare =>
    intro k addr
    have whole := ok _ (Nat.zero_le _) (within found)
    rw [sample,found] at whole
    have good := List.all_eq_true.mp whole _ member
    simp only [bare,Option.isSome_none,Bool.false_or,Bool.and_eq_true_iff] at good
    rcases Bool.or_eq_true_iff.mp good.2 with out|right
    · exact (miss out v k addr).elim
    exact ⟨v, congrArg (fun f => value f v) (of_decide_eq_true right).2⟩
  | via _ _ _ _ _ _ _ ih => exact ih
#print axioms from0
#print axioms from3
end CollatzConjecture.Row314Receiver6857PrimitiveTest
