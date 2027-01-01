import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint

namespace CollatzConjecture.OneFamilySparsePairChargeTable

open OneFamilySparsePairTwoPoint (Checks)
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)

/-- A fully binary cell common to one or more physical request congruences. -/
structure Cell where
  base : ℕ
  clocks : ℕ
  deriving DecidableEq

def check (c : Cell) : Bool :=
  decide (0<c.base) &&
  decide (shortcutStep^[c.clocks] c.base = shortcutStep^[c.clocks] (9*c.base-1)) &&
  decide (shortcutStep^[c.clocks] (c.base+2^c.clocks) =
    shortcutStep^[c.clocks] ((9*c.base-1)+9*2^c.clocks))

theorem valid {c : Cell} (ok : check c=true) : 0<c.base ∧ Checks c.base (2^c.clocks) c.clocks := by
  simpa only [check, Checks, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] using ok

private theorem extend_clock {u v i j : ℕ} (less : i≤j)
    (equal : shortcutStep^[i] u = shortcutStep^[i] v) :
    shortcutStep^[j] u = shortcutStep^[j] v := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le less
  rw [Nat.add_comm i,Function.iterate_add_apply, Function.iterate_add_apply,equal]

/-- A validated binary cell pays every original Jacobi reading whose charge and period are contained in it. -/
theorem paid {c : Cell} (ok : check c=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B b a e k t r start mult : ℕ} (buyer : B=b+2^a*3^e*t) (pos : 0<b)
    (readout : Accepts B (b+2^a*3^e*r) (2^(a+k)*3^e))
    (base_eq : b+2^a*3^e*r=c.base+2^c.clocks*start)
    (period_eq : 2^(a+k)*3^e=2^c.clocks*mult) (clocks : c.clocks≤a+k) : Q P B := by
  obtain ⟨bp, verify⟩ := valid ok
  have eqAt (i : ℕ) : shortcutStep^[a+k] (c.base+2^c.clocks*i) =
      shortcutStep^[a+k] (9*(c.base+2^c.clocks*i)-1) :=
    extend_clock clocks (OneFamilySparsePairTwoPoint.all_cofactors bp (dvd_refl _) verify i)
  apply OneFamilySparsePairTwoPoint.paid_by_reading inv buyer pos readout
  constructor
  · rw [base_eq]
    exact eqAt start
  · let base := b+2^a*3^e*r
    let step := 2^(a+k)*3^e
    have positive : 0<base := Nat.add_pos_left pos _
    have upper : (9*base-1)+9*step = 9*(base+step)-1 := by
      rw [Nat.mul_add]
      omega
    change shortcutStep^[a+k] (base+step) = shortcutStep^[a+k] ((9*base-1)+9*step)
    have lower : base+step=c.base+2^c.clocks*(start+mult) := by
      dsimp [base,step]
      rw [base_eq,period_eq]
      ring
    rw [upper,lower]
    exact eqAt (start+mult)

/-- Integer evidence that one original reading lies in a validated binary cell. -/
structure Reading where
  id : ℕ
  base : ℕ
  twos : ℕ
  threes : ℕ
  bits : ℕ
  residue : ℕ
  start : ℕ
  mult : ℕ
  deriving DecidableEq

def stride (w : Reading) := 2^w.twos*3^w.threes
def charge (w : Reading) := w.base+stride w*w.residue
def period (w : Reading) := 2^(w.twos+w.bits)*3^w.threes

def binds (c : Cell) (w : Reading) : Bool :=
  decide (0<w.base ∧ charge w=c.base+2^c.clocks*w.start ∧
    period w=2^c.clocks*w.mult ∧ c.clocks≤w.twos+w.bits)

theorem paid_reading {c : Cell} {w : Reading} (cell_ok : check c=true) (binding : binds c w=true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (B t : ℕ)
    (buyer : B=w.base+stride w*t) (readout : Accepts B (charge w) (period w)) : Q P B := by
  have facts : 0<w.base ∧ charge w=c.base+2^c.clocks*w.start ∧
      period w=2^c.clocks*w.mult ∧ c.clocks≤w.twos+w.bits := of_decide_eq_true binding
  exact paid cell_ok inv buyer facts.1 readout facts.2.1 facts.2.2.1 facts.2.2.2

abbrev Group := Cell × List Reading

def groupOK (g : Group) : Bool := check g.1 && g.2.all (binds g.1)

/-- Each physical cell is validated once for all the indexed charges it contains. -/
theorem paid_group {groups : List Group} (ok : groups.all groupOK=true)
    {c : Cell} {ws : List Reading} {w : Reading} (cg : (c,ws)∈groups) (wc : w∈ws)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (B t : ℕ)
    (buyer : B=w.base+stride w*t) (readout : Accepts B (charge w) (period w)) : Q P B := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok (c,ws) cg)
  exact paid_reading h.1 (List.all_eq_true.mp h.2 w wc) inv B t buyer readout

#print axioms paid_reading
#print axioms paid
end CollatzConjecture.OneFamilySparsePairChargeTable
