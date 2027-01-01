import Collatz.Community.Ledger.Row314AxisEquivalence
import Collatz.Community.Ledger.Row314Ray40AxisClosed

/-!
# Shield on the chart `C n`, and original paths on the whole 81-fold line

Part lean-87f7911d99e9, from n-8e9416f3fa and n-235cfa8c6e.

* `shield_chart`: for an arbitrary companion-six predicate `R`, a Shield point of
  `C n = 280260370 + 2038431744 n` lies on `165393231634 + 110075314176 t`.
* `source81`, `source27`: a Source on the 81-fold or 27-fold line lies on the common axis `B3`.
  This uses `WalletOuterSource.necessary` (kelvinleung).
* `all81`, `all27`, `all3`: `H` at every point of the three lines, with no hypothesis. The Shield
  points of the axis are `Row314Ray40AxisClosed.cert` (ryanflynn, from the witness of
  DreamingOfClouds and the helper receipts of anton); the reduction to them is
  `Row314AxisEquivalence.equivalence`.
-/

namespace CollatzConjecture.Row314Axis81Closed

open ThreeHeightSixGateCertificates (Gate Form value)
open Row314CommonRank (parent Below)
open Row314ResidualBuyerRank (Source rank)
open Row314FundedBasin (Path)
open Row314PrepaidFrontier (old)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314Axis81Shield (B81 miss)
open Row314OffShieldSupports (H B27 B3)

set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

/-! ### Shield on the chart -/

abbrev C (n : ℕ) : ℕ := 280260370 + 2038431744 * n

/-- Either the residues exclude a meeting with `C`, or the form is the one gate on the axis. -/
def Clear (g : Gate) : Prop :=
  g.form.constant % Nat.gcd g.form.slope 2038431744
      ≠ 280260370 % Nat.gcd g.form.slope 2038431744 ∨
    (g.form.constant = 165393231634 ∧ g.form.slope = 110075314176)

instance (g : Gate) : Decidable (Clear g) := by
  unfold Clear
  infer_instance

theorem gate_chart {g : Gate} {t n : ℕ} (ok : Clear g) (e : C n = value g.form t) :
    ∃ s, C n = 165393231634 + 110075314176 * s := by
  have e' : g.form.constant + g.form.slope * t = 280260370 + 2038431744 * n := e.symm
  rcases ok with h | ⟨h1, h2⟩
  · exact (miss h e').elim
  · rw [h1, h2] at e'
    exact ⟨t, e'.symm⟩

set_option maxHeartbeats 50000000 in
theorem book_clear {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Clear g)) = true := by
  cases reg <;> decide +kernel

set_option maxHeartbeats 50000000 in
theorem interior_clear {f : Form} {rs : List Row314FootInterior.Receipt}
    (reg : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => decide (Clear r.gate)) = true := by
  cases reg <;> decide +kernel

set_option maxHeartbeats 4000000 in
theorem direct_chart {c n : ℕ} (hit : Row314RepriceLower.DirectImages c) (e : C n = c) :
    ∃ s, C n = 165393231634 + 110075314176 * s := by
  have line : 280260370 + 2038431744 * n = c := e
  clear e
  cases hit <;> first
    | exact (miss (by decide +kernel) line.symm).elim
    | (refine ⟨(280260370 + 2038431744 * n - 165393231634) / 110075314176, ?_⟩
       show 280260370 + 2038431744 * n = _
       omega)

/-- **Shield on the chart `C`**, for an arbitrary companion-six predicate. -/
theorem shield_chart {R : ℕ → Prop} {n : ℕ} (hit : Row314CarrySixShield.Shield R (C n)) :
    ∃ s, C n = 165393231634 + 110075314176 * s := by
  generalize e : C n = c at hit
  rw [← e]
  cases hit with
  | seed _ src =>
    rcases src with direct | ⟨b, _, edge⟩
    · exact direct_chart direct e
    · obtain ⟨f, gs, reg, g, mem, t, _, hc⟩ := edge
      exact gate_chart (of_decide_eq_true (List.all_eq_true.mp (book_clear reg) g mem))
        (e.trans hc)
  | next _ step =>
    obtain ⟨_, f, rs, reg, r, mem, t, _, hc⟩ := step
    exact gate_chart (of_decide_eq_true (List.all_eq_true.mp (interior_clear reg) r mem))
      (e.trans hc)

/-! ### Sources on the two lines -/

theorem source81 {h v : ℕ} (eq : parent h = B81 v) (src : Source h) :
    ∃ w, v = 22 + 27 * w ∧ parent h = B3 w := by
  have m : v % 27 = 22 := (WalletOuterSource.necessary (u := v) eq src).1
  have ev : v = 22 + 27 * (v / 27) := by omega
  refine ⟨v / 27, ev, ?_⟩
  rw [Row314OffShieldSupports.B3_eq81, ← ev]
  exact eq

theorem source27 {h u : ℕ} (eq : parent h = B27 u) (src : Source h) :
    ∃ w, u = 7 + 9 * w ∧ parent h = B3 w := by
  obtain ⟨w, hw, hp⟩ := source81 (v := 1 + 3 * u)
    (eq.trans (Row314OffShieldSupports.B27_eq u)) src
  exact ⟨w, by omega, hp⟩

/-! ### The three lines without hypotheses -/

/-- The Shield points of the common axis. -/
theorem shield3 (w : ℕ) (sh : Row314TwoFamilyIndependentFootprints.Shield (B3 w)) : H (B3 w) :=
  Row314Ray40AxisClosed.cert w sh

theorem all3 (w : ℕ) : H (B3 w) :=
  Row314AxisEquivalence.equivalence.2.2.mpr shield3 w

theorem all27 (u : ℕ) : H (B27 u) :=
  Row314AxisEquivalence.equivalence.2.1.mpr all3 u

/-- **Every point of the 81-fold line is supported at its original price.** -/
theorem all81 (v : ℕ) : H (B81 v) :=
  Row314AxisEquivalence.equivalence.1.mpr all27 v

/-- The same as original strict paths. -/
theorem path81 (v : ℕ) : Path old (old (B81 v)) (B81 v) (9 * B81 v - 1) :=
  (Row314OffShieldSupports.H_iff_path _).mp (all81 v)

/-- The comparison at every point of the 81-fold line, at the guarded rank. -/
theorem pay81 {P : ℕ → Prop} (inv : Inv P) (v : ℕ) (below : Below rank P (B81 v)) :
    Q P (B81 v) :=
  (Row314CriticalHead.step inv (B81 v)).mp (all81 v P inv) below

end CollatzConjecture.Row314Axis81Closed

#print axioms CollatzConjecture.Row314Axis81Closed.shield_chart
#print axioms CollatzConjecture.Row314Axis81Closed.source81
#print axioms CollatzConjecture.Row314Axis81Closed.source27
#print axioms CollatzConjecture.Row314Axis81Closed.all81
#print axioms CollatzConjecture.Row314Axis81Closed.path81
#print axioms CollatzConjecture.Row314Axis81Closed.pay81
