import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-! # Two-gate bridges are transparent at every budget

A two-gate bridge at a buyer `b` uses helpers `h`, `j` whose lower arms meet `b` and `9b-1` and
whose upper arms meet one common point `m`. Because `Supports` is path-shaped
(`Row314FundedBasin.supports_iff_path`), for every base price `W` and every absolute budget `k`:

* `helper_iff`: `Supports W h k ↔ Path W k b m`, and likewise `Supports W j k ↔ Path W k (9b-1) m`;
* `triangle`: any two of the three comparisons at `b`, `h`, `j` give the third at the same budget;
* `collapse`: once both helpers are self-certified, `b` itself is certified at the budget
  `max (W h) (W j)`, by a path that uses no comparison at `h` or `j`.

At a live buyer of the current `Row314ResidualBuyerRank.rank`, `no_gain` shows that buying both helpers
is the trivial self-pay `Supports previous b (previous b)`. `dark_midpoint` then says the
common contact `m` lies in a component missing the original cash interval. `offRay` instantiates the
contacts for every `t` on the family `B = 82+576*2^23 t` (slope 4831838208), `H = 64B`, `J = 8(9B-1)`, `m = 533+3^22 t`
of n-3a9603e68f.
-/

namespace CollatzConjecture.Row314TwoGateTransparency
open Relation
open Row314CertifiedBudgetRank (Supports)
open Row314FundedBasin (Path)
open Row314SmallerTransfers (Meets)
open Row314ResidualBuyerRank (Live rank)
open Row314ExternalBudget (previous)
open Row314ExternalFrontier (intervalCost)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- Lower arms meet the buyer arms; upper arms meet a common point `m`. -/
structure Contacts (b h j m : ℕ) : Prop where
  lowH : Meets h b
  upH : Meets (9*h-1) m
  lowJ : Meets j (9*b-1)
  upJ : Meets (9*j-1) m

private theorem tr {W : ℕ → ℕ} {k x y z : ℕ} (p : Path W k x y) (q : Path W k y z) :
    Path W k x z := EqvGen.trans _ _ _ p q

private theorem sy {W : ℕ → ℕ} {k x y : ℕ} (p : Path W k x y) : Path W k y x :=
  EqvGen.symm _ _ p

theorem helper_iff {W : ℕ → ℕ} {k a x m : ℕ} (low : Meets x a) (up : Meets (9*x-1) m) :
    Supports W x k ↔ Path W k a m := by
  rw [Row314FundedBasin.supports_iff_path]
  have l : Path W k x a := Row314FundedBasin.of_meets low
  have u : Path W k (9*x-1) m := Row314FundedBasin.of_meets up
  exact ⟨fun p => tr (sy l) (tr p u),fun p => tr l (tr p (sy u))⟩

theorem triangle {W : ℕ → ℕ} {k b h j m : ℕ} (c : Contacts b h j m) :
    (Supports W h k → Supports W j k → Supports W b k) ∧
    (Supports W b k → Supports W j k → Supports W h k) ∧
    (Supports W b k → Supports W h k → Supports W j k) := by
  have eh := helper_iff (W:=W) (k:=k) c.lowH c.upH
  have ej := helper_iff (W:=W) (k:=k) c.lowJ c.upJ
  have eb := Row314FundedBasin.supports_iff_path W b k
  refine ⟨fun sh sj => ?_,fun sb sj => ?_,fun sb sh => ?_⟩
  · exact eb.mpr (tr (eh.mp sh) (sy (ej.mp sj)))
  · exact eh.mpr (tr (eb.mp sb) (ej.mp sj))
  · exact ej.mpr (tr (sy (eb.mp sb)) (eh.mp sh))

/-- Self-certified helpers certify the buyer at the larger helper price. -/
theorem collapse {W : ℕ → ℕ} {b h j m : ℕ} (c : Contacts b h j m)
    (sh : Supports W h (W h)) (sj : Supports W j (W j)) : Supports W b (max (W h) (W j)) :=
  (triangle c).1 (Row314CertifiedBudgetRank.mono sh (le_max_left ..))
    (Row314CertifiedBudgetRank.mono sj (le_max_right ..))

/-- A helper bought by a live buyer under the current rank is supported at the buyer's original budget. -/
theorem bought {b x : ℕ} (live : Live b) (xp : 0<x) (xu : x%9=1) (fee : rank x<rank b) :
    Supports previous x (previous b) := by
  rcases (Row314BudgetRankFusion.edge (W:=previous) (M:=fun c => ¬Live c) (not_not_intro live)).mp fee
    with cheap | ⟨_,cert⟩
  · exact fun P _ below => below x xp xu cheap
  · exact cert

theorem no_gain {b h j m : ℕ} (live : Live b) (c : Contacts b h j m)
    (hp : 0<h) (hu : h%9=1) (jp : 0<j) (ju : j%9=1)
    (fh : rank h<rank b) (fj : rank j<rank b) : Supports previous b (previous b) :=
  (triangle c).1 (bought live hp hu fh) (bought live jp ju fj)

/-- Self-pay at the original budget already discharges the live buyer, with no helper. -/
theorem self_pays {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (live : Live b)
    (sup : Supports previous b (previous b)) (below : Below rank P b) : Q P b :=
  sup P inv (fun y yp yu lt => below y yp yu
    ((Row314BudgetRankFusion.edge (W:=previous) (M:=fun c => ¬Live c) (not_not_intro live)).mpr (.inl lt)))

/-- If both helpers are bought, the common contact lies in a component that misses the
    original cash interval `[1, previous b / intervalCost]`. -/
theorem dark_midpoint {b h j m : ℕ} (live : Live b) (c : Contacts b h j m)
    (hp : 0<h) (hu : h%9=1) (jp : 0<j) (ju : j%9=1)
    (fh : rank h<rank b) (fj : rank j<rank b) :
    ∀ a, 0<a → a≤previous b/intervalCost → ¬Path previous (previous b) m a := by
  have bm := (helper_iff c.lowH c.upH).mp (bought live hp hu fh)
  have bu := (Row314FundedBasin.supports_iff_path _ _ _).mp (no_gain live c hp hu jp ju fh fj)
  have gap : (∀ a, 0<a → a≤previous b/intervalCost → ¬Path previous (previous b) b a) ∨
      (∀ a, 0<a → a≤previous b/intervalCost → ¬Path previous (previous b) (9*b-1) a) :=
    (Row314ResidualBuyerRank.live_facts live).2.1
  intro a ap le ma
  rcases gap with lo | hi
  · exact lo a ap le (tr bm ma)
  · exact hi a ap le (tr (sy bu) (tr bm ma))

/-! ## The explicit off-ray family of n-3a9603e68f -/

private theorem val (f : Form) (t : ℕ) : value f t = f.constant+f.slope*t := rfl

def buyer : Form := ⟨82,4831838208⟩
def helperH : Form := ⟨5248,309237645312⟩
def helperJ : Form := ⟨5896,347892350976⟩
def contact : Form := ⟨533,31381059609⟩

private theorem lowH_form : endpoint helperH 6 = buyer := by decide +kernel
private theorem lowJ_form : endpoint helperJ 3 = upper buyer := by decide +kernel
private theorem upH_form : endpoint (upper helperH) 35 = contact := by decide +kernel
private theorem upJ_form : endpoint (upper helperJ) 32 = contact := by decide +kernel

theorem offRay (t : ℕ) :
    Contacts (value buyer t) (value helperH t) (value helperJ t) (value contact t) := by
  have uB := upper_value buyer t (by decide)
  have uH := upper_value helperH t (by decide)
  have uJ := upper_value helperJ t (by decide)
  refine ⟨⟨6,0,?_⟩,⟨35,0,?_⟩,⟨3,0,?_⟩,⟨32,0,?_⟩⟩
  · rw [endpoint_value helperH 6 t (by decide), lowH_form]; rfl
  · rw [← uH, endpoint_value (upper helperH) 35 t (by decide), upH_form]; rfl
  · rw [← uB, endpoint_value helperJ 3 t (by decide), lowJ_form]; rfl
  · rw [← uJ, endpoint_value (upper helperJ) 32 t (by decide), upJ_form]; rfl

theorem offRay_values (t : ℕ) :
    value helperH t = 64*value buyer t ∧ value helperJ t = 8*(9*value buyer t-1) ∧
      0<value helperH t ∧ value helperH t%9=1 ∧ 0<value helperJ t ∧ value helperJ t%9=1 := by
  simp only [val, buyer, helperH, helperJ]
  omega

/-- On the whole family: buying both helpers at a live buyer is exactly self-pay of the buyer. -/
theorem offRay_no_gain {t : ℕ} (live : Live (value buyer t))
    (fh : rank (value helperH t)<rank (value buyer t)) (fj : rank (value helperJ t)<rank (value buyer t)) :
    Supports previous (value buyer t) (previous (value buyer t)) := by
  obtain ⟨_,_,hp,hu,jp,ju⟩ := offRay_values t
  exact no_gain live (offRay t) hp hu jp ju fh fj

#print axioms triangle
#print axioms collapse
#print axioms no_gain
#print axioms self_pays
#print axioms dark_midpoint
#print axioms offRay
#print axioms offRay_no_gain
end CollatzConjecture.Row314TwoGateTransparency
