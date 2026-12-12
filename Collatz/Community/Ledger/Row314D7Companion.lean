import Collatz.Community.Ledger.Row314D7Unified
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.TwoHelperLedgerCuts

/-!
At all row-22 parameters whose first helper is on
@ryansandford's full row-7 chart, pay this helper at the outer caller.
The second leg is paid outright on w = 3 + 4z. The prices adapt the
checked `Row314D22NoFloor` proof.
-/
namespace CollatzConjecture.Row314D7H2NoFloor

open RebookedCrossedCuts (separated excludes)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open ThreeHeightSixGateCertificates (Gate)

set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

def caller (z : ℕ) := 819902386443826 + 1266637395197952 * z

private abbrev miss := separated 819902386443826 1266637395197952

private theorem joint_tests {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all (fun g => decide (miss g.form.constant g.form.slope)) = true := by
  cases book <;> decide +kernel

private theorem interior_tests {rs : List Row314FootInterior.Receipt}
    (book : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (miss r.gate.form.constant r.gate.form.slope)) = true := by
  cases book <;> decide +kernel

theorem no_low (z : ℕ) : ¬LowDonors (caller z) := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with joint | interior
  · obtain ⟨gs, book, g, mem, eq⟩ := joint
    exact excludes (of_decide_eq_true (List.all_eq_true.mp (joint_tests book) g mem)) z eq
  · obtain ⟨rs, book, r, mem, eq⟩ := interior
    exact excludes (of_decide_eq_true (List.all_eq_true.mp (interior_tests book) r mem)) z eq

/-- The actual buyer misses the two Floor images and the unit donor gates. -/
theorem no_floor (z : ℕ) : ¬Floor LowDonors (caller z) := by
  rintro (low | ⟨t, eq, _⟩ | ⟨t, eq, _⟩)
  · exact no_low z low
  · apply TwoHelperLedgerCuts.different (a := 819902386443826) (s := 1266637395197952)
        (b := 82 + 288 * 127) (m := 288 * 288) (by decide) z t
    change 819902386443826 + 1266637395197952 * z = 82 + 288 * (127 + 288 * t) at eq
    omega
  · apply TwoHelperLedgerCuts.different (a := 819902386443826) (s := 1266637395197952)
        (b := 82 + 288 * 1007) (m := 288 * 1728) (by decide) z t
    change 819902386443826 + 1266637395197952 * z = 82 + 288 * (1007 + 1728 * t) at eq
    omega

#print axioms no_floor
end CollatzConjecture.Row314D7H2NoFloor


namespace CollatzConjecture.Row314D7Companion

open Row314TariffBottom (Goal parent Tight)
open Row314D7Unified (V U Bought)
open Row314D7Kernel (Safe Splus)
open Row314ShieldFloor (Kept')
open TwoHelperBook (B D E)
open Row314D7H2NoFloor (caller)
open Row314D7Cost (Path)

/-- The entire parameter locus where the row 22 first leg matches
the inlined row 7 chart. -/
def outer (w : ℕ) := 339374 + 524288*w
def source (w : ℕ) := 2846883286263 + 4398046511104*w
def inner (w : ℕ) := 38222 + 59049*w
theorem exact_child (t u : ℕ) :
    31767058 + 34012224*t = 238775698 + 301989888*u ↔
      ∃ w : ℕ, t=339374+524288*w ∧ u=38222+59049*w := by
  constructor
  · intro eq
    let k : Int := 335257 * ((u : Int) - 38222) - 37759 * ((t : Int) - 339374)
    have cert : (t : Int) = 339374 + 524288 * k := by unfold k; omega
    have other : (u : Int) = 38222 + 59049 * k := by unfold k; omega
    clear eq
    clear_value k
    have pos : 0 ≤ k := by omega
    have ret : (k.toNat : Int) = k := Int.toNat_of_nonneg pos
    exact ⟨k.toNat,by omega,by omega⟩
  · rintro ⟨w,rfl,rfl⟩
    omega

theorem nested_iff (t u : ℕ) :
    D 22 t = Row314D7Full.b u ↔ ∃ w, t=outer w ∧ u=inner w := exact_child t u

theorem source_eq (w : ℕ) : parent (source w) = B 22 (outer w) := by
  change 82+288*source w=2256442930+2415919104*outer w
  unfold source outer
  omega

theorem full_budget (w : ℕ) : Row314D7Book.Budget (source w) := by
  have eq : parent (source w) = caller w := by unfold caller parent source; omega
  apply Or.inr
  rw [eq]
  exact Row314D7H2NoFloor.no_floor w

/-- The same first child at every matching row 22 parameter.
Only the second comparison is left to fund at the original caller. -/
theorem first_order (L w : ℕ) (tight : Tight Splus Kept' (source w)) :
    U L (D 22 (outer w)) < U L (parent (source w)) := by
  obtain ⟨⟨one,small,_⟩,_⟩ := Row314D7Book.book_bounds 22 (outer w)
  rw [←source_eq] at small
  apply Row314D7Unified.derived_order tight (by unfold source; omega)
    (full_budget w) one small
  rw [(nested_iff _ (inner w)).mpr ⟨w,rfl,rfl⟩]
  exact .full _

theorem pair_iff (L w : ℕ) (tight : Tight Splus Kept' (source w)) :
    max (U L (D 22 (outer w))) (U L (E 22 (outer w))) < U L (parent (source w)) ↔
      Path (V L) (V L (parent (source w))) (E 22 (outer w)) (9*E 22 (outer w)-1) := by
  obtain ⟨_,one,small,_⟩ := Row314D7Book.book_bounds 22 (outer w)
  rw [←source_eq] at small
  rw [max_lt_iff, and_iff_right (first_order L w tight)]
  exact Row314D7Unified.one_order_iff tight (by unfold source; omega)
    (full_budget w) one small

theorem buy_with_second (L w : ℕ) (tight : Tight Splus Kept' (source w))
    (second : Path (V L) (V L (parent (source w)))
      (E 22 (outer w)) (9 * E 22 (outer w) - 1)) :
    Bought L (source w) :=
  ⟨22,outer w,source_eq w,(pair_iff L w tight).mpr second⟩

theorem pay_with_second {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L w : ℕ)
    (second : Path (V L) (V L (parent (source w)))
      (E 22 (outer w)) (9 * E 22 (outer w) - 1)) :
    Goal (U L) P (source w) := by
  have five : source w%8=7 := by unfold source; omega
  by_cases kept : Kept' (parent (source w))
  · exact Row314D7Unified.buy inv (buy_with_second L w (Or.inr ⟨five,kept⟩) second)
  have live : ThreeRow224Price.Live (parent (source w)) := by
    have eq : parent (source w) = 2098+2304*(source w/8) := by unfold parent; omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  exact (Row314D7Unified.purchases (L:=L) inv).five _ five
    (by unfold source; omega) kept live

#print axioms nested_iff
#print axioms first_order
#print axioms pay_with_second
end CollatzConjecture.Row314D7Companion

namespace CollatzConjecture.Row314D7Companion

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314D7H2NoFloor (caller)
open Row314D7Unified (V U Bought Remaining)
open Row314D7Kernel (Safe Splus)
open Row314TariffBottom (Goal parent Tight)
open Row314ShieldFloor (Kept')
open TwoHelperBook (B D E)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096

def parameter (z : ℕ) := 1912238 + 2097152*z
def index (z : ℕ) := 16041022819575 + 17592186044416*z
def child (z : ℕ) := 215369 + 236196*z

theorem caller_eq (z : ℕ) : parent (index z) = B 22 (parameter z) := by
  change 82+288*index z = 2256442930+2415919104*parameter z
  unfold index parameter
  omega

theorem price_source (z : ℕ) : parent (index z) = caller (3+4*z) := by
  unfold parent index caller
  omega

theorem nested (z : ℕ) : D 22 (parameter z) = Row314D7Full.b (child z) := by
  change 31767058+34012224*parameter z = 238775698+301989888*child z
  unfold parameter child
  omega

theorem phase (z : ℕ) : index z%8=7 ∧ index z%32768=3319 := by
  unfold index
  omega

theorem not_old (z : ℕ) : ¬Row314D22AtCaller.Cut (index z) := by
  rintro ⟨u,eq⟩
  unfold index Row314D22AtCaller.index at eq
  omega

private def freeForm : Form := ⟨2466683219982034,2705210921189376⟩

theorem e_meets (z : ℕ) :
    Row314SmallerTransfers.Meets (E 22 (parameter z)) (9*E 22 (parameter z)-1) := by
  have eq : E 22 (parameter z) = value freeForm z := by
    change 1204795090+1289945088*parameter z = 2466683219982034+2705210921189376*z
    unfold parameter
    omega
  rw [eq]
  refine ⟨37,37,?_⟩
  rw [← upper_value freeForm z (by decide)]
  rw [endpoint_value freeForm 37 z (by decide +kernel),
    endpoint_value (upper freeForm) 37 z (by decide +kernel)]
  rw [show endpoint freeForm 37 = endpoint (upper freeForm) 37 by decide +kernel]

theorem cascade (A : ℕ → Prop) (z : ℕ) : Row314D7Cascade.Cut A (index z) := by
  have rich : Row314D7Book.Budget (index z) := by
    apply Or.inr
    rw [price_source]
    exact Row314D7H2NoFloor.no_floor (3+4*z)
  refine ⟨rich,22,parameter z,caller_eq z,?_,.merge (e_meets z)⟩
  rw [nested]
  exact .full (child z)

theorem bought (L z : ℕ) (kept : Kept' (parent (index z))) : Bought L (index z) :=
  Row314D7Unified.cascade_bought (Or.inr ⟨(phase z).1,kept⟩)
    (by rw [(phase z).2]; decide) L (cascade Safe z)

theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (U L) P (index z) := by
  by_cases kept : Kept' (parent (index z))
  · exact Row314D7Unified.buy inv (bought L z kept)
  obtain ⟨five,rem⟩ := phase z
  have live : ThreeRow224Price.Live (parent (index z)) := by
    have eq : parent (index z) = 2098+2304*(index z/8) := by unfold parent; omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  exact (Row314D7Unified.purchases (L:=L) inv).five _ five (by omega) kept live

theorem removed (L z : ℕ) : ¬Remaining L (index z) :=
  fun hit => Row314D7Unified.no_cascade hit (cascade Safe z)

#print axioms goal
#print axioms removed
#print axioms cascade
end CollatzConjecture.Row314D7Companion

namespace CollatzConjecture.Row314D7Companion

open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Checked)
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

theorem ordinary (z : ℕ) : ¬Row314OwnThreeFourFive.Raised (parent (index z)) := by
  unfold Row314OwnThreeFourFive.Raised parent index
  omega

theorem not_six (z : ℕ) : ¬Row314CompSixCuts.Six (index z) := by
  rintro ⟨u, eq|eq|eq|eq|eq|eq⟩ <;> unfold index at eq <;> omega

theorem not_checked (z : ℕ) : ¬Checked (index z) := by
  have odd : index z % 2 = 1 := by unfold index; omega
  rintro (cheap|splice|interior|⟨v,eq,direct|virtual⟩)
  · have := cheap_even cheap
    omega
  · have := splice_even splice
    omega
  · have := interior_even interior
    omega
  · unfold index at eq
    rcases direct with first|second
    · cases first <;> omega
    · cases second <;> omega
  · unfold index at eq
    cases virtual <;> omega

theorem explicit_of_kept (z : ℕ) (kept : Row314ShieldFloor.Kept' (parent (index z))) :
    Row314ShieldFloor.Explicit' (index z) :=
  ⟨Or.inr ⟨(phase z).1,kept⟩,by rw [(phase z).2]; decide,not_six z,not_checked z⟩

end CollatzConjecture.Row314D7Companion
