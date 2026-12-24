import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.WalletLastPivotPurchase
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

/-!
# M331 crossed helper at depth 46 (n-acdbcc7cff)

Formalizes the explicit fee-1 JointInterior crossed helper uniformly on
`s = 4 + 2^46 * u`, proves `Crossed stock h` at every owner index `h` with
`parent h = owner s`, and feeds it into the landed Source-exclusion assembly:
the buyer/terminal on this cylinder is unmarked and admits no `Source`.

Plain significance: one deep cylinder (measure `2^-46` in `s`, four times broader than the depth-48 cylinder of n-8c9d1b9a50) on the s=4
branch only. Neither callback is discharged and Collatz is not proved.
Attribution: anton sole-owner filter, mali M331 line, tcejvan19 owner
price/unshielded terminal, deusalter endpoint lock/catalogue supply, and the
crossed semantic slot of n-6c76730404; helper found in n-acdbcc7cff.
-/

namespace CollatzConjecture.M331CrossedHelperDepth46

open AffineMergeChecker (Aff)
open Row314CommonRank (parent)
open Row314BatchRetainedShield (stock)
open WalletDyadicSourceClassification (owner terminal selected terminal_unshielded)
open RayFortyClass1841 (Mark)
open Row314ResidualBuyerRank (Source)
open Row314TwoFamilyIndependentPointed (Keep)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

/-- Owner affine form in `u`, where `s = 4 + 2^46 * u`. -/
def ownerAff : Aff := ⟨169953946930, 2581953874508978520588288⟩

/-- Helper affine form in `u`, where `s = 4 + 2^46 * u` and
`c(s) = 922100219668242226 + 1459166279268040704 * s`. -/
def helperAff : Aff := ⟨6758765336740405042, 102679698618486581521232959635456⟩

theorem owner_eval (u : ℕ) : ownerAff.eval u = owner (4 + 2^46 * u) := by
  dsimp only [ownerAff, owner, AffineMergeChecker.Aff.eval]
  ring

theorem helper_eval (u : ℕ) :
    helperAff.eval u =
      922100219668242226 + 1459166279268040704 * (4 + 2^46 * u) := by
  dsimp only [helperAff, AffineMergeChecker.Aff.eval]
  ring

/-- Lower owner arm meets upper helper arm after 70 / 100 shortcut steps. -/
theorem lower_contact (u : ℕ) :
    shortcutStep^[70] (owner (4 + 2^46 * u)) =
      shortcutStep^[100] (9 * helperAff.eval u - 1) := by
  rw [← owner_eval u]
  have h := WalletLastPivotPurchase.approach
    (x := ownerAff) (y := helperAff.nine)
    (by decide_cbv : WalletLastPivotPurchase.verified 70 100 ownerAff helperAff.nine = true) u
  rwa [AffineMergeChecker.Aff.eval_nine helperAff (by decide) u] at h

/-- Upper owner arm meets lower helper arm after 70 / 100 shortcut steps. -/
theorem upper_contact (u : ℕ) :
    shortcutStep^[70] (9 * owner (4 + 2^46 * u) - 1) =
      shortcutStep^[100] (helperAff.eval u) := by
  have h := WalletLastPivotPurchase.approach
    (x := ownerAff.nine) (y := helperAff)
    (by decide_cbv : WalletLastPivotPurchase.verified 70 100 ownerAff.nine helperAff = true) u
  rwa [AffineMergeChecker.Aff.eval_nine ownerAff (by decide) u, owner_eval u] at h

/-- The helper is a JointInterior donor uniformly on the cylinder, via
receipt 0 of book `b124416_103090` (gate `874707590962 mod 309237645312`). -/
theorem helper_donor (u : ℕ) : Row314JointInterior.Donors (helperAff.eval u) := by
  refine ⟨Row314JointInterior.b124416_103090,
    Row314JointInterior.PathData.b124416_103090Path,
    Row314JointInterior.b124416_103090[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  change helperAff.eval u % 309237645312 = 874707590962 % 309237645312
  dsimp only [helperAff, AffineMergeChecker.Aff.eval]
  omega

theorem helper_floor (u : ℕ) :
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
      (helperAff.eval u) :=
  Or.inl (Or.inr (Or.inl (helper_donor u)))

/-- Fee-1 stock price of the helper, uniformly on the cylinder. -/
theorem helper_stock (u : ℕ) : stock (helperAff.eval u) = helperAff.eval u := by
  apply WalletLastPivotRank.stock_floor _ _ (helper_floor u)
  · dsimp only [helperAff, AffineMergeChecker.Aff.eval]
    omega
  · unfold Row314OwnThreeFourFive.Raised
    dsimp only [helperAff, AffineMergeChecker.Aff.eval]
    omega

/-- The explicit crossed helper at stock weight, uniformly on `s = 4 mod 2^46`. -/
theorem crossed (u : ℕ) {h : ℕ} (addr : parent h = owner (4 + 2^46 * u)) :
    Row314PaidCrossed.Crossed stock h := by
  refine ⟨helperAff.eval u, by dsimp only [helperAff, AffineMergeChecker.Aff.eval]; omega,
    by dsimp only [helperAff, AffineMergeChecker.Aff.eval]; omega, ?_, ?_, ?_⟩
  · rw [helper_stock u, addr, WalletLastPivotRank.owner_rate]
    dsimp only [helperAff, owner, AffineMergeChecker.Aff.eval]
    omega
  · exact ⟨70, 100, by rw [addr]; exact lower_contact u⟩
  · exact ⟨70, 100, by rw [addr]; exact upper_contact u⟩

/-- Hence the literal `Extra` disjunct holds at the owner on this cylinder. -/
theorem extra (u : ℕ) {h : ℕ} (addr : parent h = owner (4 + 2^46 * u)) :
    Extra h :=
  Or.inr (Or.inr (crossed u addr))

/-- The terminal/buyer on this cylinder is unmarked: any mark would have to
come through the sole owner line (landed `selected` classification), whose
Residual hypothesis contradicts `Extra` from the crossed helper. -/
theorem without_mark (u : ℕ) : ¬Mark Extra (terminal (4 + 2^46 * u)) := by
  rintro ⟨_, h, _, res, five, ⟨z, pick, used, _⟩, _⟩
  obtain ⟨w, hw, head, phys, _⟩ := Row314CompFiveLocate.pick_spec (h / 8)
  obtain rfl : z = w := Option.some.inj (pick.symm.trans hw)
  have keep : Keep (parent h) := by
    rcases res.1 with ⟨even, _⟩ | ⟨_, kp⟩
    · omega
    · exact kp
  have buy : ThreeHeightSixGateCertificates.value z.claim.form z.parameter = parent h := by
    unfold parent; omega
  obtain ⟨t, _, _, ow, term⟩ := selected used (by unfold terminal; omega) head buy keep
  have eq : 4 + 2^46 * u = t := by unfold terminal at term; omega
  exact res.2.2.2.2 (extra u (eq ▸ ow))

/-- Source exclusion on the depth-46 cylinder: no `Source` parent has
physical parent `terminal (4 + 2^46 * u)`. -/
theorem no_source (u : ℕ) {g : ℕ}
    (addr : parent g = terminal (4 + 2^46 * u)) : ¬Source g := by
  intro src
  rcases src.stalled with ⟨_, shield⟩ | ⟨m, _⟩
  · exact terminal_unshielded _ (addr ▸ shield)
  · exact without_mark u (addr ▸ m)

#print axioms lower_contact
#print axioms upper_contact
#print axioms helper_stock
#print axioms crossed
#print axioms extra
#print axioms without_mark
#print axioms no_source

end CollatzConjecture.M331CrossedHelperDepth46
