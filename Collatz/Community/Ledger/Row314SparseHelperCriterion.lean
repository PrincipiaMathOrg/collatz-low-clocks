import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.Row314SparseHelperCriterion
open AffineHelperChain (Hop Chain)
open ThreeHeightSixGateCertificates (Form value)
open Function

set_option maxHeartbeats 40000000
set_option maxRecDepth 60000

private def route : Chain :=
  ⟨⟨10, 288⟩, 5, [⟨⟨21844, 589824⟩, false, 16, 16⟩,
    ⟨⟨31849012, 859963392⟩, false, 17, 17⟩,
    ⟨⟨15478619860, 417942208512⟩, false, 18, 18⟩,
    ⟨⟨11608964884, 313456656384⟩, true, 16, 16⟩,
    ⟨⟨8706723787, 235092492288⟩, false, 14, 14⟩,
    ⟨⟨92871720370, 2507653251072⟩, false, 19, 19⟩,
    ⟨⟨23217930100, 626913312768⟩, true, 17, 17⟩,
    ⟨⟨46435860244, 1253826625536⟩, true, 18, 18⟩,
    ⟨⟨1719846676, 46438023168⟩, true, 18, 18⟩,
    ⟨⟨429962068, 11609505792⟩, false, 16, 16⟩,
    ⟨⟨95547124, 2579890176⟩, true, 17, 17⟩,
    ⟨⟨5804488468, 156728328192⟩, false, 15, 15⟩,
    ⟨⟨127396180, 3439853568⟩, true, 19, 19⟩,
    ⟨⟨1179595, 31850496⟩, true, 17, 17⟩,
    ⟨⟨663508, 17915904⟩, false, 13, 13⟩,
    ⟨⟨573271156, 15479341056⟩, false, 18, 18⟩,
    ⟨⟨92869927444, 2507653251072⟩, true, 19, 19⟩,
    ⟨⟨26872084, 725594112⟩, true, 12, 12⟩,
    ⟨⟨524251, 14155776⟩, false, 19, 19⟩,
    ⟨⟨1572724, 42467328⟩, false, 19, 19⟩,
    ⟨⟨98290, 2654208⟩, false, 15, 15⟩,
    ⟨⟨573228820, 15479341056⟩, false, 18, 18⟩,
    ⟨⟨15477178132, 417942208512⟩, false, 18, 18⟩,
    ⟨⟨7738589044, 208971104256⟩, false, 17, 17⟩,
    ⟨⟨30954356146, 835884417024⟩, true, 19, 19⟩,
    ⟨⟨2901970891, 78364164096⟩, true, 14, 14⟩,
    ⟨⟨3869294356, 104485552128⟩, false, 16, 16⟩,
    ⟨⟨5159059156, 139314069504⟩, true, 18, 18⟩,
    ⟨⟨10615348, 286654464⟩, true, 17, 17⟩,
    ⟨⟨24571, 663552⟩, false, 13, 13⟩,
    ⟨⟨8956180, 241864704⟩, false, 12, 12⟩,
    ⟨⟨30952563220, 835884417024⟩, false, 19, 19⟩,
    ⟨⟨191065204, 5159780352⟩, true, 18, 18⟩,
    ⟨⟨221140, 5971968⟩, true, 13, 13⟩,
    ⟨⟨589771, 15925248⟩, false, 16, 16⟩,
    ⟨⟨524242, 14155776⟩, true, 19, 19⟩,
    ⟨⟨663499, 17915904⟩, true, 13, 13⟩,
    ⟨⟨10900, 294912⟩, false, 15, 15⟩,
    ⟨⟨1567828, 42467328⟩, false, 19, 19⟩,
    ⟨⟨95245579, 2579890176⟩, true, 17, 17⟩,
    ⟨⟨6696955, 181398528⟩, true, 10, 10⟩,
    ⟨⟨7055227, 191102976⟩, false, 18, 18⟩,
    ⟨⟨63497044, 1719926784⟩, true, 18, 18⟩,
    ⟨⟨195796, 5308416⟩, false, 16, 16⟩,
    ⟨⟨26763211, 725594112⟩, false, 12, 12⟩,
    ⟨⟨1566388, 42467328⟩, true, 19, 19⟩,
    ⟨⟨174043, 4718592⟩, false, 19, 19⟩,
    ⟨⟨82, 2304⟩, false, 8, 8⟩,
    ⟨⟨2269396, 63700992⟩, false, 18, 18⟩,
    ⟨⟨10212283, 286654464⟩, false, 17, 17⟩,
    ⟨⟨620396308, 17414258688⟩, false, 15, 15⟩,
    ⟨⟨122547412, 3439853568⟩, true, 19, 19⟩,
    ⟨⟨957268, 26873856⟩, false, 12, 12⟩,
    ⟨⟨551386324, 15479341056⟩, false, 18, 18⟩,
    ⟨⟨551386315, 15479341056⟩, false, 18, 18⟩,
    ⟨⟨22974427, 644972544⟩, false, 15, 15⟩,
    ⟨⟨137846548, 3869835264⟩, true, 16, 16⟩,
    ⟨⟨106363, 2985984⟩, true, 12, 12⟩,
    ⟨⟨756370, 21233664⟩, true, 18, 18⟩,
    ⟨⟨425458, 11943936⟩, false, 14, 14⟩,
    ⟨⟨94546, 2654208⟩, true, 15, 15⟩,
    ⟨⟨84043, 2359296⟩, true, 18, 18⟩,
    ⟨⟨164692, 4718592⟩, false, 19, 19⟩,
    ⟨⟨45022996, 1289945088⟩, false, 16, 16⟩,
    ⟨⟨22511476, 644972544⟩, false, 15, 15⟩,
    ⟨⟨90045874, 2579890176⟩, true, 17, 17⟩,
    ⟨⟨8441803, 241864704⟩, true, 12, 12⟩,
    ⟨⟨11255572, 322486272⟩, false, 14, 14⟩,
    ⟨⟨2223316, 63700992⟩, true, 18, 18⟩,
    ⟨⟨5131, 147456⟩, false, 14, 14⟩,
    ⟨⟨246331, 7077888⟩, false, 18, 18⟩,
    ⟨⟨738964, 21233664⟩, false, 18, 18⟩,
    ⟨⟨454533067, 13060694016⟩, false, 13, 13⟩,
    ⟨⟨359137234, 10319560704⟩, false, 19, 19⟩,
    ⟨⟨404029387, 11609505792⟩, true, 16, 16⟩,
    ⟨⟨11223028, 322486272⟩, false, 14, 14⟩,
    ⟨⟨50503627, 1451188224⟩, true, 13, 13⟩,
    ⟨⟨415666, 11943936⟩, true, 14, 14⟩,
    ⟨⟨491860, 14155776⟩, false, 19, 19⟩,
    ⟨⟨59761099, 1719926784⟩, true, 18, 18⟩,
    ⟨⟨59761108, 1719926784⟩, true, 18, 18⟩,
    ⟨⟨829972, 23887872⟩, false, 15, 15⟩,
    ⟨⟨245899, 7077888⟩, true, 18, 18⟩,
    ⟨⟨553204, 15925248⟩, false, 16, 16⟩,
    ⟨⟨2489419, 71663616⟩, true, 15, 15⟩,
    ⟨⟨829810, 23887872⟩, false, 15, 15⟩,
    ⟨⟨40978, 1179648⟩, true, 17, 17⟩,
    ⟨⟨1245115, 35831808⟩, false, 14, 14⟩,
    ⟨⟨14941387, 429981696⟩, true, 16, 16⟩,
    ⟨⟨3320308, 95551488⟩, true, 17, 17⟩,
    ⟨⟨201709396, 5804752896⟩, false, 15, 15⟩,
    ⟨⟨29046152980, 835884417024⟩, true, 19, 19⟩,
    ⟨⟨4427092, 127401984⟩, true, 19, 19⟩], 5⟩

private theorem checked : route.Valid := by decide +kernel

/-- The 92 progressions after absorbing 94546 + 2654208j into 82 + 2304j. -/
def progressions : List Form :=
  (route.hops.filter fun h => h.form.constant != 94546).map Hop.form

theorem count : progressions.length = 92 := by decide +kernel

def Selected (d : ℕ) : Prop :=
  0 < d ∧ (progressions.any fun f => d % f.slope == f.constant) = true

/-- Removing any prescribed number of equal-clock ordinary mergers is sound. -/
def Residual (clock d : ℕ) : Prop :=
  Selected d ∧ shortcutStep^[clock] d ≠ shortcutStep^[clock] (9*d-1)

private theorem included (h : Hop) (hh : h ∈ route.hops) (t : ℕ) :
    Selected (value h.form t) := by
  have table : (route.hops.all fun k => decide (0 < k.form.constant ∧
      k.form.constant < k.form.slope ∧ (k.form.constant = 94546 → k.form.slope = 2654208))) = true := by
    decide +kernel
  obtain ⟨pos, sm, geom⟩ := of_decide_eq_true (List.all_eq_true.mp table h hh)
  constructor
  · unfold value
    omega
  apply List.any_eq_true.mpr
  by_cases hc : h.form.constant = 94546
  · refine ⟨⟨82,2304⟩, by decide +kernel, ?_⟩
    change (h.form.constant + h.form.slope * t) % 2304 == 82
    simp only [geom hc, hc, beq_iff_eq]
    omega
  · refine ⟨h.form, List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, by simpa using hc⟩, rfl⟩, ?_⟩
    change ((h.form.constant + h.form.slope * t) % h.form.slope == h.form.constant) = true
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm]

private theorem low0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {clock : ℕ}
    (agree : ∀ d, Residual clock d → (P d ↔ P (9*d-1))) (t : ℕ) :
    P (10+288*t) ↔ P (9*(10+288*t)-1) := by
  apply AffineHelperChain.Chain.sound inv checked t
  intro h hh
  let d := value h.form t
  by_cases meet : shortcutStep^[clock] d = shortcutStep^[clock] (9*d-1)
  · have l := OneFamilyChainEndToEnd.label_iterate inv clock d
    have r := OneFamilyChainEndToEnd.label_iterate inv clock (9*d-1)
    rw [meet] at l
    exact l.trans r.symm
  · exact agree d ⟨included h hh t, meet⟩

theorem invariant_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (clock : ℕ) :
    (∀ n, 0 < n → (P n ↔ P 1)) ↔ ∀ d, Residual clock d → (P d ↔ P (9*d-1)) := by
  constructor
  · intro full d hd
    have pos := hd.1.1
    exact (full d pos).trans (full (9*d-1) (by omega)).symm
  · intro agree
    exact EvenCoverCert.invariant_of_low0 inv (low0 inv agree)

theorem collatz_iff (clock : ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ d, Residual clock d → (ReachesOne d ↔ ReachesOne (9*d-1)) := by
  constructor
  · intro full d hd
    have pos := hd.1.1
    exact ⟨fun _ => full _ (by omega), fun _ => full d pos⟩
  · intro agree
    exact EvenCoverCert.collatz_iff_low0.mpr
      (low0 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant agree)

#print axioms invariant_iff
#print axioms collatz_iff
end CollatzConjecture.Row314SparseHelperCriterion
