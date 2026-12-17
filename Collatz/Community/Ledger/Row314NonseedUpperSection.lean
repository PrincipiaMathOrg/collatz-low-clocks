import Collatz.Community.Ledger.Row314DyadicAnchor
import Collatz.Community.Ledger.Row314MinusSpan
import Collatz.Community.Ledger.Row314UndiscountedQuarterFamilies

namespace CollatzConjecture.Row314NonseedUpperSection
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (Pool Ticket cheap)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

def buyer (k : ℕ) := 19168884946+220150628352*k
def frontier (k : ℕ) := 101200058+1162261467*k

theorem shield (k : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (buyer k) := by
  let t := 2851+32768*k
  let b := 5086988434+4831838208*(6+81*k)
  have seed : Row314TwoFamilyIndependentFootprints.Shield b :=
    Row314CarrySixShield.direct (.ray4 (6+81*k))
  apply Row314CarrySixShield.Shield.next seed
  refine ⟨by unfold buyer; omega, ⟨_,_,.p41472_6834, Row314JointInterior.b41472_6834[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),t,?_,?_⟩⟩
  · change 5086988434+4831838208*(6+81*k) = 25856146+11943936*(2851+32768*k)
    omega
  · change 19168884946+220150628352*k = 14544082+6718464*(2851+32768*k)
    omega

/-- The actual retained Shield price across the whole family. -/
theorem wallet (k : ℕ) : old (buyer k) = L*buyer k := by
  apply Row314CriticalOriginal.at_shield (by unfold buyer; omega) (shield k)
  rintro ⟨_,h,_,_,_,terminal,_⟩
  have address : buyer k = 143522002+169869312*(112+1296*k) := by unfold buyer; omega
  exact Row314UndiscountedQuarterFamilies.no_terminal h (112+1296*k) (address ▸ terminal)

private def bform : Form := ⟨19168884946,220150628352⟩
private def first : Form := ⟨744445655610418,8549802417586176⟩
private def second : Form := ⟨882305962204978,10133099161583616⟩
private def terminal : Form := ⟨303600176,3486784401⟩
private def lowerForm : Form := ⟨101200058,1162261467⟩

private theorem first_ticket (k : ℕ) : Ticket (value first k) := by
  change Ticket (744445655610418+8549802417586176*k)
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_6834, .b41472_6834Path,
    Row314JointInterior.b41472_6834[11]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (744445655610418+8549802417586176*k)%260919263232 = 564836135986%260919263232
  omega

private theorem second_ticket (k : ℕ) : Ticket (value second k) := by
  change Ticket (882305962204978+10133099161583616*k)
  refine ⟨by omega, by unfold Row314OwnThreeFourFive.Raised; omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_6834, .b41472_6834Path,
    Row314JointInterior.b41472_6834[15]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change (882305962204978+10133099161583616*k)%309237645312 = 669435420466%309237645312
  omega

private theorem upper_id (f : Form) (k : ℕ) (p : 0 < f.constant) :
    value (upper f) k = 9*value f k-1 := by
  cases f with
  | mk a s =>
    change 0 < a at p
    change 9*a-1+(9*s)*k=9*(a+s*k)-1
    rw [Nat.mul_add,Nat.mul_assoc]
    omega

private theorem one_size (k : ℕ) : value first k < 2^30*buyer k := by
  change 744445655610418+8549802417586176*k < 1073741824*(19168884946+220150628352*k)
  omega

private theorem two_size (k : ℕ) : value second k < 2^30*buyer k := by
  change 882305962204978+10133099161583616*k < 1073741824*(19168884946+220150628352*k)
  omega

private theorem form_end (k : ℕ) : value terminal k = 3*frontier k+2 := by
  change 303600176+3486784401*k=3*(101200058+1162261467*k)+2
  omega

theorem lower_section {P : ℕ → Prop} (inv : Inv P) (k : ℕ) : P (buyer k) ↔ P (frontier k) :=
  Row314DyadicAnchor.contact inv bform lowerForm 25 0 k (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Both earlier helpers are bought from the original Below for the current buyer. -/
theorem upper_section {P : ℕ → Prop} (inv : Inv P) (k : ℕ)
    (below : Below old P (buyer k)) : P (9*buyer k-1) ↔ P (3*frontier k+2) := by
  have funds : Pool P (L*buyer k) := by
    rw [← wallet k]
    exact below
  have firstQ := cheap funds (first_ticket k) (one_size k) le_rfl
  have secondQ := cheap funds (second_ticket k) (two_size k) le_rfl
  change P (value first k) ↔ P (9*value first k-1) at firstQ
  change P (value second k) ↔ P (9*value second k-1) at secondQ
  rw [← upper_id first k (by decide +kernel)] at firstQ
  rw [← upper_id second k (by decide +kernel)] at secondQ
  have e1 := Row314DyadicAnchor.contact inv (upper bform) (upper first) 25 45 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := Row314DyadicAnchor.contact inv first (upper second) 45 50 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := Row314DyadicAnchor.contact inv second terminal 50 0 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [upper_id bform k (by decide +kernel)] at e1
  rw [form_end] at e3
  exact (((e1.trans firstQ.symm).trans e2).trans secondQ.symm).trans e3

theorem original_iff {P : ℕ → Prop} (inv : Inv P) (k : ℕ) (below : Below old P (buyer k)) :
    Q P (buyer k) ↔ (P (frontier k) ↔ P (3*frontier k+2)) := by
  have lo := lower_section inv k
  have hi := upper_section inv k below
  exact ⟨fun q => (lo.symm.trans q).trans hi,fun q => (lo.trans q).trans hi.symm⟩

/-- A full binary subcell of residue 1121 in the original family. -/
def address (t : ℕ) := 1097911232751217761 + 2^61*t

theorem purchase1121 {P : ℕ → Prop} (inv : Inv P) (t : ℕ)
    (below : Below old P (buyer (address t))) : Q P (buyer (address t)) := by
  apply (original_iff inv (address t) below).2
  have funds : Pool P (L*buyer (address t)) := by
    rw [← wallet (address t)]
    exact below
  let w := 553402775 + 1162261467*t
  have pay : 36864*(2^(36+10)*w) ≤ buyer (address t) := by
    unfold w buyer address
    omega
  have move := Row314MinusSpan.slide inv funds (w := w) (j := 36)
    (by unfold w; omega) le_rfl (Nat.mul_le_mul_left L pay)
  -- X + 1355 = 2^61 w. Its two signed centres reach -1 at clocks 23 and 50.
  let x : Form := ⟨2^61*553402775-1355, 2^61*1162261467⟩
  let y : Form := ⟨3*x.constant+2, 3*x.slope⟩
  let target (j : ℕ) : Form := ⟨2^j*553402775-1, 2^j*1162261467⟩
  have lo := Row314DyadicAnchor.contact inv x (target 46) 23 8 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hi := Row314DyadicAnchor.contact inv y (target 36) 50 25 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have l : value x t = frontier (address t) := by dsimp only [value, x, frontier, address]; omega
  have u : value y t = 3*frontier (address t)+2 := by dsimp only [value, y, x, frontier, address]; omega
  have l' : value (target 46) t = 2^(36+10)*w-1 := by dsimp only [value, target, w]; omega
  have u' : value (target 36) t = 2^36*w-1 := by dsimp only [value, target, w]; omega
  rw [l,l'] at lo
  rw [u,u'] at hi
  exact (lo.trans move).trans hi.symm

end CollatzConjecture.Row314NonseedUpperSection
