import Collatz.Community.Ledger.Row314M331PairedReturn

namespace CollatzConjecture.Row314M331FourSeals
open Row314FootRank Row314IndependentOwnOne
open Row314M331MiddleDonor (owner issuer stock)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

/-- The constructor identifies the terminal's actual thirty-bit binary header. -/
inductive Seal | h755945618 | h57725074 | h726167698 | h733823122

def word : Seal → ℕ × ℕ
  | .h755945618 => (755945618,818266040)
  | .h57725074 => (57725074,62483957)
  | .h726167698 => (726167698,786033224)
  | .h733823122 => (733823122,794319767)

def offset : Seal → ℕ
  | .h755945618 => 18127949
  | .h57725074 => 1583109
  | .h726167698 => 2259399
  | .h733823122 => 11469111

def trits : Seal → ℕ
  | .h755945618 => 17
  | .h57725074 => 14
  | .h726167698 => 14
  | .h733823122 => 15

def donor : Seal → ℕ → ℕ
  | .h755945618 => fun k => 19464737780584594+138663194171277312*k
  | .h57725074 => fun k => 1699850402975890+5135673858195456*k
  | .h726167698 => fun k => 2426011929571474+5135673858195456*k
  | .h733823122 => fun k => 12314864898621586+15407021574586368*k

private theorem shield755945618 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (donor .h755945618 k) := by
  have six : Row314TwoFamilyIndependentOne.SixDonor (11866933565362+84537841287168*k) := by
    refine ⟨by omega, replace729_692, .breplace729_692,
      replace729_692[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      9821+69984*k, ?_⟩
    change 11866933565362+84537841287168*k = 3562805170+1207959552*(9821+69984*k)
    omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by dsimp [donor]; omega, b2187_674, .of2187_674, by decide +kernel,
      b2187_674[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change donor .h755945618 k % 16529940864 = 21625767442 % 16529940864
    dsimp [donor]; omega
  · refine Or.inr ⟨_, Or.inl six, _, _, Row314CarrySix.Book.b2187_674,
      b2187_674[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),
      1177543+8388608*k, ?_, ?_⟩
    · change 11866933565362+84537841287168*k=13184434+10077696*(1177543+8388608*k)
      omega
    · change donor .h755945618 k=21625767442+16529940864*(1177543+8388608*k)
      dsimp [donor]; omega

private theorem shield57725074 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (donor .h57725074 k) := by
  have six : Row314TwoFamilyIndependentOne.SixDonor (874408643506+2641807540224*k) := by
    refine ⟨by omega, replace729_714, .breplace729_714,
      replace729_714[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      5789+17496*k, ?_⟩
    change 874408643506+2641807540224*k = 298912690+150994944*(5789+17496*k)
    omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by dsimp [donor]; omega, b2187_1578, .of2187_1578, by decide +kernel,
      b2187_1578[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change donor .h57725074 k % 19591041024 = 33728528530 % 19591041024
    dsimp [donor]; omega
  · refine Or.inr ⟨_, Or.inl six, _, _, Row314CarrySix.Book.b2187_1578,
      b2187_1578[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),
      86765+262144*k, ?_, ?_⟩
    · change 874408643506+2641807540224*k=17350066+10077696*(86765+262144*k)
      omega
    · change donor .h57725074 k=33728528530+19591041024*(86765+262144*k)
      dsimp [donor]; omega

private theorem shield726167698 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (donor .h726167698 k) := by
  have six : Row314TwoFamilyIndependentOne.SixDonor (1247948523442+2641807540224*k) := by
    refine ⟨by omega, replace243_168, .breplace243_168,
      replace243_168[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      66117+139968*k, ?_⟩
    change 1247948523442+2641807540224*k = 31934386+18874368*(66117+139968*k)
    omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by dsimp [donor]; omega, b2187_1578, .of2187_1578, by decide +kernel,
      b2187_1578[3]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change donor .h726167698 k % 19591041024 = 33728528530 % 19591041024
    dsimp [donor]; omega
  · refine Or.inr ⟨_, Or.inl six, _, _, Row314CarrySix.Book.b2187_1578,
      b2187_1578[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),
      123831+262144*k, ?_, ?_⟩
    · change 1247948523442+2641807540224*k=17350066+10077696*(123831+262144*k)
      omega
    · change donor .h726167698 k=33728528530+19591041024*(123831+262144*k)
      dsimp [donor]; omega

private theorem shield733823122 (k : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield (donor .h733823122 k) :=
  Row314M331ReturnLicence.shield k

theorem shield (z : Seal) (k : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (donor z k) := by
  cases z
  · exact shield755945618 k
  · exact shield57725074 k
  · exact shield726167698 k
  · exact shield733823122 k

theorem actual_stock (z : Seal) (k : ℕ) : stock (donor z k) = 2^30*donor z k := by
  exact TwoHelperCatalogCarry.at_one (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
    (A:=Row314LocalizedFootprints.LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
    Row314OwnOneFullGradeTable.grade ThreeRow224Closed.scale _ (by cases z <;> dsimp [donor] <;> omega)
    (shield z k)

end CollatzConjecture.Row314M331FourSeals
