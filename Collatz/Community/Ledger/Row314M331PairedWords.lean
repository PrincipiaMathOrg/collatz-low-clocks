import Collatz.Community.Ledger.Row314M331PairedReturn

namespace CollatzConjecture.Row314M331PairedWords
open Row314M331MiddleDonor (owner issuer stock)
open Row314M331PairedReturn (ReturnChain)
open Row314CommonRank (Paid)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

/-- Each pair is a donor's binary header and its ordinary image at clock 30. -/
def words : List (ℕ × ℕ) := [
    (8402898,9095642), (25088146,27156428), (46616722,50459831), (57725074,62483957),
    (89837714,97243973), (111478738,120669092), (113563602,122925833), (118870162,128669867),
    (135329746,146486384), (140900306,152516186), (157562834,170552375), (164968402,178568459),
    (205076434,221983010), (205731794,222692399), (224030866,242500058), (245797010,266060609),
    (249280466,269831240), (251367570,272090411), (268030098,290126600), (275435666,298142684),
    (275838930,298579193), (315543698,341557235), (316199058,342266624), (359747730,389405465),
    (384022482,415681433), (386306194,418153418), (424609746,459614726), (439670738,475917353),
    (448026578,484962056), (456144850,493749593), (469778578,508507298), (494489746,535255658),
    (544290770,589162292), (550138002,595491578), (558493842,604536281), (559351762,605464919),
    (566612114,613323818), (610596818,660934637), (615700434,666458999), (632305618,684433115),
    (645478354,698691815), (648263634,701706716), (654758034,708736517), (668022738,723094766),
    (721064082,780508862), (726167698,786033224), (733823122,794319767), (742772882,804007340),
    (755945618,818266040), (758730898,821280941), (778490002,842668991), (823592914,891490202),
    (909178834,984131855), (988362706,1069843670), (1009891282,1093147073), (1019183250,1103205086),
    (1019646098,1103706080), (1020999634,1105171199), (1053112274,1139931215), (1054359698,1141281485)]

private def good (w : ℕ × ℕ) : Bool := decide
    (0 < w.1 ∧ w.1 ≤ w.2 ∧ shortcutStep^[30] w.1 = w.2 ∧
     shortcutStep^[30] (9*w.1-1) = 9*w.2-1 ∧
     shortcutSlope 30 w.1 = 3^19 ∧ shortcutSlope 30 (9*w.1-1) = 3^19)

private theorem all_good : words.all good = true := by decide +kernel

/-- All 60 certificates lift on every natural binary cofactor. -/
theorem valid {a b : ℕ} (mem : (a,b) ∈ words) (v : ℕ) :
    shortcutStep^[30] (a+2^30*v) = b+3^19*v ∧
    shortcutStep^[30] (9*(a+2^30*v)-1) = 9*(b+3^19*v)-1 ∧ a+2^30*v ≤ b+3^19*v := by
  have h := List.all_eq_true.mp all_good (a,b) mem
  obtain ⟨pos,le,lo,hi,sl,su⟩ := of_decide_eq_true h
  constructor
  · rw [shortcutIterate_add_pow,lo,sl]
  constructor
  · rw [show 9*(a+2^30*v)-1=(9*a-1)+2^30*(9*v) by omega,shortcutIterate_add_pow,hi,su]
    omega
  · omega

/-- The defining equations are on natural numbers. They contain no orbit or price tests. -/
def ArithmeticChain : ℕ → ℕ → ℕ → Prop
  | 0, d, c => d = c
  | k+1, d, c => ∃ a b v, (a,b) ∈ words ∧ d=a+2^30*v ∧ ArithmeticChain k (b+3^19*v) c

theorem follows {k d c : ℕ} (chain : ArithmeticChain k d c) : ReturnChain k d c := by
  induction k generalizing d with
  | zero => exact chain
  | succ k ih =>
    obtain ⟨a,b,v,mem,rfl,rest⟩ := chain
    obtain ⟨lo,hi,le⟩ := valid mem v
    exact ⟨_,lo,hi,le,ih rest⟩

abbrev connector (v : ℕ) := 194237919602738+2^48*v

private theorem connector_data (v : ℕ) :
    shortcutStep^[24] (connector v) = owner (18+27*v) ∧
    shortcutStep^[24] (9*connector v-1) = 9*owner (18+27*v)-1 ∧
    2^30*connector v < 2^65*owner (18+27*v) := by
  have affine (a b : ℕ) (e : shortcutStep^[24] a=b) (slope : shortcutSlope 24 a=3^10) (p : ℕ) :
      shortcutStep^[24] (a+2^24*p)=b+3^10*p := by rw [shortcutIterate_add_pow,e,slope]
  have lower := affine 194237919602738 683638746418 (by decide +kernel) (by decide +kernel) (2^24*v)
  have upper := affine 1748141276424641 6152748717761 (by decide +kernel) (by decide +kernel) (9*2^24*v)
  constructor
  · rw [show connector v = 194237919602738+2^24*(2^24*v) by dsimp [connector]; omega,lower]
    dsimp [owner]
    omega
  constructor
  · rw [show 9*connector v-1 = 1748141276424641+2^24*(9*2^24*v) by dsimp [connector]; omega,upper]
    dsimp [owner]
    omega
  · dsimp [owner,connector]; omega

/-- Checking the integer chain alone buys the original comparison on every admitted word. -/
theorem paid {k d v : ℕ}
    (chain : ArithmeticChain k (Row314M331ReturnLicence.donor d) (connector v)) :
    Paid stock (issuer (18+27*v)) := by
  obtain ⟨lo,hi,price⟩ := connector_data v
  exact Row314M331PairedReturn.paid_chain _ _ k d lo hi price (follows chain)

end CollatzConjecture.Row314M331PairedWords
