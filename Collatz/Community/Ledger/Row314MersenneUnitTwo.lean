import Collatz.Community.Ledger.Row314SignStart

namespace CollatzConjecture.Row314MersenneUnitTwo
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (L)
open Row314PositiveFloor (Pool Ticket cheap)
open ThreeHeightSixGateCertificates (Form value)
open ThreeLowPairRank (Q)

set_option maxRecDepth 95000
set_option maxHeartbeats 78000000
set_option exponentiation.threshold 8192

/-- An affine leg records the next literal form after a fixed number of ordinary shortcuts. -/
def validTape : Form → List (ℕ × Form) → Bool
  | _, [] => true
  | f, (h,g)::tail => decide (2^h ∣ f.slope ∧
      ThreeHeightSixGateCertificates.endpoint f h = ThreeHeightSixGateCertificates.endpoint g 0) &&
      validTape g tail

def endOfTape : Form → List (ℕ × Form) → Form
  | f, [] => f
  | _, (_,g)::tail => endOfTape g tail

theorem along {P : ℕ → Prop} (inv : Inv P) (z : ℕ) (f : Form) (tape : List (ℕ × Form))
    (verified : validTape f tape = true) : P (value f z) ↔ P (value (endOfTape f tape) z) := by
  induction tape generalizing f with
  | nil => exact Iff.rfl
  | cons item tail ih =>
    obtain ⟨h,g⟩ := item
    have parts : (2^h ∣ f.slope ∧
        ThreeHeightSixGateCertificates.endpoint f h = ThreeHeightSixGateCertificates.endpoint g 0) ∧
        validTape g tail = true := by simpa only [validTape, Bool.and_eq_true, decide_eq_true_eq] using verified
    exact (Row314DyadicAnchor.contact inv f g h 0 z parts.1.1 (one_dvd _) parts.1.2).trans (ih g parts.2)

/-- The affine form at an integer centre with a positive parameter a + m*z. -/
def signedForm (a m e o v : ℕ) : Form :=
  ⟨2^e*3^o*a-v, 2^e*3^o*m⟩

private def buyerTape : List (ℕ × Form) := [
  (12, signedForm 1 3 138 5 27679648), (12, signedForm 1 3 126 8 182458),
  (12, signedForm 1 3 114 12 3608), (12, signedForm 1 3 102 16 71),
  (12, signedForm 1 3 90 21 4), (2, signedForm 1 3 88 21 1)]
private theorem buyerTape_ok : validTape (signedForm 1 3 150 1 1399701710) buyerTape = true := by decide +kernel

private def leftTape : List (ℕ × Form) := [
  (12, signedForm 1 3 97 12 1), (9, signedForm 1 3 88 21 1)]
private theorem leftTape_ok : validTape (signedForm 1 3 109 0 1) leftTape = true := by decide +kernel

private def upperTape : List (ℕ × Form) := [
  (12, signedForm 1 3 138 9 2242051493), (12, signedForm 1 3 126 18 10773998902),
  (12, signedForm 1 3 114 23 639180109), (12, signedForm 1 3 102 29 113760325),
  (12, signedForm 1 3 90 35 20246893), (12, signedForm 1 3 78 41 3603511),
  (12, signedForm 1 3 66 47 641347), (12, signedForm 1 3 54 53 114145),
  (12, signedForm 1 3 42 61 182836), (12, signedForm 1 3 30 66 10846),
  (12, signedForm 1 3 18 71 643), (12, signedForm 1 3 6 76 38),
  (6, signedForm 1 3 0 78 5)]
private theorem upperTape_ok : validTape (signedForm 1 3 150 3 12597315391) upperTape = true := by decide +kernel

private def fiveTape : List (ℕ × Form) := [
  (12, signedForm 1 3 105 8 5), (12, signedForm 1 3 93 16 5),
  (12, signedForm 1 3 81 24 5), (12, signedForm 1 3 69 32 5),
  (12, signedForm 1 3 57 40 5), (12, signedForm 1 3 45 48 5),
  (12, signedForm 1 3 33 56 5), (12, signedForm 1 3 21 64 5),
  (12, signedForm 1 3 9 72 5), (9, signedForm 1 3 0 78 5)]
private theorem fiveTape_ok : validTape (signedForm 1 3 117 0 5) fiveTape = true := by decide +kernel

private def buyer : Form := ⟨3 * 2^150 - 1399701710, 9 * 2^150⟩
private def minusOne (k : ℕ) : Form := ⟨2^k - 1, 3 * 2^k⟩
private def minusFive : Form := ⟨2^117 - 5, 3 * 2^117⟩

private theorem floor_ticket (z : ℕ) : Ticket (value buyer z) := by
  refine ⟨by unfold buyer value; norm_num <;> omega,
    by unfold Row314OwnThreeFourFive.Raised buyer value; norm_num <;> omega, ?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b4608_2738, .b4608_2738Path,
    Row314JointInterior.b4608_2738[5]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
  change ((3 * 2^150 - 1399701710) + (9 * 2^150)*z) % 19327352832 = 50139905842 % 19327352832
  norm_num <;> omega

/-- The two arms of the actual Floor receipt meet the requested Mersenne and the -5 comparison. -/
theorem purchase {P : ℕ → Prop} {R : ℕ} (inv : Inv P) (pool : Pool P R) (z : ℕ)
    (room : L * (6144 * (2^109 * (1 + 3*z))) ≤ R) :
    P (2^109 * (1 + 3*z) - 1) ↔ P (256 * (2^109 * (1 + 3*z)) - 5) := by
  have hit : Q P (value buyer z) := cheap pool (floor_ticket z) (by
    unfold buyer value; norm_num <;> omega) room
  have left := along inv z _ leftTape leftTape_ok
  have fromBuyer := along inv z _ buyerTape buyerTape_ok
  have fromUpper := along inv z _ upperTape upperTape_ok
  have right := along inv z _ fiveTape fiveTape_ok
  have upper_id : 9*value buyer z-1 = value (signedForm 1 3 150 3 12597315391) z := by
    change 9*((3*2^150-1399701710) + (9*2^150)*z)-1 = (2^150*3^3*1-12597315391) + (2^150*3^3*3)*z
    norm_num <;> omega
  change P (value buyer z) ↔ P (9*value buyer z-1) at hit
  rw [upper_id] at hit
  have pair : P (value (minusOne 109) z) ↔ P (value minusFive z) :=
    (left.trans fromBuyer.symm).trans (hit.trans (fromUpper.trans right.symm))
  change P ((2^109-1) + (3*2^109)*z) ↔ P ((2^117-5) + (3*2^117)*z) at pair
  rw [show 2^109*(1+3*z)-1 = (2^109-1)+(3*2^109)*z by norm_num; omega,
      show 256*(2^109*(1+3*z))-5 = (2^117-5)+(3*2^117)*z by norm_num; omega]
  exact pair


/-- Every high binary Mersenne with parameter 2 mod 3 drops 24 exponent positions at the original price. -/
theorem reduce {P : ℕ → Prop} {R A : ℕ} (inv : Inv P) (pool : Pool P R)
    (binary : 2^109 ∣ A) (phase : A % 3 = 2) (room : L * (6144*A) ≤ R) :
    P (A - 1) ↔ P (A / 2^24 - 1) := by
  obtain ⟨s, rfl⟩ := binary
  obtain ⟨z, rfl⟩ : ∃ z, s = 1 + 3*z := by
    use s/3
    rw [Nat.mul_mod] at phase
    norm_num at phase
    omega
  have first := purchase inv pool z room
  have second := Row314SignStart.from_five inv pool (w := 2^31 * (1+3*z)) (by positivity)
    ((Nat.mul_le_mul_left L (show 2^86*(2^31*(1+3*z)) ≤ 6144*(2^109*(1+3*z)) by
      norm_num <;> omega)).trans room)
  have last := Row314DyadicAnchor.contact inv (minusOne 85)
    ⟨3*2^84-1, 9*2^84⟩ 1 0 z (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mid : 256 * (2^109 * (1+3*z)) - 5 = 2^86 * (2^31 * (1+3*z)) - 5 := by
    norm_num <;> omega
  rw [mid] at first
  apply (first.trans second).trans
  change P ((2^85-1) + (3*2^85)*z) ↔ P ((3*2^84-1)+(9*2^84)*z) at last
  rw [show 3*(2^53*(2^31*(1+3*z)))-1 = (3*2^84-1)+(9*2^84)*z by norm_num; omega,
      show 2^109*(1+3*z)/2^24-1 = (2^85-1)+(3*2^85)*z by norm_num; omega]
  exact last.symm

end CollatzConjecture.Row314MersenneUnitTwo
