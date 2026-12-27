import Collatz.Community.Ledger.PureRawCenteredGrowth
import Collatz.Community.Ledger.PureRawCrossedAffineBlock
import Collatz.Community.Ledger.PureRawOdd303Relay

namespace CollatzConjecture.PureRawSafeOddGrowth
open Function TriplingNineStackedThree PureRawInverseComposition
open PureRawOdd303Relay (oddTail)

set_option maxHeartbeats 14000000

abbrev fullClock (b : Block) (i : Fin 5) (k : ℕ) :=
  PureRawCenteredGrowth.clock b i k + 23

abbrev fullPower (b : Block) (i : Fin 5) (k : ℕ) :=
  PureRawCenteredGrowth.weightPower b i k + 16

/-- The combined affine deficit plus a fixed positive representative of the
odd row, scaled by its ternary denominator. -/
def mass (b : Block) (i : Fin 5) (k : ℕ) :=
  oddTail.modulus * PureRawCenteredGrowth.deficit b i k +
    (oddTail.intercept + 667 * oddTail.weight) * 3 ^ PureRawCenteredGrowth.weightPower b i k

private theorem massBound (b : Block) (i : Fin 5) (k j : ℕ) :
    mass b i (k+j) ≤ 3^j*mass b i k := by
  unfold mass
  rw [PureRawCenteredGrowth.weightExtend,pow_add (3:ℕ),Nat.mul_add]
  calc
    _ ≤ oddTail.modulus*(3^j*PureRawCenteredGrowth.deficit b i k) +
        (oddTail.intercept+667*oddTail.weight)*(3^PureRawCenteredGrowth.weightPower b i k*3^j) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (PureRawCenteredGrowth.deficitBound b i k j)) (le_refl _)
    _ = _ := by ring

/-- A single base phase and base size bound suffice at every longer run.
The slope budget determines the available integer shrink factor. -/
theorem payingProgression (b : Block) (valid : Valid b) (i : Fin 5) (k j coarse seed K : ℕ)
    (positive : 1 ≤ K)
    (depth : coarse+9 ≤ PureRawCenteredGrowth.weightPower b i k)
    (phase : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+PureRawCenteredGrowth.clock b i k+66*seed))
      (PureRawCenteredGrowth.deficit b i k))
    (fit : mass b i k ≤ 2^(812+fullClock b i k))
    (budget : K * 2^PureRawCenteredGrowth.clock b i (k+j) ≤ 3^PureRawCenteredGrowth.weightPower b i (k+j)) :
    ∃ first < 3^fullPower b i (k+j), ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^fullPower b i (k+j)*(j+v)
      let B := 2^(812+66*t)-12
      t%3^coarse=seed%3^coarse ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ (5*K)*C<B ∧
        Paired (fullClock b i (k+j)) C B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨tail,clockTail,powerTail,interceptTail,_,_,validTail⟩ :=
    PureRawCrossedAffineBlock.modeBlock i (k+j)
  let bs := [tail,b]
  have validWords (w : Block) (mem : w∈bs) : Valid w := by
    rcases (show w=tail ∨ w=b by simpa [bs] using mem) with rfl|rfl
    · exact validTail
    · exact valid
  have hclock : totalClock bs=PureRawCenteredGrowth.clock b i (k+j) := by
    simp [bs,totalClock,clockTail,PureRawCenteredGrowth.clock]
  have hpower : weightPower bs=PureRawCenteredGrowth.weightPower b i (k+j) := by
    simp [bs,weightPower,powerTail,PureRawCenteredGrowth.weightPower]
  have hdef : deficit bs=PureRawCenteredGrowth.deficit b i (k+j) := by
    change 2^tail.clock*deficit [b]+tail.intercept*scale [b]=_
    simp only [scale,weightPower,Nat.zero_add]
    rw [clockTail,interceptTail] <;> rfl
  have combinedClock : totalClock (oddTail::bs)=fullClock b i (k+j) := by
    rw [totalClock,hclock] <;> rfl
  have combinedPower : weightPower (oddTail::bs)=fullPower b i (k+j) := by
    rw [weightPower,hpower] <;> rfl
  have combinedMass : deficit (oddTail::bs)+667*scale (oddTail::bs)=mass b i (k+j) := by
    rw [deficit,show scale (oddTail::bs)=scale bs*oddTail.weight by
      unfold scale; rw [weightPower,pow_add]]
    unfold mass
    rw [hdef]
    unfold scale
    rw [hpower]
    ring
  have powerBound : (3:ℕ)^j≤2^(67*j) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have fitsAll (t : ℕ) (ht : j ≤ t) :
      deficit (oddTail::bs)+667*scale (oddTail::bs)≤2^(812+totalClock (oddTail::bs)+66*t) := by
    rw [combinedMass,combinedClock]
    calc
      _ ≤ 3^j*mass b i k := massBound b i k j
      _ ≤ 3^j*2^(812+fullClock b i k) := Nat.mul_le_mul_left _ fit
      _ ≤ 2^(67*j)*2^(812+fullClock b i k) := Nat.mul_le_mul_right _ powerBound
      _ = 2^(812+fullClock b i (k+j)+66*j) := by
        rw [←pow_add]
        unfold fullClock
        rw [PureRawCenteredGrowth.clockExtend]
        congr 1
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have margin : 12*2^totalClock bs<deficit bs := by
    rw [hclock,hdef]
    unfold PureRawCenteredGrowth.clock PureRawCenteredGrowth.deficit
    rw [pow_add]
    have base : 12*b.modulus ≤ deficit [b] := by
      change 12*b.modulus ≤ b.modulus*12+b.intercept*1
      omega
    have extra : 0<PureRawIntermediateModes.intercept i (k+j)*b.weight := by
      unfold PureRawIntermediateModes.intercept Block.weight PureRawIntermediateModes.Suffix.weight
      positivity
    calc
      _ = PureRawIntermediateModes.modulus i (k+j)*(12*b.modulus) := by unfold PureRawIntermediateModes.modulus; ring
      _ ≤ PureRawIntermediateModes.modulus i (k+j)*deficit [b] := Nat.mul_le_mul_left _ base
      _ < _ := by omega
  have depth' : coarse+2 ≤ weightPower bs := by
    rw [hpower,PureRawCenteredGrowth.weightExtend]
    omega
  have phase' : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+totalClock bs+66*seed)) (deficit bs) := by
    rw [hclock,hdef]
    exact PureRawCenteredGrowth.phaseExtend b i k j coarse seed depth phase
  have budget' : K*2^totalClock bs ≤ scale bs := by
    rw [hclock]
    change _≤3^weightPower bs
    rw [hpower]
    exact budget
  simpa only [scale,combinedPower,combinedClock] using
    PureRawOdd303Relay.payingProgression bs validWords coarse seed j K positive depth' phase' fitsAll budget' margin

#print axioms payingProgression

end CollatzConjecture.PureRawSafeOddGrowth
