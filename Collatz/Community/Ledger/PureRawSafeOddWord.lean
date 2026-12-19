import Collatz.Community.Ledger.PureRawOddCenteredRealize
import Collatz.Community.Ledger.PureRawInverseExplicitPhase

namespace CollatzConjecture.PureRawSafeOddWord
open Function TriplingNineStackedThree PureRawInverseComposition
open private callerShape from Collatz.Community.Ledger.PureDyadicBetweenGrades24
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private rowPriceOne rowPriceSix from Collatz.Community.Ledger.PureRawInversePhase

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

def coordinatePower (word : List Block) (t : ℕ) :=
  (2:ℕ)^(812+66*t+totalClock word)

def Pays (word : List Block) (t H C : ℕ) : Prop :=
  let B := 2^(812+66*t)-12
  0<C ∧ C%288=91 ∧ Zero81RankPurchases.Safe C ∧ H*C<B ∧
    scale word*C+deficit word=coordinatePower word t ∧ Paired (totalClock word) C B ∧
    ∀ {P : ℕ→Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1)))

private theorem headResidue (b : Block) (bs : List Block) (t C : ℕ)
    (valid : Valid b) (clock : 10≤b.clock)
    (eq : scale (b::bs)*C+deficit (b::bs)=coordinatePower (b::bs) t) :
    C%1024=b.residue%1024 := by
  have whole : 1024∣scale (b::bs)*C+deficit (b::bs) := by
    rw [eq]
    unfold coordinatePower
    change (2:ℕ)^10 ∣ 2^(812+66*t+(totalClock bs+b.clock))
    exact Nat.pow_dvd_pow 2 (by omega)
  have tail : 1024∣b.modulus := Nat.pow_dvd_pow 2 clock
  have form : scale (b::bs)*C+deficit (b::bs)=
      scale bs*(b.weight*C+b.intercept)+b.modulus*deficit bs := by
    simp only [deficit,scale,weightPower,pow_add]
    ring
  rw [form] at whole
  have product := Nat.dvd_sub whole (tail.mul_right (deficit bs))
  rw [Nat.add_sub_cancel] at product
  have scaleCop : Nat.Coprime 1024 (scale bs) :=
    (by decide : Nat.Coprime 1024 3).pow_right _
  have left := scaleCop.dvd_of_dvd_mul_left product
  have right : 1024∣b.weight*b.residue+b.intercept := by
    rw [←valid.exact]
    exact tail.mul_right _
  have same : Nat.ModEq 1024 (b.weight*C+b.intercept) (b.weight*b.residue+b.intercept) := by
    change (b.weight*C+b.intercept)%1024=(b.weight*b.residue+b.intercept)%1024
    rw [Nat.mod_eq_zero_of_dvd left,Nat.mod_eq_zero_of_dvd right]
  have cop : Nat.Coprime 1024 b.weight := (by decide : Nat.Coprime 1024 3).pow_right _
  exact cancels cop (Nat.ModEq.add_right_cancel' b.intercept same)

/-- A valid inverse word ending at its Safe odd input pays both caller ranks. -/
theorem purchases (b : Block) (bs : List Block) (t H : ℕ)
    (cert : ∀ u ∈ b::bs, Valid u) (clock : 10≤b.clock)
    (head : b.residue%1024=91 ∨ b.residue%1024=667)
    (positive : 1≤H) (slope : H*2^totalClock (b::bs) ≤ scale (b::bs))
    (offset : 12*2^totalClock (b::bs)<deficit (b::bs))
    (fit : deficit (b::bs)+scale (b::bs)≤coordinatePower (b::bs) t)
    (phase : Nat.ModEq (9*scale (b::bs)) (coordinatePower (b::bs) t)
      (deficit (b::bs)+scale (b::bs))) :
    ∃ C, Pays (b::bs) t H C := by
  let word := b::bs
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' fit).1 phase.symm
  have total := Nat.sub_add_cancel fit
  rw [hu] at total
  let C : ℕ := 1+9*u
  have eq : scale word*C+deficit word=coordinatePower word t := by
    dsimp only [C,word]
    rw [←total]
    ring
  have pos : 0<C := by dsimp [C]; omega
  have unit : C%9=1 := by unfold C; rw [Nat.add_mul_mod_self_left]
  have rem := headResidue b bs t C (cert b (by simp)) clock eq
  have congruence : C%1024=91 ∨ C%1024=667 := by rw [rem]; exact head
  have safe := PureRawOddCenteredRealize.safeOfResidue congruence
  have c32 : Nat.ModEq 32 C 91 := by
    have h := Nat.mod_mod_of_dvd C (by decide : 32∣1024)
    rcases congruence with h₁|h₁ <;> rw [h₁] at h <;> exact h.symm
  have c9 : Nat.ModEq 9 C 91 := unit
  have row : C%288=91 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 9)).mp ⟨c32,c9⟩
  let B : ℕ := 2^(812+66*t)-12
  have base : B+12=2^(812+66*t) := Nat.sub_add_cancel
    ((show (12:ℕ)≤2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have contacts : Paired (totalClock word) C B := wordContact word cert t C eq
  let M : ℕ := 2^totalClock word
  have scaled : M*(H*C)+12*M<M*B+12*M := calc
    _ = (H*M)*C+12*M := by ring
    _ ≤ scale word*C+12*M := Nat.add_le_add_right (Nat.mul_le_mul_right C slope) _
    _ < scale word*C+deficit word := Nat.add_lt_add_left offset _
    _ = _ := by rw [eq,coordinatePower,pow_add,←base]; unfold M; ring
  have size : H*C<B := by
    have less : M*(H*C)<M*B := by omega
    by_contra! h
    exact (not_le_of_gt less) (Nat.mul_le_mul_left M h)
  have smaller : C<B :=
    (show C≤H*C from by simpa using Nat.mul_le_mul_right C positive).trans_lt size
  have parentRow : B%576=244 := by
    have parent := MixedBundleHeight.row t 0
    rw [callerShape t 0] at parent
    simpa [B] using parent
  refine ⟨C,pos,row,safe,size,eq,contacts,?_⟩
  intro P inv
  obtain ⟨w1,w6⟩ := PureEvenRow303Price.bothFees C row safe
  constructor
  · intro below
    apply transport inv contacts
    apply below C pos unit
    rw [w1,rowPriceOne B parentRow]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport inv contacts
    apply below C pos unit
    rw [w6,rowPriceSix B parentRow]
    calc
      81*C ≤ 4617*C := Nat.mul_le_mul_right _ (by decide)
      _ < 4617*B := Nat.mul_lt_mul_of_pos_left smaller (by decide)

/-- One checked starting phase lifts to the full ternary progression. -/
theorem onProgression (b : Block) (bs : List Block) (first H : ℕ)
    (cert : ∀ u ∈ b::bs, Valid u) (clock : 10≤b.clock)
    (head : b.residue%1024=91 ∨ b.residue%1024=667)
    (positive : 1≤H) (slope : H*2^totalClock (b::bs) ≤ scale (b::bs))
    (offset : 12*2^totalClock (b::bs)<deficit (b::bs))
    (fit : deficit (b::bs)+scale (b::bs)≤coordinatePower (b::bs) first)
    (phase : Nat.ModEq (9*scale (b::bs)) (coordinatePower (b::bs) first)
      (deficit (b::bs)+scale (b::bs))) :
    ∀ v : ℕ, ∃ C, Pays (b::bs) (first+scale (b::bs)*v) H C := by
  intro v
  let word := b::bs
  let t := first+scale word*v
  have baseBound : deficit word+scale word≤coordinatePower word first := fit
  have bound : deficit word+scale word≤coordinatePower word t :=
    baseBound.trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  have lift := ((PureTernaryGradePhase.stride (weightPower word)).pow v).mul_left
    (coordinatePower word first)
  rw [one_pow,mul_one] at lift
  have shape : coordinatePower word t=
      coordinatePower word first*((2:ℕ)^(66*scale word))^v := by
    unfold coordinatePower t
    rw [←pow_mul,←pow_add]
    congr 1
    ring
  have shifted : Nat.ModEq (9*scale word) (coordinatePower word t)
      (deficit word+scale word) := by
    rw [shape]
    exact lift.trans phase
  exact purchases b bs t H cert clock head positive slope offset bound shifted

#print axioms purchases
#print axioms onProgression
end CollatzConjecture.PureRawSafeOddWord
