import Collatz.Community.Ledger.TriplingPhysical214UpperCrestDrop
import Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

/-! The forty-lap lower return and the positive power crest use one original interval at B. -/
namespace CollatzConjecture.TriplingPhysical214ReceiverCrest
open TriplingBinarySurvivalRays TriplingOneFamilySourceExcision TriplingOneFamilyWitnessRecord
open TriplingPhysical214UpperCrestDrop TriplingOneFamilyMixed214Interval
open private failure_smaller support_floor from Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

set_option exponentiation.threshold 512

/-- Both ordinary representatives fit below the receiver, hence inside the interval at B. -/
theorem receiver_power90 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B l p b : ℕ} (high : 83≤p) (shape : 17+243*l=2^p*b)
    (phase : 3^(p-19)*b ≡ 3^90 [MOD 2^264]) (smaller : 10+144*l<B)
    (interval : ∀ y, 0<y → 196609*y<B → (P y ↔ P 1)) :
    (P (10+144*l) ↔ P 1) ∧ (P (9*(10+144*l)-1) ↔ P 1) := by
  have lowShape : 17+243*l=2^83*(2^(p-83)*b) := by
    rw [shape,←Nat.mul_assoc,←pow_add,show 83+(p-83)=p by omega]
  have low := lower_forty hp lowShape
  let a := 3^(p-19)*b
  have rem : a%(2^264)=3^90 :=
    (show a%(2^264)=3^90%(2^264) from phase).trans
      (Nat.mod_eq_of_lt (by decide : (3:ℕ)^90<2^264))
  have lift : a=3^90+2^264*(a/2^264) := by
    calc
      a = a%(2^264)+2^264*(a/2^264) := (Nat.mod_add_div a _).symm
      _ = _ := by rw [rem]
  have bp : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at shape)
  have up := upperPower90 hp l p b (a/2^264) (by omega) bp shape lift
  exact ⟨low.1.trans (interval _ (Nat.le_add_right 1 _) (low.2.trans smaller)),
    up.2.2.trans (interval _ up.1 (up.2.1.trans smaller))⟩

/-- The receiver labels in the original sparse rank at B. -/
theorem original_receiver_power90 {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {B l p b : ℕ} (high : 96≤p) (shape : 17+243*l=2^p*b)
    (phase : 3^(p-19)*b ≡ 3^90 [MOD 2^264]) (smaller : 10+144*l<B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P B) :
    (P (10+144*l) ↔ P 1) ∧ (P (9*(10+144*l)-1) ↔ P 1) := by
  apply receiver_power90 hp (by omega) shape phase smaller
  intro y positive price
  exact initial_interval step (failure_smaller hp) budget (fun _ h => h) below
    (price.le.trans (support_floor _ B)) y positive le_rfl

/-- The same two conclusions at the floor quotient C = (16 F - 2) / 27. -/
theorem original_receiver_quotient {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {B C F l p b : ℕ} (high : 96≤p) (coordinate : F=17+243*l) (scale : F=2^p*b)
    (phase : 3^(p-19)*b ≡ 3^90 [MOD 2^264]) (receiver : C=(16*F-2)/27)
    (smaller : C<B)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P B) :
    (P C ↔ P 1) ∧ (P (9*C-1) ↔ P 1) := by
  have value : C=10+144*l := by rw [receiver,coordinate]; omega
  rw [value] at smaller ⊢
  exact original_receiver_power90 hp step budget high (coordinate.symm.trans scale) phase smaller below

#print axioms receiver_power90
#print axioms original_receiver_power90
#print axioms original_receiver_quotient
end CollatzConjecture.TriplingPhysical214ReceiverCrest
