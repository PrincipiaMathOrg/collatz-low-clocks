import Collatz.Community.Ledger.TriplingOriginalParentQuarterTail

/-! Original-parent high-ternary comparisons at the one-family rank.
The multiplier is exactly 9 * 196609. No interval premise is used.
This closes a tail, not the complete physical profile.
-/
namespace CollatzConjecture.TriplingOneFamilyTernaryTail

open TriplingOriginalParentQuarterTail

/-- The exact multiplier of the finite one-family descent certificate. -/
def multiplier : ℕ := 1769481

/-- Both the whole profile and any decidable sufficient subset use this rank. -/
def weight (A : ℕ → Prop) [DecidablePred A] (n : ℕ) : ℕ :=
  if A n then n else multiplier*n

private theorem weight_bounds (A : ℕ → Prop) [DecidablePred A] (n : ℕ) :
    n≤weight A n ∧ weight A n≤1769481*n := by
  unfold weight multiplier
  split <;> constructor <;> omega

theorem agreement_at_original_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (positive : 0<B) (admit : B%9=1) (parent_price : B≤V B)
    (helper_prices : ∀ c, (c%576=190 ∨ c%576=379 ∨ c%576=568) →
      V c≤1769481*c)
    (below : TriplingAgreementBelowWith V P B)
    (height : 3^52∣32*B-5) : P B ↔ P (9*B-1) := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(50+2)*q+5 := by
    calc
      32*B=(32*B-5)+5 := (Nat.sub_add_cancel (by clear * - positive; omega)).symm
      _=3^(50+2)*q+5 := by rw [hq]
  have pos : 0<q := by
    clear * - shape
    by_contra h
    have zero : q=0 := Nat.eq_zero_of_not_pos h
    simp only [zero, Nat.mul_zero, Nat.zero_add] at shape
    omega
  have paid : 1769481*(81*(2^50*q))<B := by
    clear * - shape pos
    have coefficient : 32*(1769481*(81*2^50))<3^(50+2) := by decide +kernel
    have mulbound : 32*(1769481*(81*(2^50*q)))<3^(50+2)*q := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right coefficient pos
    have bound : 32*(1769481*(81*(2^50*q)))<32*B := by
      rw [shape]
      exact lt_of_lt_of_le mulbound (Nat.le_add_right _ _)
    exact Nat.lt_of_mul_lt_mul_left bound
  have fees : Fees V B (81*(2^50*q)+1) := by
    intro c cell small
    have priced := helper_prices c cell
    have bound : c≤81*(2^50*q) := Nat.le_of_lt_succ small
    exact lt_of_le_of_lt priced
      (lt_of_le_of_lt (Nat.mul_le_mul_left 1769481 bound)
        (lt_of_lt_of_le paid parent_price))
  exact comparison_at_original_parent hp below fees admit
    (by decide : 9≤50) pos shape (Nat.lt_succ_self _)

/-- Applies in particular when A is the full 214 profile or any subset of it.
The bound is uniform even for arbitrary decidable A. -/
theorem agreement_at_weight {P : ℕ → Prop} (A : ℕ → Prop) [DecidablePred A]
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (positive : 0<B) (admit : B%9=1)
    (below : TriplingAgreementBelowWith (weight A) P B)
    (height : 3^52∣32*B-5) : P B ↔ P (9*B-1) := by
  apply agreement_at_original_prices hp positive admit ?_ ?_ below height
  · exact (weight_bounds A B).1
  · intro c _
    exact (weight_bounds A c).2

/-- Exact affine progression inside the remaining physical profile. -/
theorem progression_shape (k : ℕ) :
    let B := 28065324456328362142236922+103377310227626772782915856*k
    B%144=10 ∧ 3^52∣32*B-5 := by
  dsimp
  constructor
  · omega
  · refine ⟨139+512*k, ?_⟩
    omega

theorem agreement_on_progression {P : ℕ → Prop}
    (A : ℕ → Prop) [DecidablePred A]
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith (weight A) P
      (28065324456328362142236922+103377310227626772782915856*k)) :
    P (28065324456328362142236922+103377310227626772782915856*k) ↔
    P (9*(28065324456328362142236922+103377310227626772782915856*k)-1) := by
  obtain ⟨cell,height⟩ := progression_shape k
  have pos : 0<28065324456328362142236922+103377310227626772782915856*k :=
    Nat.add_pos_left (by decide) _
  exact agreement_at_weight A hp pos (by clear * - cell; omega) below height

#print axioms agreement_at_original_prices
#print axioms agreement_at_weight
#print axioms agreement_on_progression
end CollatzConjecture.TriplingOneFamilyTernaryTail
