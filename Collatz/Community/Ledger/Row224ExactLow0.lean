import Collatz.Community.Ledger.ThreeRow303Closed
import Collatz.Community.Ledger.ExactEvenGatePrice
import Collatz.Community.Ledger.CommonRankIndependentWall

namespace CollatzConjecture.Row224ExactLow0
open Function TriplingNineStackedThree
open ThreeLowPairRank (Q)
open ExactEvenGatePrice (last maximum)
open private target5 from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap cap_bound off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound factor_old step_pos from Collatz.Community.Ledger.ThreeLowPairRank

set_option maxRecDepth 28000
set_option maxHeartbeats 2800000

private noncomputable abbrev w := ThreeRow303Closed.weight

def scale : ℕ :=
  (ThreeLowPairRank.step ThreeRow303Closed.budget *
    ThreeLowPairRank.step ThreeRow303Closed.budget) * cap

def coefficient : ℕ := scale * weight 5

theorem cap_at (b : ℕ) : w b ≤ scale * rank b := by
  exact (Nat.mul_le_mul (factor_bound _ b) (cap_bound b)).trans_eq (Nat.mul_assoc ..).symm

private theorem off_bottom {b : ℕ} (h : ¬Bottom b) : w b = scale * rank b := by
  have no : ¬ThreeCompanionSevenRank.Cheap7 b := by
    rintro (⟨row,_⟩ | ⟨row,_,_,_⟩ | ⟨row,_,_,_⟩)
    · exact h (Or.inl row)
    · exact h (Or.inr (Or.inl row))
    · exact h (Or.inr (Or.inr row))
  change ThreeLowPairRank.factor _ b * ThreeHeightSixRank.W b = scale * rank b
  rw [factor_old _ b (Or.inl no),off_price b h]
  unfold scale
  simp only [Nat.mul_assoc]

theorem rank_low0 (k : ℕ) : rank (10+288*k) = weight 5*(10+288*k) := by
  obtain ⟨free,_,tierFive⟩ := target5 (10+288*k) (by omega)
  rw [rank,ite_eq_left free,tierFive]

theorem price (k : ℕ) : w (10+288*k) = coefficient*(10+288*k) := by
  rw [off_bottom (b:=10+288*k) (by unfold Bottom; omega)]
  rw [rank_low0]
  unfold coefficient
  exact (Nat.mul_assoc ..).symm

/-- The entire Low0 interval is strictly below the caller exactly when its last gate is. -/
theorem exact {x B : ℕ} (hx : 0<x) :
    (∀ k, 10+288*k<196609*x → w (10+288*k)<w B) ↔
      coefficient*last x<w B := by
  constructor
  · intro all
    have h := all ((196609*x-11)/288) (maximum hx).1
    rwa [price] at h
  · intro bound k hk
    rw [price]
    exact (Nat.mul_le_mul_left coefficient (((maximum hx).2 k).mp hk)).trans_lt bound

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

def Good (B : ℕ) : Prop :=
  ∃ i j : ℕ,
    let x := shortcutStep^[i] B
    let y := shortcutStep^[j] (9*B-1)
    0<x ∧ 0<y ∧ coefficient*last x<w B ∧ coefficient*last y<w B

theorem good_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (good : Good B) (below : TriplingAgreementBelowWith w P B) : Q P B := by
  obtain ⟨i,j,hx,hy,lo,hi⟩ := good
  have lh := EvenCoverActualParent.wallet inv below hx ((exact hx).mpr lo)
  have hh := EvenCoverActualParent.wallet inv below hy ((exact hy).mpr hi)
  exact (label inv i B).trans (lh.trans (hh.symm.trans (label inv j (9*B-1)).symm))

def Remaining (P : ℕ → Prop) : Prop :=
  (∀ k, ¬2^8∣56+72*k → ¬Good (244+288*k) →
    TriplingAgreementBelowWith w P (244+288*k) → Q P (244+288*k)) ∧
  (∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g u : ℕ, 3*(82+288*h)=278+4^(g+11)*u ∧ (3^(g+8)*u)%32=19) →
    TriplingAgreementBelowWith w P (82+288*h) → Q P (82+288*h))

theorem residue_agreement_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0<n → n%9=1 → Q P n) ↔ Remaining P := by
  rw [ThreeRow303Closed.residue_agreement_iff_remaining inv]
  constructor
  · rintro ⟨r224,r314⟩
    exact ⟨fun k low _ => r224 k low,r314⟩
  · rintro ⟨r224,r314⟩
    refine ⟨?_,r314⟩
    intro k low below
    by_cases ok : Good (244+288*k)
    · exact good_pay inv ok below
    · exact r224 k low ok below

/-- An actual required Low0 gate blocks a lower endpoint at any rank with the
same positive cap on the caller and exact off-Bottom scaling on the gate. -/
theorem blocked {R : ℕ → ℕ} {M B x : ℕ} (pos : 0<M)
    (caller : R B ≤ M*rank B) (gate : R (10+288*x) = M*rank (10+288*x))
    (bottom : Bottom B) (hx : 0<x) (floor : B ≤ 32*x) :
    R B < R (10+288*x) ∧ 10+288*x < 196609*x := by
  have base : rank B=B := ThreeOriginalPrices.rank_bottom B bottom
  have rate : M ≤ M*weight 5 := Nat.le_mul_of_pos_right _ (by decide : 0<weight 5)
  refine ⟨?_, by omega⟩
  calc
    R B ≤ M*rank B := caller
    _ = M*B := by rw [base]
    _ < M*(10+288*x) := Nat.mul_lt_mul_of_pos_left (by omega) pos
    _ ≤ (M*weight 5)*(10+288*x) := Nat.mul_le_mul_right _ rate
    _ = R (10+288*x) := by simp only [gate,rank_low0,Nat.mul_assoc]

/-- The mixed-centre ray defeats all bounded wallet and merger rectangle tests
at a positively capped rank that has the exact off-Bottom multiplier. -/
theorem mixed_holdout_at (R : ℕ → ℕ) (M : ℕ) (positive : 0<M)
    (bound : ∀ b, R b ≤ M*rank b)
    (off : ∀ b, ¬Bottom b → R b = M*rank b) (t : ℕ) :
    let B := CommonRankMixedCentre.B t
    let a := CommonRankMixedCentre.a t
    (∃ k, B=244+288*k ∧ ¬2^8∣56+72*k) ∧
    ∀ i j, i≤a → j≤a →
      let x := shortcutStep^[i] B
      0<x ∧ R B < R (10+288*x) ∧ 10+288*x < 196609*x ∧
      x ≠ shortcutStep^[j] (9*B-1) := by
  obtain ⟨k,form,_,_⟩ := CommonRankMixedCentre.previous_low t
  have btm : Bottom (CommonRankMixedCentre.B t) := Or.inl (by omega)
  have hp : 0<CommonRankMixedCentre.B t := by omega
  have p : 64 ∣ (2:ℕ)^CommonRankMixedCentre.a t :=
    pow_dvd_pow 2 (by unfold CommonRankMixedCentre.a; omega : 6≤CommonRankMixedCentre.a t)
  have apl : CommonRankMixedCentre.B t + 12 = 2^CommonRankMixedCentre.a t := by
    have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show 4≤CommonRankMixedCentre.a t by unfold CommonRankMixedCentre.a; omega)
    unfold CommonRankMixedCentre.B
    omega
  obtain ⟨z,eq⟩ := p
  have even : k%2=0 := by omega
  refine ⟨⟨k,form,?_⟩,?_⟩
  · intro bad
    obtain ⟨v,hv⟩ := bad
    omega
  · intro i j li lj
    have floor := (CommonRankMixedCentre.stubborn t i li).1
    have pos : 0<shortcutStep^[i] (CommonRankMixedCentre.B t) := by omega
    have gate : ¬Bottom (10+288*shortcutStep^[i] (CommonRankMixedCentre.B t)) := by
      unfold Bottom
      omega
    obtain ⟨expensive,member⟩ :=
      blocked positive (bound _) (off _ gate) btm pos floor
    exact ⟨pos,expensive,member,CommonRankIndependentWall.rectangle t i j li lj⟩

theorem mixed_holdout (t : ℕ) :
    let B := CommonRankMixedCentre.B t
    let a := CommonRankMixedCentre.a t
    (∃ k, B=244+288*k ∧ ¬2^8∣56+72*k) ∧
    ∀ i j, i≤a → j≤a →
      let x := shortcutStep^[i] B
      0<x ∧ w B < w (10+288*x) ∧ 10+288*x < 196609*x ∧
      x ≠ shortcutStep^[j] (9*B-1) := by
  have positive : 0<scale := by
    unfold scale
    exact Nat.mul_pos (Nat.mul_pos (step_pos _) (step_pos _)) (by decide +kernel)
  exact mixed_holdout_at w scale positive cap_at (fun _ h => off_bottom h) t

#print axioms price
#print axioms exact
#print axioms residue_agreement_iff_remaining
#print axioms mixed_holdout
#print axioms mixed_holdout_at
end CollatzConjecture.Row224ExactLow0
