import Collatz.Community.Ledger.TriplingOneFamilySourceExcision
import Collatz.Community.Ledger.TriplingOriginalParentQuarterTail

/-! A shorter initial segment for the physical one-family rank. The exceptional
fee predicate below records the two affine exceptions in the one-family table. -/
namespace CollatzConjecture.TriplingOneFamilyFourSegment
open TriplingOneFamilySourceExcision
open TriplingOriginalParentQuarterTail (Fees comparison_at_original_parent)

noncomputable def rank (keep : ℕ → Prop) (c : ℕ) : ℕ := by
  classical
  exact if keep c then c else 786432*c

private theorem odd_edge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (odd : x%2=1) (edge : 2*y=3*x+1) : P x ↔ P y := by
  have h : ¬Even x := by rw [Nat.even_iff]; omega
  have e : shortcutStep x = y := by rw [shortcutStep,ite_eq_right h]; omega
  simpa only [e] using hp x

theorem label_four {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0<B) : P (4*B-1) ↔ P (9*B-1) :=
  (odd_edge hp (x:=4*B-1) (y:=6*B-1) (by omega) (by omega)).trans
    (odd_edge hp (by omega) (by omega))

def Fee (n c : ℕ) : Prop := c < 196608*n ∨ (n%9=1 ∧ c=196608*n+212362)

theorem fee_below {n c B : ℕ} (fee : Fee n c) (pos : 0<B) (adm : B%9=1)
    (seg : n≤4*B-1) : c<786432*B := by
  rcases fee with h | ⟨h,e⟩ <;> omega

/-- The two entries attaining the exceptional slope, using the original tail cofactor. -/
theorem exceptional_rows (t : ℕ) :
    Fee (113994523+107495424*t) (22412235390346+21134460321792*t) ∧
    Fee (1661904667+1289945088*t) (326743752981898+253613523861504*t) := by
  constructor <;> right <;> constructor <;> omega

/-- A paid label may be kept directly or discharged through smaller ranked comparisons. -/
def Return (keep : ℕ → Prop) (P : ℕ → Prop) (c : ℕ) : Prop :=
  (∀ x, 0<x → x%9=1 → rank keep x<c → Comparison P x) → Comparison P c

theorem outside {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → ¬replaced n → 0<c ∧ c%9=1 ∧ Fee n c)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ Return keep P c)
    {B : ℕ} (pos : 0<B) (adm : B%9=1) (high : ¬keep B)
    (below : TriplingAgreementBelowWith (rank keep) P B) : Comparison P B := by
  have segment : ∀ x, 0<x → x≤4*B-1 → (P x ↔ P 1) := by
    apply TriplingAffineRoute.initial_segment_of_integer_descent
    intro x hx bound
    by_cases r : replaced x
    · exact replacement x (by omega) r
    · apply step x (by omega)
      intro c used
      obtain ⟨cp,ca,fee⟩ := budget x c used r
      have wallet : c<rank keep B := by
        simpa only [rank,ite_eq_right high] using fee_below fee pos adm bound
      rcases accounted c ⟨x,by omega,used,r⟩ with cheap | rule
      · apply below c cp ca
        simpa only [rank,ite_eq_left cheap] using wallet
      · exact rule (fun y py ay smaller => below y py ay (lt_trans smaller wallet))
  exact ((segment B pos (by omega)).trans (segment (4*B-1) (by omega) le_rfl).symm).trans
    (label_four hp pos)

theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → ¬replaced n → 0<c ∧ c%9=1 ∧ Fee n c)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ Return keep P c)
    (remaining : ∀ B, 0<B → B%9=1 → keep B →
      TriplingAgreementBelowWith (rank keep) P B → Comparison P B)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=rank keep) _ pos adm
  intro B pb hb below
  by_cases cheap : keep B
  · exact remaining B pb hb cheap below
  · exact outside hp step replacement budget accounted pb hb cheap below

theorem rank_bounds (keep : ℕ → Prop) (c : ℕ) : c≤rank keep c ∧ rank keep c≤786432*c := by
  classical
  unfold rank
  split <;> constructor <;> omega

/-- The existing original-parent quarter return under the smaller outside multiplier. -/
theorem ternary_at_rank {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pos : 0<B) (adm : B%9=1) (parent : B≤V B)
    (helpers : ∀ c, (c%576=190 ∨ c%576=379 ∨ c%576=568) → V c≤786432*c)
    (below : TriplingAgreementBelowWith V P B) (height : 3^50∣32*B-5) : Comparison P B := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(48+2)*q+5 := by
    calc
      32*B=(32*B-5)+5 := (Nat.sub_add_cancel (by clear * - pos; omega)).symm
      _=3^(48+2)*q+5 := by rw [hq]
  have pq : 0<q := by
    clear * - shape
    by_contra h
    have z : q=0 := Nat.eq_zero_of_not_pos h
    simp only [z,Nat.mul_zero,Nat.zero_add] at shape
    omega
  have paid : 786432*(81*(2^48*q))<B := by
    clear * - shape pq
    have coefficient : 32*(786432*(81*2^48))<3^(48+2) := by decide +kernel
    have middle : 32*(786432*(81*(2^48*q)))<3^(48+2)*q := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right coefficient pq
    have bound : 32*(786432*(81*(2^48*q)))<32*B := by
      rw [shape]
      exact lt_of_lt_of_le middle (Nat.le_add_right _ _)
    exact Nat.lt_of_mul_lt_mul_left bound
  have fees : Fees V B (81*(2^48*q)+1) := by
    intro c cell small
    have bound : c≤81*(2^48*q) := Nat.le_of_lt_succ small
    exact lt_of_le_of_lt (helpers c cell)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 786432 bound) (lt_of_lt_of_le paid parent))
  exact comparison_at_original_parent hp below fees adm (by decide : 9≤48) pq shape
    (Nat.lt_succ_self _)

theorem ternary (keep : ℕ → Prop) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0<B) (adm : B%9=1) (below : TriplingAgreementBelowWith (rank keep) P B)
    (height : 3^50∣32*B-5) : Comparison P B :=
  ternary_at_rank hp pos adm (rank_bounds keep B).1 (fun c _ => (rank_bounds keep c).2) below height

theorem preceding_coefficient : 3^(47+2) < 32*(786432*(81*2^47)) := by decide +kernel

#print axioms label_four
#print axioms exceptional_rows
#print axioms fee_below
#print axioms outside
#print axioms agreement
#print axioms ternary_at_rank
#print axioms ternary
#print axioms preceding_coefficient
end CollatzConjecture.TriplingOneFamilyFourSegment
