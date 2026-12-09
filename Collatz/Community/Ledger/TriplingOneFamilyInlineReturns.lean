import Collatz.Community.Ledger.TriplingOneFamilySourceExcision
import Collatz.Community.Ledger.TriplingOneFamilyTernaryTail
import Collatz.Community.Ledger.OneFamilySigned214Returns

namespace CollatzConjecture.TriplingOneFamilyInlineReturns
open TriplingOneFamilySourceExcision

/-- A local comparison valid for every choice of the low-price set. -/
def UniformReturn (P : ℕ → Prop) (c : ℕ) : Prop :=
  ∀ A : ℕ → Prop, TriplingAgreementBelowWith (supportRank A) P c → Comparison P c

/-- A return using only admitted comparisons priced strictly below the raw input c. -/
def RawReturn (keep : ℕ → Prop) (P : ℕ → Prop) (c : ℕ) : Prop :=
  (∀ x, 0 < x → x%9=1 → supportRank keep x < c → Comparison P x) → Comparison P c

theorem raw_of_uniform {P : ℕ → Prop} {keep : ℕ → Prop} {c : ℕ}
    (rule : UniformReturn P c) : RawReturn keep P c := by
  intro available
  classical
  apply rule (fun z => keep z ∨ z=c)
  intro x px adm hx
  by_cases same : x=c
  · subst x
    exact False.elim ((Nat.lt_irrefl _) hx)
  have hxprice : supportRank (fun z => keep z ∨ z=c) x = supportRank keep x := by
    simp [supportRank,same]
  have hcprice : supportRank (fun z => keep z ∨ z=c) c = c := by
    simp [supportRank]
  rw [hxprice,hcprice] at hx
  exact available x px adm hx

theorem inline_return {P : ℕ → Prop} {keep : ℕ → Prop} {c B : ℕ}
    (rule : RawReturn keep P c) (price : c < supportRank keep B)
    (below : TriplingAgreementBelowWith (supportRank keep) P B) : Comparison P c :=
  rule (fun x px adm cost => below x px adm (lt_trans cost price))

theorem raw_transfer {P : ℕ → Prop} {keep : ℕ → Prop} {c x : ℕ}
    (transfer : Comparison P x → Comparison P c) (px : 0<x) (adm : x%9=1)
    (cost : supportRank keep x<c) : RawReturn keep P c :=
  fun available => transfer (available x px adm cost)

theorem raw_chain {P : ℕ → Prop} {keep : ℕ → Prop} {c x : ℕ}
    (transfer : Comparison P x → Comparison P c) (smaller : x≤c)
    (rule : RawReturn keep P x) : RawReturn keep P c :=
  fun available => transfer (rule (fun y py adm cost =>
    available y py adm (lt_of_lt_of_le cost smaller)))

theorem outside_comparison {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ RawReturn keep P c)
    {B : ℕ} (positive : 0<B) (outside : ¬keep B)
    (below : TriplingAgreementBelowWith (supportRank keep) P B) : Comparison P B := by
  have segment : ∀ x, 0<x → x≤9*B-1 → (P x ↔ P 1) := by
    apply TriplingAffineRoute.initial_segment_of_integer_descent
    intro x hx bound
    by_cases r : replaced x
    · exact replacement x (by omega) r
    · apply step x (by omega)
      intro c used
      obtain ⟨cp,adm,fee⟩ := budget x c used
      have raw : c < supportRank keep B := by
        simp only [supportRank,ite_eq_right outside]
        omega
      rcases accounted c ⟨x,by omega,used,r⟩ with small | uniform
      · apply below c cp adm
        simpa only [supportRank,ite_eq_left small,ite_eq_right outside] using raw
      · exact inline_return uniform raw below
  exact (segment B positive (by omega)).trans (segment (9*B-1) (by omega) le_rfl).symm

theorem agreement {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (accounted : ∀ c, Needed useAt replaced c → keep c ∨ RawReturn keep P c)
    (remaining : ∀ B, 0<B → B%9=1 → keep B →
      TriplingAgreementBelowWith (supportRank keep) P B → Comparison P B)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=supportRank keep) _ pos adm
  intro B hp ha below
  by_cases cheap : keep B
  · exact remaining B hp ha cheap below
  · exact outside_comparison step replacement budget accounted hp cheap below

private theorem bounds (A : ℕ → Prop) (x : ℕ) :
    x ≤ supportRank A x ∧ supportRank A x ≤ 1769481*x := by
  classical
  unfold supportRank
  split <;> constructor <;> omega

theorem ordinary {P : ℕ → Prop} {c : ℕ} (label : Comparison P c) : UniformReturn P c :=
  fun _ _ => label

theorem ternary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ}
    (pos : 0<c) (adm : c%9=1) (height : 3^52 ∣ 32*c-5) : UniformReturn P c := by
  intro A below
  exact TriplingOneFamilyTernaryTail.agreement_at_original_prices hp pos adm (bounds A c).1
    (fun x _ => (bounds A x).2) below height

theorem signed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    UniformReturn P (174237679594+11408855402054064613470328848384*t) := by
  intro A below
  exact OneFamilySigned214Returns.signed_any_exceptional_set hp
    (fun x => (bounds A x).1) (fun x => (bounds A x).2) t below

theorem cofactor_with_target {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (keep : ℕ → Prop) (t : ℕ) (active : keep (3178+55788550416*t)) :
    RawReturn keep P (281818+4947802324992*t) := by
  apply raw_transfer (OneFamilySigned214Returns.self_cofactor_iff hp t).mpr
  · omega
  · omega
  · simp only [supportRank,ite_eq_left active]
    omega

#print axioms raw_of_uniform
#print axioms raw_transfer
#print axioms raw_chain
#print axioms cofactor_with_target
#print axioms inline_return
#print axioms outside_comparison
#print axioms agreement
#print axioms ordinary
#print axioms ternary
#print axioms signed

end CollatzConjecture.TriplingOneFamilyInlineReturns
