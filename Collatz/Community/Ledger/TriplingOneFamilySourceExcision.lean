import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.TriplingOneFamilySourceExcision
open TriplingChargedClassRank TriplingTowerForkRoute
open TriplingLowClockTree (NCover)

def Smaller (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ y, 0 < y ∧ y < n ∧ (P n ↔ P y)
def Comparison (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

def SourceStep (P : ℕ → Prop) (useAt : ℕ → ℕ → Prop) : Prop :=
  ∀ n, 1 < n → (∀ c, useAt n c → Comparison P c) → Smaller P n

def Needed (useAt : ℕ → ℕ → Prop) (replaced : ℕ → Prop) (c : ℕ) : Prop :=
  ∃ n, 1 < n ∧ useAt n c ∧ ¬replaced n

noncomputable def supportRank (keep : ℕ → Prop) (c : ℕ) : ℕ := by
  classical
  exact if keep c then c else 1769481*c

theorem unconditional_descent {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {a s : ℕ} (t : NCover)
    (checked : gSafe [(1,0)] 38 38 t a s = true) (k : ℕ) : Smaller P (a+s*k) := by
  let V : ℕ → ℕ := fun _ => 38*(a+s*k)
  have price : Prices [(1,0)] V := by
    intro x j h
    have hf := permit_free h j (1,0) (by simp)
    exact False.elim (hf (Nat.mod_one _))
  have below : TriplingAgreementBelowWith V P 1 := by
    intro c pc adm lt
    exact False.elim ((Nat.lt_irrefl _) lt)
  obtain ⟨y,py,lt,lab⟩ := gSafe_sound hp price below t a s k checked (by rfl)
  exact ⟨y,py,by omega,lab⟩

theorem outside_step_on {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    {B : ℕ} (pos : 0<B) (outside : ¬keep B)
    (below : TriplingAgreementBelowWith (supportRank keep) P B) :
    Comparison P B := by
  have segment : ∀ x, 0<x → x≤9*B-1 → (P x ↔ P 1) := by
    apply TriplingAffineRoute.initial_segment_of_integer_descent
    intro x hx bound
    by_cases r : replaced x
    · exact replacement x (by omega) r
    · apply step x (by omega)
      intro c used
      obtain ⟨cp,adm,fee⟩ := budget x c used
      have inside : keep c := retained c ⟨x,by omega,used,r⟩
      apply below c cp adm
      simp only [supportRank,ite_eq_left inside,ite_eq_right outside]
      omega
  exact (segment B pos (by omega)).trans (segment (9*B-1) (by omega) le_rfl).symm

theorem outside_step {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {B : ℕ} (pos : 0<B) (outside : ¬Needed useAt replaced B)
    (below : TriplingAgreementBelowWith (supportRank (Needed useAt replaced)) P B) :
    Comparison P B :=
  outside_step_on step replacement budget (fun _ h => h) pos outside below

theorem agreement_on {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (remaining : ∀ B, 0<B → B%9=1 → keep B →
      TriplingAgreementBelowWith (supportRank keep) P B → Comparison P B)
    {b : ℕ} (hb : 0<b) (adm : b%9=1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=supportRank keep) _ hb adm
  intro B pos admissible below
  by_cases inside : keep B
  · exact remaining B pos admissible inside below
  · exact outside_step_on step replacement budget retained pos inside below

theorem agreement {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (remaining : ∀ B, 0<B → B%9=1 → Needed useAt replaced B →
      TriplingAgreementBelowWith (supportRank (Needed useAt replaced)) P B → Comparison P B)
    {b : ℕ} (hb : 0<b) (adm : b%9=1) : Comparison P b :=
  agreement_on step replacement budget (fun _ h => h) remaining hb adm

theorem excluded_of_all_sources {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    {B : ℕ} (all : ∀ n, 1<n → useAt n B → replaced n) : ¬Needed useAt replaced B := by
  rintro ⟨n,hn,used,missing⟩
  exact missing (all n hn used)

#print axioms unconditional_descent
#print axioms outside_step_on
#print axioms outside_step
#print axioms agreement_on
#print axioms agreement
#print axioms excluded_of_all_sources
end CollatzConjecture.TriplingOneFamilySourceExcision
