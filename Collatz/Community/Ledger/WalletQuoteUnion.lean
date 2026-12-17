import Collatz.Community.Ledger.WalletSelectiveQuote
namespace CollatzConjecture.WalletQuoteUnion
open WalletSelectiveQuote (Program W)
def mark (a b : ℕ→Bool) (c : ℕ) := a c || b c
def quote (a : ℕ→Bool) (p q : ℕ→ℕ) (c : ℕ) := if a c then p c else q c
theorem add {a b p q} (A : Program a p) (B : Program b q)
    (agree : ∀ c,a c=true → b c=true → p c≤q c) :
    Program (mark a b) (quote a p q) :=by
  constructor
  · intro c hit
    rcases Bool.or_eq_true_iff.mp hit with h|h
    · exact A.outside c h
    · exact B.outside c h
  · intro P hp c hit funds
    cases h : a c with
    | true =>
      apply A.pay hp c h
      intro d pd hd
      apply funds _ pd
      rw [quote,ite_eq_left h]
      rcases hd with g|⟨ad,dc⟩
      · exact Or.inl g
      · exact Or.inr ⟨Bool.or_eq_true_iff.mpr (Or.inl ad),by simpa [quote,ad] using dc⟩
    | false =>
      have bc : b c=true :=by simpa [mark,h] using hit
      apply B.pay hp c bc
      intro d pd hd
      apply funds _ pd
      rw [show quote a p q c=q c by simp [quote,h]]
      rcases hd with g|⟨bd,dc⟩
      · exact Or.inl g
      · refine Or.inr ⟨Bool.or_eq_true_iff.mpr (Or.inr bd),?_⟩
        cases ad : a d with
        | true=>simpa [quote,ad] using (agree d ad bd).trans_lt dc
        | false=>simpa [quote,ad] using dc

theorem fee_left {a b p q} (cheap : ∀ c,b c=true → q c≤TriplingNineStackedThree.rank c)
    (c : ℕ) : W (mark a b) (quote a p q) c≤W a p c :=by
  cases ac : a c <;> cases bc : b c <;> simp [W,mark,quote,ac,bc] <;> exact cheap _ bc

theorem fee_right {a b p q} (cheap : ∀ c,a c=true → p c≤TriplingNineStackedThree.rank c)
    (agree : ∀ c,a c=true → b c=true → p c≤q c)
    (c : ℕ) : W (mark a b) (quote a p q) c≤W b q c :=by
  cases ac : a c <;> cases bc : b c <;> simp [W,mark,quote,ac,bc] <;> first | exact cheap _ ac | exact agree c ac bc

theorem transfer {V U : ℕ→ℕ} {P : ℕ→Prop} {b : ℕ} (eq : V b=U b)
    (smaller : ∀ c,V c≤U c) (below : TriplingAgreementBelowWith V P b) :
    TriplingAgreementBelowWith U P b :=by
  intro c pc uc lt;exact below c pc uc ((smaller c).trans_lt (eq ▸ lt))
#print axioms add
#print axioms transfer
end CollatzConjecture.WalletQuoteUnion
