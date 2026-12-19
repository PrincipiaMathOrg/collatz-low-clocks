import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange
namespace CollatzConjecture.WalletFiveEqualRank
open TriplingNineStackedThree
open private bottom_data target1 target2 from Collatz.Community.Ledger.TriplingNineStackedThree

abbrev Five (n : ℕ) : Prop := Bottom n ∨ n%576=568 ∨ n%576=460
def W (n : ℕ) : ℕ := if n%576=568 ∨ n%576=460 then n else rank n
abbrev Q (P : ℕ → Prop) (b : ℕ) := P b ↔ P (9*b-1)
theorem price {b : ℕ} (five : Five b) : W b=b :=by
  unfold W
  split_ifs with h
  · rfl
  · rcases five with old|g|g
    · obtain ⟨free,_,tier0⟩:=bottom_data b old
      simp [rank,free,tier0,weight]
    · exact (h (Or.inl g)).elim
    · exact (h (Or.inr g)).elim
theorem cheaper (b : ℕ) : W b≤rank b :=by
  unfold W
  split_ifs with h
  · rcases h with g|g
    · obtain ⟨free,_,eq⟩:=target2 b g
      rw [rank,ite_eq_left free,eq]; norm_num [weight]; omega
    · obtain ⟨free,_,eq⟩:=target1 b g
      rw [rank,ite_eq_left free,eq]; norm_num [weight]; omega
  · exact le_rfl

theorem retained {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ}
    (pb : 0<b) (ab : b%9=1) (other : ¬Five b)
    (newBelow : TriplingAgreementBelowWith W P b) : Q P b :=by
  have h2 : b%576≠568 :=fun h=>other (Or.inr (Or.inl h))
  have h1 : b%576≠460 :=fun h=>other (Or.inr (Or.inr h))
  have wb : W b=rank b :=by simp [W,h2,h1]
  have below : TriplingAgreementBelowWith rank P b :=by
    intro c pc rc lt
    exact newBelow c pc rc (wb ▸ (cheaper c).trans_lt lt)
  exact nonbottom_step hp pb ab (fun h=>other (Or.inl h)) below

theorem all_iff {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ b,0<b → b%9=1 → Q P b) ↔
    ∀ b,0<b → b%9=1 → Five b → TriplingAgreementBelowWith W P b → Q P b :=by
  constructor
  · intro h b pb ab _ _;exact h b pb ab
  · intro cb
    apply TriplingLowClockRank.agreement_of_rank_step (V:=W)
    intro b pb ab below
    by_cases five : Five b
    · exact cb b pb ab five below
    · exact retained hp pb ab five below

#print axioms price
#print axioms retained
#print axioms all_iff
end CollatzConjecture.WalletFiveEqualRank
