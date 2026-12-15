import Collatz.Community.Ledger.WalletPortfolioCounting
import Collatz.Ledger.ShortcutOddCountMoment

namespace CollatzConjecture.WalletPortfolioOddLaw
open Finset Polynomial
open WalletPortfolioCounting (Free)

abbrev State (r : ℕ) := Fin (2^r)
def H (r : ℕ) (x : State r) := shortcutOddCount r x.val

theorem binomial (r k : ℕ) :
    Nat.card {x : State r // H r x=k} = r.choose k := by
  classical
  have moment : (∑ x ∈ range (2^r), (X:ℕ[X])^shortcutOddCount r x)=(X+1)^r := by
    rw [add_comm (X:ℕ[X]) 1]
    simpa only [Nat.mul_one,one_nsmul] using
      sum_shortcutOddCount_pow_dyadic (X:ℕ[X]) r 1
  have coeff := congrArg (fun p : ℕ[X] => p.coeff k) moment
  simp only [finsetSum_coeff,coeff_X_pow,coeff_X_add_one_pow,Nat.cast_id] at coeff
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  change (∑ i : Fin (2^r), if shortcutOddCount r i.val=k then 1 else 0)=_
  rw [Fin.sum_univ_eq_sum_range (fun x => if shortcutOddCount r x=k then (1:ℕ) else 0)]
  convert coeff using 2
  rename_i x hx
  by_cases h : shortcutOddCount r x=k
  · simp [h]
  · simp [h,Ne.symm h]

def forward (r : ℕ) (x : State r) : State r := ⟨(3*x.val+1)%(2^r),Nat.mod_lt _ (by positivity)⟩

theorem injective (r : ℕ) : Function.Injective (forward r) := by
  intro x y eq
  have h : Nat.ModEq (2^r) (3*x.val+1) (3*y.val+1) := congrArg Fin.val eq
  have cop : Nat.Coprime (2^r) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have m := (Nat.ModEq.add_right_cancel' 1 h).cancel_left_of_coprime cop
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using m)

noncomputable def shift (r : ℕ) : State r ≃ State r :=
  Equiv.ofBijective (forward r) ((Finite.injective_iff_bijective).1 (injective r))

theorem lower (r k : ℕ) :
    r.choose k ≤ Nat.card {x : State r // Free (shift r).symm (H r) x} := by
  rw [←binomial]
  letI : Fintype {x : State r // H r x=k} := Fintype.ofFinite _
  letI : Fintype {x : State r // Free (shift r).symm (H r) x} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact
    WalletPortfolioCounting.count (shift r).symm (shift r).symm.injective (H r)
      r (fun x => shortcutOddCount_le r x.val) k

#print axioms binomial
#print axioms lower
end CollatzConjecture.WalletPortfolioOddLaw
