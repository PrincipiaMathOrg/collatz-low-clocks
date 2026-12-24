import Collatz.Community.Ledger.WalletCanonicalGrades
import Collatz.Community.Ledger.WalletPortfolioOddLaw
namespace CollatzConjecture.WalletPortfolioPhysical

open WalletPortfolioOddLaw (State H shift forward)
open WalletPortfolioCounting (Free)
open WalletCanonicalGrades (arm)
local notation "T" => shortcutStep

def residue (r x : ℕ) : State r := ⟨x%2^r,Nat.mod_lt _ (by positivity)⟩

theorem arm_add (k u n : ℕ) : arm k (u+n)=arm k u + 3^k*n := by
  induction k with
  | zero => simp [arm]
  | succ k ih => rw [arm,ih,arm,pow_succ]; ring

theorem lift (r k u w : ℕ) : T^[r] (arm k (u+2^r*w))=
    T^[r] (arm k u)+3^(k+shortcutOddCount r (arm k u))*w := by
  rw [arm_add,show 3^k*(2^r*w)=2^r*(3^k*w) by ring,shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow,pow_add]
  ring

theorem shape (r k u : ℕ) : shift r (residue r (arm k u))=residue r (arm (k+1) u) := by
  apply Fin.ext
  change (3*((arm k u)%2^r)+1)%2^r=(3*arm k u+1)%2^r
  exact ((Nat.mod_modEq _ _).mul_left 3).add_right 1

theorem back (r k g u : ℕ) :
    ((shift r).symm : State r → State r)^[g] (residue r (arm (k+g) u))=residue r (arm k u) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply]
    change ((shift r).symm : State r → State r)^[g] ((shift r).symm (residue r (arm ((k+g)+1) u)))=_
    rw [←shape r (k+g) u,Equiv.symm_apply_apply]
    exact ih

theorem branch {r k g u : ℕ} (pos : 0<g)
    (free : Free (shift r).symm (H r) (residue r (arm (k+g) u))) :
    ¬∀ w : ℕ,T^[r] (arm (k+g) (u+2^r*w))=T^[r] (arm k (u+2^r*w)) := by
  intro all
  have ports (w : ℕ) := ((lift r (k+g) u w).symm.trans (all w)).trans (lift r k u w)
  have zero := ports 0
  have one := ports 1
  simp only [Nat.mul_zero,Nat.add_zero] at zero
  simp only [Nat.mul_one,zero,Nat.add_left_cancel_iff] at one
  have exp := Nat.pow_right_injective (by decide : 2≤(3:ℕ)) one
  have never := free g pos
  rw [back] at never
  change shortcutOddCount r (_%2^r) ≠ shortcutOddCount r (_%2^r)+g at never
  rw [shortcutOddCount_mod_pow,shortcutOddCount_mod_pow] at never
  omega


noncomputable def renumber (r : ℕ) : ℕ → State r ≃ State r
  | 0 => Equiv.refl _
  | M+1 => (renumber r M).trans (shift r)

theorem renumber_value (r M : ℕ) (u : State r) :
    renumber r M u=residue r (arm M u.val) := by
  induction M with
  | zero =>
    apply Fin.ext
    change u.val=u.val%2^r
    exact (Nat.mod_eq_of_lt u.isLt).symm
  | succ M ih =>
    change shift r (renumber r M u)=_
    rw [ih,shape]

def Miss (r M : ℕ) (u : State r) : Prop :=
  ∀ k g : ℕ, M=k+g → 0<g →
    ¬∀ w : ℕ, T^[r] (arm M (u.val+2^r*w))=T^[r] (arm k (u.val+2^r*w))

theorem uniform (r M k : ℕ) : r.choose k ≤ Nat.card {u : State r // Miss r M u} := by
  classical
  apply (WalletPortfolioOddLaw.lower r k).trans
  let f (z : {y : State r // Free (shift r).symm (H r) y}) : {u : State r // Miss r M u} :=
    ⟨(renumber r M).symm z.val,by
      intro a g eq pos
      subst M
      apply branch pos
      rw [←renumber_value,Equiv.apply_symm_apply]
      exact z.property⟩
  letI : Fintype {y : State r // Free (shift r).symm (H r) y} := Fintype.ofFinite _
  letI : Fintype {u : State r // Miss r M u} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_le_of_injective f
  intro x y h
  exact Subtype.ext ((renumber r M).symm.injective (congrArg Subtype.val h))

#print axioms branch
#print axioms uniform
end CollatzConjecture.WalletPortfolioPhysical
