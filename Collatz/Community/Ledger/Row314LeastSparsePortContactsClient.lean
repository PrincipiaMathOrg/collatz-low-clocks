import Collatz.Community.Ledger.Row314LeastSparsePortContacts

namespace CollatzConjecture.Row314LeastSparsePortContactsClient
private def coeff (a s h : ℕ) := (shortcutStep^[h] a,shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (ds : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := ds
  unfold coeff
  rw [Nat.mul_assoc, shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem row (a d h e s t : ℕ) (stride : 2^h ∣ d) (ok : coeff a d h = (e,s)) :
    shortcutStep^[h] (a+d*t) = e+s*t := by rw [affine _ _ _ _ stride,ok]

private theorem top (a d : ℕ) (ha : 0 < a) (t : ℕ) :
    9*(a+d*t)-1=(9*a-1)+(9*d)*t := by rw [Nat.mul_add,←Nat.mul_assoc]; omega

open Row314LeastSparsePortContacts (Earlier Screen)
set_option maxRecDepth 6000

abbrev issuer (j : ℕ) := 7714845513471+8349416423424*j
abbrev buyer (j : ℕ) := 527261473061290+570630428688384*j

theorem last_rival (j : ℕ) : Screen (issuer j) (buyer j) := by
  apply Or.inr; apply Or.inl
  constructor
  · refine ⟨6178845387437+6687075336192*j,by omega,by unfold issuer; omega,8,0,?_⟩
    exact row 527261473061290 570630428688384 8 6178845387437 6687075336192 j
      (by decide) (by decide +kernel)
  · refine ⟨4948657786496+5355700839936*j,by omega,by unfold issuer; omega,21,0,?_⟩
    unfold buyer
    rw [top _ _ (by decide : 0<527261473061290)]
    exact row _ _ 21 4948657786496 5355700839936 j (by decide) (by decide +kernel)

theorem original {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m)) (j : ℕ)
    (first : Row314OriginalPriceWindow.FirstOpposite P (issuer j)) :
    TriplingOneFamilySparseRequests.Q P (buyer j) :=
  Row314LeastSparsePortContacts.paid_at_least inv first (last_rival j)

#print axioms last_rival
#print axioms original
end CollatzConjecture.Row314LeastSparsePortContactsClient
