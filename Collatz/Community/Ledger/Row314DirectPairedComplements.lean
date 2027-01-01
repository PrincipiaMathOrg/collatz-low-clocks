import Collatz.Community.Ledger.Row314DirectShieldCrossings

namespace CollatzConjecture.Row314DirectPairedComplements

open Row314DirectShieldCrossings (Root formB formC promotion_order batch_order)
open Row314CommonRank (Paid parent Below)
open Row314BatchPointed (Discounted weight)
open OriginalPaidRayResidual (Merged)
open private pos phase from Collatz.Community.Ledger.Row314DirectShieldCrossings
open private join_eq paired_joins from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 20000

def Ordinary (f : Root) (r k j : ℕ) : Prop :=
  (formB f r k).Joins (formC f r k) j (j+1) ∧
    (formB f r k).upper.Joins (formC f r k).upper j (j+1)

instance (f : Root) (r k j : ℕ) : Decidable (Ordinary f r k j) := by
  unfold Ordinary
  infer_instance

def Self (f : Root) (r k j : ℕ) : Prop :=
  (formB f r k).Joins (formB f r k).upper j j

instance (f : Root) (r k j : ℕ) : Decidable (Self f r k j) := by
  unfold Self
  infer_instance

private theorem buyer_value (f : Root) (r k z : ℕ) :
    (formB f r k).value z = f.buyer (r+2^k*z) := by
  simp only [formB,TriplingLowerAffineForm.value,Root.buyer,Root.p]
  ring

private theorem helper_value (f : Root) (r k z : ℕ) :
    (formC f r k).value z = f.helper (r+2^k*z) := by
  simp only [formC,TriplingLowerAffineForm.value,Root.helper,Root.p]
  ring

private theorem buyer_address (f : Root) (v : ℕ) : parent (f.buyer v/288) = f.buyer v := by
  have residue := (phase f v).1
  unfold parent
  omega

theorem ordinary_contacts {f : Root} {r k j : ℕ} (ok : Ordinary f r k j) (z : ℕ) :
    shortcutStep^[j] (f.buyer (r+2^k*z)) = shortcutStep^[j+1] (f.helper (r+2^k*z)) ∧
    shortcutStep^[j] (9*f.buyer (r+2^k*z)-1) =
      shortcutStep^[j+1] (9*f.helper (r+2^k*z)-1) := by
  have bpos : 0 < (formB f r k).seed := by change 0 < 9*f.p r+1; omega
  have cpos : 0 < (formC f r k).seed := by change 0 < 2*f.p r; have h := pos f r; omega
  simpa only [buyer_value,helper_value] using paired_joins bpos cpos ok.1 ok.2 z

theorem merged {f : Root} {r k j : ℕ} (ok : Self f r k j) (z : ℕ) :
    Merged (f.buyer (r+2^k*z)) := by
  have bpos : 0 < (formB f r k).seed := by change 0 < 9*f.p r+1; omega
  have both := join_eq ok z
  rw [upper_value bpos z, buyer_value] at both
  exact ⟨j,both⟩

theorem ordinary_paid {f : Root} {r k j : ℕ} (ok : Ordinary f r k j) (z : ℕ) {W : ℕ → ℕ}
    (order : W (f.helper (r+2^k*z)) < W (f.buyer (r+2^k*z))) :
    Paid W (f.buyer (r+2^k*z)/288) := by
  have witness := ordinary_contacts ok z
  have residue := (phase f (r+2^k*z)).2
  have hp : 0 < f.helper (r+2^k*z) := by
    change 0 < 2*f.p (r+2^k*z)
    have h := pos f (r+2^k*z)
    omega
  unfold Paid
  rw [buyer_address]
  exact Or.inr (Or.inr (Or.inl ⟨_,hp,by omega,order,⟨j,j+1,witness.1⟩,⟨j,j+1,witness.2⟩⟩))

private theorem uniform_paid {f : Root} {v : ℕ} {W : ℕ → ℕ}
    (paid : Paid W (f.buyer v/288)) : TriplingRankWall.Uniform W (f.buyer v) := by
  intro P inv below
  have stock : Below W P (parent (f.buyer v/288)) := by
    rwa [buyer_address]
  simpa only [buyer_address] using Row314CommonRank.pay inv paid stock

theorem ordinary_promoted {f : Root} {r k j : ℕ} (ok : Ordinary f r k j) (z : ℕ)
    (E : ℕ → Prop) (L : ℕ) :
    TriplingRankWall.Uniform (Row314MiddleRaise.weight E L) (f.buyer (r+2^k*z)) :=
  uniform_paid (ordinary_paid ok z (promotion_order f _ E L))

theorem ordinary_batch {f : Root} {r k j : ℕ} (ok : Ordinary f r k j) (z : ℕ)
    (unmarked : ¬ Discounted (f.buyer (r+2^k*z))) :
    TriplingRankWall.Uniform weight (f.buyer (r+2^k*z)) :=
  uniform_paid (ordinary_paid ok z (batch_order f _ unmarked))

theorem self_uniform {f : Root} {r k j : ℕ} (ok : Self f r k j) (z : ℕ)
    (W : ℕ → ℕ) : TriplingRankWall.Uniform W (f.buyer (r+2^k*z)) := by
  apply uniform_paid
  exact Or.inl (by rw [buyer_address]; exact merged ok z)

#print axioms ordinary_promoted
#print axioms ordinary_batch
#print axioms self_uniform

end CollatzConjecture.Row314DirectPairedComplements
