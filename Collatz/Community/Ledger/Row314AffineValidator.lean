import Collatz.Community.Ledger.DepthEightShieldPayments
namespace CollatzConjecture.Row314AffineValidator
open Function

/-- Universal inverse-contact validator: variable clock e, any rank W.
    Contacts T^e c=b, T^e(9c-1)=9b-1 plus one cheaper comparison c
    give Paid at parent h=b. No bound on e, c may exceed b. -/
theorem paid_of_contact {W : ℕ→ℕ} {h b c e : ℕ}
    (parent_eq : Row314CommonRank.parent h = b)
    (cpos : 0 < c) (cmod : c % 9 = 1) (cheaper : W c < W b)
    (lower : shortcutStep^[e] c = b)
    (upper : shortcutStep^[e] (9*c-1) = 9*b-1) :
    Row314CommonRank.Paid W h := by
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [parent_eq]
  exact ⟨c, cpos, cmod, cheaper, ⟨0, e, lower.symm⟩, ⟨0, e, upper.symm⟩⟩

/-- Fee form: Shield buyer at 2^30*b, Interior donor at unit price.
    Only physical bound needed is c < 2^30*b; c>b allowed. -/
theorem paid_of_unit_donor {W : ℕ→ℕ} {h b c e : ℕ}
    (parent_eq : Row314CommonRank.parent h = b)
    (cpos : 0 < c) (cmod : c % 9 = 1)
    (buyer_fee : W b = 2^30 * b) (donor_fee : W c = c)
    (bound : c < 2^30 * b)
    (lower : shortcutStep^[e] c = b)
    (upper : shortcutStep^[e] (9*c-1) = 9*b-1) :
    Row314CommonRank.Paid W h :=
  paid_of_contact parent_eq cpos cmod (by rw [buyer_fee, donor_fee]; exact bound) lower upper

/-- Affine slope/constant criterion: bound for every q from
    constant bound and slope bound sc ≤ 2^30*sb (with b0>0). -/
theorem affine_bound {b0 sb c0 sc q : ℕ} (b0pos : 0 < b0)
    (const_bound : c0 < 2^30 * b0) (slope_bound : sc ≤ 2^30 * sb) :
    c0 + sc * q < 2^30 * (b0 + sb * q) := by
  have h1 : sc * q ≤ (2^30 * sb) * q := Nat.mul_le_mul_right q slope_bound
  nlinarith [const_bound, h1, b0pos]

/-- Infinite affine family validator, clock e may depend on q. -/
theorem paid_affine_family {W : ℕ→ℕ} {h b c : ℕ→ℕ} {e : ℕ→ℕ}
    (parent_eq : ∀ q, Row314CommonRank.parent (h q) = b q)
    (cpos : ∀ q, 0 < c q) (cmod : ∀ q, c q % 9 = 1)
    (buyer_fee : ∀ q, W (b q) = 2^30 * b q)
    (donor_fee : ∀ q, W (c q) = c q)
    (bound : ∀ q, c q < 2^30 * b q)
    (lower : ∀ q, shortcutStep^[e q] (c q) = b q)
    (upper : ∀ q, shortcutStep^[e q] (9*c q-1) = 9*b q-1) :
    ∀ q, Row314CommonRank.Paid W (h q) :=
  fun q => paid_of_unit_donor (parent_eq q) (cpos q) (cmod q)
    (buyer_fee q) (donor_fee q) (bound q) (lower q) (upper q)

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (e n : ℕ) : P n ↔ P (shortcutStep^[e] n) := by
  induction e with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- Below transfer at arbitrary clock: one cheaper comparison buys Q(b). -/
theorem below_transfer {W : ℕ→ℕ} {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b c e : ℕ}
    (cpos : 0 < c) (cmod : c % 9 = 1) (cheaper : W c < W b)
    (lower : shortcutStep^[e] c = b)
    (upper : shortcutStep^[e] (9*c-1) = 9*b-1)
    (below : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9*b-1) := by
  have gate := below c cpos cmod cheaper
  have x := label inv e c; rw [lower] at x
  have y := label inv e (9*c-1); rw [upper] at y
  exact x.symm.trans (gate.trans y)

/-- The 46-step A example is an instance (kelvinleung contacts/fees). -/
theorem instanceA (E : ℕ→Prop) (L q : ℕ) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L)
      (DepthEightShieldPayments.ProofA.h q) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_,_,_,sm⟩ := DepthEightShieldContacts.A.shape q
  obtain ⟨lo,hi⟩ := DepthEightShieldContacts.A.floor q
  exact paid_of_unit_donor (DepthEightShieldPayments.ProofA.demand q).1 pos (by omega)
    (DepthEightShieldPayments.ProofA.fees E L q).1
    (DepthEightShieldPayments.ProofA.fees E L q).2.1 sm lo hi

/-- The 44-step B example is an instance. -/
theorem instanceB (E : ℕ→Prop) (L q : ℕ) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L)
      (DepthEightShieldPayments.ProofB.h q) := by
  obtain ⟨_,_,_,_,_,_,_,pos,five,_,_,_,sm⟩ := DepthEightShieldContacts.B.shape q
  obtain ⟨lo,hi⟩ := DepthEightShieldContacts.B.floor q
  exact paid_of_unit_donor (DepthEightShieldPayments.ProofB.demand q).1 pos (by omega)
    (DepthEightShieldPayments.ProofB.fees E L q).1
    (DepthEightShieldPayments.ProofB.fees E L q).2.1 sm lo hi

#print axioms paid_of_contact
#print axioms paid_of_unit_donor
#print axioms affine_bound
#print axioms paid_affine_family
#print axioms below_transfer
#print axioms instanceA
#print axioms instanceB
end CollatzConjecture.Row314AffineValidator
