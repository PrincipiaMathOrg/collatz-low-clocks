import Collatz.Community.Ledger.BankOriginalPurchases
import Collatz.Community.Ledger.Row314CommonRank

/-!
# The Row314 callback hypotheses carry no ternary information on the five wallets

On the five `BankOriginalPurchases` buyer families every buyer is `≡ 9010 mod 9216`.
That residue alone decides `Row314SeedContraction.Live314`, so the guard holds for
every owner index `z`. Separately, the rank hypothesis `Below` can be discharged by
the trivial invariant predicate, so any consequence of the Frontier hypotheses that
holds uniformly in `P` is already a consequence of `Guard ∧ ¬Paid`.
-/

namespace CollatzConjecture.FiveWalletGuardFree
open BankOriginalPurchases

/-- Every buyer of the five families lies in the class `9010 mod 9216`. -/
theorem buyer_mod (i : Fin 5) (z : ℕ) : buyer (families i) z % 9216 = 9010 := by
  fin_cases i <;> simp [buyer, families] <;> omega

theorem parent_eq {B : ℕ} (hB : B % 9216 = 9010) :
    Row314CommonRank.parent ((B - 82) / 288) = B := by
  unfold Row314CommonRank.parent
  omega

/-- The residue `9010 mod 9216` forces the Row314 guard. -/
theorem live_of_mod {B : ℕ} (hB : B % 9216 = 9010) :
    Row314SeedContraction.Live314 ((B - 82) / 288) := by
  unfold Row314SeedContraction.Live314 Row314SeedContraction.parent
  rintro (h | h | ⟨g, w, e, -⟩)
  · rw [show (2:ℕ)^6 = 64 by norm_num] at h
    omega
  · rw [show (2:ℕ)^7 = 128 by norm_num] at h
    omega
  · rw [show (4:ℕ)^(g+11) = 256 * (16384 * 4^g) by rw [pow_add]; norm_num; ring] at e
    have e' : 3 * (82 + 288 * ((B - 82) / 288)) = 278 + 4194304 * (4^g * w) := by
      rw [e]; ring
    generalize 4^g * w = X at e'
    omega

/-- The guard holds at every owner index of every family. -/
theorem guard (i : Fin 5) (z : ℕ) :
    Row314SeedContraction.Live314 ((buyer (families i) z - 82) / 288) ∧
    Row314CommonRank.parent ((buyer (families i) z - 82) / 288) = buyer (families i) z :=
  ⟨live_of_mod (buyer_mod i z), parent_eq (buyer_mod i z)⟩

/-- `Below` is free: whatever follows from the Frontier hypotheses for every
shortcut-invariant `P` already follows from the guard and `¬Paid`. -/
theorem below_free {W : ℕ → ℕ} {h : ℕ} {Φ : Prop}
    (H : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Guard h → ¬ Row314CommonRank.Paid W h →
      Row314CommonRank.Below W P (Row314CommonRank.parent h) → Φ)
    (g : Row314CommonRank.Guard h) (np : ¬ Row314CommonRank.Paid W h) : Φ :=
  H (fun _ => True) (fun _ => Iff.rfl) g np (fun _ _ _ _ => Iff.rfl)

/-- On the five families: any consequence of the Frontier hypotheses, uniform in `P`,
is a consequence of `¬Paid` alone. -/
theorem only_paid (i : Fin 5) (z : ℕ) {W : ℕ → ℕ} {Φ : Prop}
    (H : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Guard ((buyer (families i) z - 82) / 288) →
      ¬ Row314CommonRank.Paid W ((buyer (families i) z - 82) / 288) →
      Row314CommonRank.Below W P (buyer (families i) z) → Φ)
    (np : ¬ Row314CommonRank.Paid W ((buyer (families i) z - 82) / 288)) : Φ := by
  obtain ⟨g, pe⟩ := guard i z
  exact below_free (h := (buyer (families i) z - 82) / 288) (fun P inv g np b => H P inv g np (pe ▸ b)) g np

#print axioms guard
#print axioms below_free
#print axioms only_paid
end CollatzConjecture.FiveWalletGuardFree
