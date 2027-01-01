import Collatz.Community.Ledger.Row314Exact31SixteenSigns

namespace CollatzConjecture.Row314Exact31SixteenSignsClient
open Row314Exact31ThirdCharge (buyer lower upper)
open Row314Exact31PriceDispatch (positive compatible Chart)
open Row314Exact31SixteenSigns (seen known signs read16 compression)

abbrev seen8 (t r : ℕ) :=
  Row314CofactorCharge.reading 4036138705162619529490 39 21 r 3 0 (buyer t)

theorem read8 (t r : ℕ) : seen8 t r ↔ ∃ j : ℕ, t = r+8*j := by
  simpa only [seen8,buyer,Row314CofactorCharge.stride,pow_zero,mul_one,
    show (2 : ℕ)^39 * 3^21 = 5750639988671212683264 by norm_num,
    show (2 : ℕ)^3 = 8 by norm_num] using
    Row314CofactorCharge.decode 4036138705162619529490 39 21 t r 3 0

def Observed (t r : ℕ) : Prop :=
  (r < 16 ∧ seen t r) ∨ (r < 8 ∧ seen8 t r ∧ known r = known (r+8))

theorem recovered {t r : ℕ} (obs : Observed t r) :
    signs t r = (positive (lower t), positive (upper t)) := by
  rcases obs with ⟨sm,hit⟩ | ⟨sm,hit,eqn⟩
  · exact compression sm hit
  obtain ⟨j,hj⟩ := (read8 t r).mp hit
  by_cases even : j%2=0
  · apply compression (by omega)
    exact (read16 t r).mpr ⟨j/2,by omega⟩
  · have full : seen t (r+8) := (read16 t (r+8)).mpr ⟨j/2,by omega⟩
    have h := compression (show r+8<16 by omega) full
    unfold signs at h ⊢
    rw [eqn]
    exact h

/-- An authenticated chart selected by the dyadic and ternary coefficient readings
gives the original wallet comparison on the native one-ninth family. -/
theorem one_ninth (j r : ℕ) (obs : Observed (1+9*j) r)
    {lo hi : Row314Exact31PriceDispatch.Move} (chart : Chart (1+9*j) lo hi)
    (ls : compatible lo (signs (1+9*j) r).1) (us : compatible hi (signs (1+9*j) r).2)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1+9*j))) :
    ThreeLowPairRank.Q P (buyer (1+9*j)) := by
  rw [recovered obs] at ls us
  exact Row314Exact31ChargeBuyer.original_of_witness (1+9*j)
    (Row314Exact31PriceDispatch.witness chart ls us) inv prior

#print axioms read8
#print axioms recovered
#print axioms one_ninth
end CollatzConjecture.Row314Exact31SixteenSignsClient
