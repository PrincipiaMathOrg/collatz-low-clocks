import Collatz.Community.Ledger.Row314RawSourceOddMeetings
import Collatz.Community.Ledger.Row314Shared54Floor000

/-!
# Original buyers settled below the odd runs 33 to 65

For each of the 17 odd guards of `Row314Raw53Original6696.guards` from run 33 and each of the 28
entries of `Row314RawSourceUniversal.entries`, every lift `j = j0 + 2 ^ (d + 26) * t` of the listed
native offset has a donor on the `wallet0` progression, priced by `Row314Shared54Coupons.wallet0`,
that meets both physical heads.  `odd_price` concludes `ThreeLowPairRank.Q P (signedBuyer g j)` from
an arbitrary invariant and the genuine `Below` at that buyer, through
`Row314RunOneSourceOriginalClient.consume`, `funded_of_witness`, `selected_stock` and
`Row314Raw53Original6696.same_buyer`.
-/

namespace CollatzConjecture.Row314RawSourceOddPrice

open Row314RawSourceUniversal (Entry entries)
open Row314RawSourceOddMeetings (pairs lift wallet odd_meetings)
open Row314RunOneSourceOriginalClient (Witness consume funded_of_witness selected_stock)
open Row314Shared54Coupons (wallet0)
open Row314CommonRank (Below)
open Row314DirectAffineCoupons (val)
open Row314RegisteredCarryCharts (source)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)

/-- The donor of one lift is a literal original-stock witness for the actual source. -/
theorem odd_witness (g : Guard) (hg : g ∈ guards) (odd : g.nativeRow.1 % 2 = 1)
    (large : 33 ≤ g.nativeRow.1) (q : Entry) (hq : q ∈ entries) :
    ∃ j0, (g.nativeRow.1, q, j0) ∈ pairs ∧ ∀ t,
      Witness (273737926450 + 990677827584 * raw g.nativeRow (lift q j0 t)) := by
  obtain ⟨j0, w, u, member, meet⟩ := odd_meetings g hg odd large q hq
  refine ⟨j0, member, ?_⟩
  intro t
  obtain ⟨price, images⟩ := meet t
  have onWallet : wallet w u t = 454445362 + 603979776 * (w + u * t) := rfl
  refine ⟨wallet w u t, by rw [onWallet]; omega, by rw [onWallet]; omega, ?_, ?_⟩
  · exact lt_of_eq_of_lt (wallet0 (w + u * t)) price
  · cases side : q.crossed
    · rw [side] at images
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at images
      exact Or.inl ⟨⟨_, 0, images.1⟩, ⟨_, 0, images.2⟩⟩
    · rw [side] at images
      simp only [↓reduceIte, Prod.mk.injEq] at images
      exact Or.inr ⟨⟨_, 0, images.1⟩, ⟨_, 0, images.2⟩⟩

/-- Every lift of every pair settles its original buyer, under an arbitrary invariant and the genuine
`Below` at that buyer. -/
theorem odd_price (g : Guard) (hg : g ∈ guards) (odd : g.nativeRow.1 % 2 = 1)
    (large : 33 ≤ g.nativeRow.1) (q : Entry) (hq : q ∈ entries) :
    ∃ j0, (g.nativeRow.1, q, j0) ∈ pairs ∧ ∀ (t : ℕ) {P : ℕ → Prop},
      (∀ x, P x ↔ P (shortcutStep x)) →
      Below Row314CriticalOriginal.old P (signedBuyer g (lift q j0 t)) →
      ThreeLowPairRank.Q P (signedBuyer g (lift q j0 t)) := by
  obtain ⟨j0, member, offer⟩ := odd_witness g hg odd large q hq
  refine ⟨j0, member, ?_⟩
  intro t P inv prior
  rw [same_buyer g hg] at prior ⊢
  refine consume (321148848 + 1162261467 * raw g.nativeRow (lift q j0 t)) ?_ inv prior
  intro h s atSource phase
  have same : s = raw g.nativeRow (lift q j0 t) := by omega
  subst same
  exact funded_of_witness atSource (selected_stock _) (offer t)

#print axioms odd_price
#print axioms odd_witness

end CollatzConjecture.Row314RawSourceOddPrice
