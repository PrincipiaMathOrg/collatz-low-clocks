import Collatz.Community.Ledger.ThreeRow224Height22
import Collatz.Community.Ledger.ThreeRow224Height23
import Collatz.Community.Ledger.ThreeRow224Height24
import Collatz.Community.Ledger.ThreeRow224Height25
import Collatz.Community.Ledger.ThreeRow224Height26
import Collatz.Community.Ledger.ThreeRow224Height27

/-! # Row 224 at the original Three wallet: every height from 22 on

One statement for the transfer graph of the three bottom rows: a row-224 parent `B = 244 + 288k`
with `2^22 ∣ 56 + 72k` has its callback from `TriplingAgreementBelowWith rank P B` at the original
`TriplingNineStackedThree` rank. Heights 3 to 21 are not covered (height 20 has its own file,
height 21 is open). -/

namespace CollatzConjecture.ThreeRow224From22
open CollatzConjecture.TriplingNineStackedThree

/-- **Row 224 at the original wallet, every height `j ≥ 22`.** If `2^22` divides `56 + 72k`, the callback at
`244 + 288k` follows from `TriplingAgreementBelowWith rank P (244 + 288k)`. Exact heights 22 to 26 use the
dyadic covers of `ThreeRow224Height22` to `ThreeRow224Height26`; height 27 and above is
`ThreeRow224Height27.q224_height27`. -/
theorem q224_from22 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k t : ℕ)
    (h : 56 + 72*k = 2^22*t) (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  rcases Nat.mod_two_eq_zero_or_one t with e0 | e0
  swap
  · exact ThreeRow224Height22.q224_height22 hp k t e0 h below
  obtain ⟨t1, rfl⟩ : ∃ t1, t = 2*t1 := ⟨t/2, by clear h below; omega⟩
  have h1 : 56 + 72*k = 2^23*t1 := by rw [h]; ring
  clear h e0
  rcases Nat.mod_two_eq_zero_or_one t1 with e1 | e1
  swap
  · exact ThreeRow224Height23.q224_height23 hp k t1 e1 h1 below
  obtain ⟨t2, rfl⟩ : ∃ t2, t1 = 2*t2 := ⟨t1/2, by clear h1 below; omega⟩
  have h2 : 56 + 72*k = 2^24*t2 := by rw [h1]; ring
  clear h1 e1
  rcases Nat.mod_two_eq_zero_or_one t2 with e2 | e2
  swap
  · exact ThreeRow224Height24.q224_height24 hp k t2 e2 h2 below
  obtain ⟨t3, rfl⟩ : ∃ t3, t2 = 2*t3 := ⟨t2/2, by clear h2 below; omega⟩
  have h3 : 56 + 72*k = 2^25*t3 := by rw [h2]; ring
  clear h2 e2
  rcases Nat.mod_two_eq_zero_or_one t3 with e3 | e3
  swap
  · exact ThreeRow224Height25.q224_height25 hp k t3 e3 h3 below
  obtain ⟨t4, rfl⟩ : ∃ t4, t3 = 2*t4 := ⟨t3/2, by clear h3 below; omega⟩
  have h4 : 56 + 72*k = 2^26*t4 := by rw [h3]; ring
  clear h3 e3
  rcases Nat.mod_two_eq_zero_or_one t4 with e4 | e4
  swap
  · exact ThreeRow224Height26.q224_height26 hp k t4 e4 h4 below
  obtain ⟨t5, rfl⟩ : ∃ t5, t4 = 2*t5 := ⟨t4/2, by clear h4 below; omega⟩
  have h5 : 56 + 72*k = 2^27*t5 := by rw [h4]; ring
  clear h4 e4
  exact ThreeRow224Height27.q224_height27 hp k 27 t5 (le_refl 27) h5 below

end CollatzConjecture.ThreeRow224From22
