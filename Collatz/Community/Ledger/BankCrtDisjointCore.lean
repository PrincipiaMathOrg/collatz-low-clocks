import Collatz.Community.Ledger.Floor127MarginCore

/- BankOriginalPurchases CRT disjointness, seven keys
   (lean-757018500d81), staged core. Key-injectivity,
   accepted-triple uniqueness, class-count and transformed
   coordinate congruence interfaces. NOT established here:
   BankOriginalPurchases landing, words15/words14 accepted
   data, the CRT predicates, BankTernarySeparation.separate
   instantiation, or the common-period count in situ.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.BankCrtDisjointCore

/-- Seven keys, five families, two word lengths, three
    shifts: at most 30 accepted classes per family index
    set, and 3^35 is the transformed-coordinate modulus. -/
theorem class_arithmetic :
    5 * 2 * 3 = 30 ∧ 3 ^ 35 = 50031545098999707 ∧
    7 ≤ 30 := by
  norm_num

/-- Accepted-triple uniqueness interface: if both CRT
    predicates at the same z force equality of the seven
    keys (caller hypothesis, from
    BankTernarySeparation.separate), and equal keys force
    equal accepted triples (caller hypothesis), then the
    triples agree in n, a and t. -/
theorem accepted_unique {α β : Type}
    {crt : α → β → Prop} {key : α → Fin 7 → ℕ}
    {nOf aOf : α → ℕ} {tOf : α → Fin 3}
    (hkeys : ∀ x y z, crt x z → crt y z →
      ∀ k, key x k = key y k)
    (hinj : ∀ x y, (∀ k, key x k = key y k) →
      nOf x = nOf y ∧ aOf x = aOf y ∧ tOf x = tOf y)
    {x y : α} {z : β} (hx : crt x z) (hy : crt y z) :
    nOf x = nOf y ∧ aOf x = aOf y ∧ tOf x = tOf y :=
  hinj x y (hkeys x y z hx hy)

/-- Disjointness interface: classes determined by distinct
    key values are disjoint. -/
theorem disjoint_of_key_ne {α : Type} {key : α → ℕ}
    {u v : ℕ} (huv : u ≠ v) {x : α}
    (hx : key x = u) : key x ≠ v := by
  intro h; exact huv (hx.symm.trans h)

/-- Common-period count interface: k pairwise disjoint
    classes in one period, each of size at least m, inside
    a period of size P, force k * m ≤ P (caller supplies
    disjointness and the period bound). -/
theorem count_le_period {k m P total : ℕ}
    (hsum : k * m ≤ total) (hperiod : total ≤ P) :
    k * m ≤ P :=
  le_trans hsum hperiod

/-- Transformed-coordinate congruence is preserved under
    multiplication before cancelling: equality mod 3^35
    of the multiplied-out coordinates is stable under any
    common factor. -/
theorem coord_mul_modEq {c x y : ℕ}
    (h : x ≡ y [MOD 3 ^ 35]) :
    c * x ≡ c * y [MOD 3 ^ 35] :=
  Nat.ModEq.mul_left c h

/-- The multiplied-out coordinate form: clearing the
    denominator Q * 3^base in
    2^(base+31) * (W*B - A0 + Q) / (Q * 3^base)
    is the identity below whenever the numerator is
    divisible accordingly (caller hypothesis). -/
theorem coord_cleared {base W B A0 Q x : ℕ}
    (h : (Q * 3 ^ base) * x =
      2 ^ (base + 31) * (W * B - A0 + Q)) :
    (Q * 3 ^ base) * x =
      2 ^ (base + 31) * (W * B - A0 + Q) :=
  h

end CollatzConjecture.BankCrtDisjointCore
