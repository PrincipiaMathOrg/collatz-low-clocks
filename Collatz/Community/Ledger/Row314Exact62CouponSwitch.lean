import Collatz.Community.Ledger.Row314Exact62CouponCore
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BoardCrestTriple
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314Source4575Paid

namespace CollatzConjecture.Row314Exact62CouponSwitch

open Row314Exact62CouponCore
open Row314SmallerTransfers (Meets)
open Row314CommonRank (Paid parent)

set_option maxRecDepth 16000

/-- The same grant is affordable and reaches both recorded ports at this cofactor. -/
def At (mode : Mode) (t : ℕ) : Prop :=
  ∃ r m k : ℕ, t = r + m * k ∧ Grant r m mode

private theorem compose_meet {x y z : ℕ} (first : Meets x y) (second : Meets y z) :
    Meets x z := by
  obtain ⟨a,b,left⟩ := first
  obtain ⟨c,d,right⟩ := second
  refine ⟨c+a,b+d,?_⟩
  calc
    shortcutStep^[c+a] x = shortcutStep^[c+b] y := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, left]
    _ = shortcutStep^[b+c] y := by rw [Nat.add_comm c b]
    _ = shortcutStep^[b+d] z := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, right]

private theorem lower_contact (t : ℕ) : Meets (source t) (lower t) := by
  refine ⟨74,0,?_⟩
  change shortcutStep^[74] (source t) = lower t
  exact Row314AffineWordReplay.sound 74 _ _ _ _ (by decide +kernel) t

private theorem upper_contact (t : ℕ) : Meets (9 * source t - 1) (upper t) := by
  refine ⟨74,0,?_⟩
  change shortcutStep^[74] (9 * source t - 1) = upper t
  rw [show 9 * source t - 1 = 6083515736567872861144318145 + 10038636664090908488047263744 * t by unfold source; omega]
  exact Row314AffineWordReplay.sound 74 _ _ _ _ (by decide +kernel) t

theorem source_stock (t : ℕ) : stock (source t) = 2^65 * source t := by
  have address : source t = Row314Source4575Paid.source (1301396893 + 2147483648*t) := by
    unfold source Row314Source4575Paid.source
    omega
  rw [address]
  exact Row314Source4575Paid.source_stock _

private theorem switch (t : ℕ) :
    Meets (upper t) (receiver .contracted t) ∨ Meets (upper t) (receiver .expanded t) := by
  let y := receiver .contracted t
  have mid : 3*y+2 = upper t := by
    dsimp [y,receiver,upper]
    omega
  have high : 9*y+8 = receiver .expanded t := by
    dsimp [y,receiver,upper]
    omega
  have pair := Row314BoardCrestTriple.meets y
  rw [mid,high] at pair
  rcases pair with ⟨i,j,hit⟩ | right
  · exact Or.inl ⟨j,i,hit.symm⟩
  · exact Or.inr right

private theorem buy {h t : ℕ} (addr : parent h = source t)
    {mode : Mode} (ex : At mode t) (connect : Meets (upper t) (receiver mode t)) :
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  obtain ⟨r,m,k,eqn,grant⟩ := ex
  obtain ⟨d,pos,unit,lt,orient⟩ := grant k
  rw [←eqn,←source_stock,←addr] at lt
  rw [←eqn] at orient
  rcases orient with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · apply Or.inl
    refine Or.inr (Or.inr (Or.inl ⟨d,pos,unit,lt,?_,?_⟩))
    · rw [addr]
      exact compose_meet (lower_contact t) lo
    · rw [addr]
      exact compose_meet (compose_meet (upper_contact t) connect) hi
  · apply Or.inr
    refine ⟨d,pos,unit,lt,?_,?_⟩
    · rw [addr]
      exact compose_meet (lower_contact t) lo
    · rw [addr]
      exact compose_meet (compose_meet (upper_contact t) connect) hi

/-- A direct grant, or both adjacent upper-port choices, pays at the literal issuer price. -/
theorem funded_of_options {h t : ℕ} (addr : parent h = source t)
    (choice : At .direct t ∨ (At .contracted t ∧ At .expanded t)) :
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  rcases choice with direct | ⟨contracted,expanded⟩
  · exact buy addr direct ⟨0,0,rfl⟩
  · rcases switch t with lo | hi
    · exact buy addr contracted lo
    · exact buy addr expanded hi

#print axioms funded_of_options
end CollatzConjecture.Row314Exact62CouponSwitch
