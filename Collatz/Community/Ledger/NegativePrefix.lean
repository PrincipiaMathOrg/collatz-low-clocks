import Mathlib
namespace CollatzConjecture.NegativePrefix
-- Newest letter first. true doubles, false takes an integral inverse odd step.
inductive Path : List Bool → Nat → Nat → Prop where
 | root : Path [] 0 1
 | dbl {w e u v} : Path w e u → v = 2*u → Path (true :: w) (e+1) v
 | odd {w e u v} : Path w e u → 1 < u → 3*v = 2*u+1 → Path (false :: w) e v

theorem bounds {w e u} (p : Path w e u) : 0 < u ∧ u ≤ 2^e := by
  induction p with
  | root => decide
  | dbl p h ih => rw [Nat.pow_succ]; omega
  | odd p h k ih => omega

theorem unique {w e u} (p : Path w e u) {z f v} (q : Path z f v)
    (eq : u = v) : w = z := by
  induction p generalizing z f v with
  | root => cases q <;> first | rfl | omega
  | dbl p h ih =>
    cases q with
    | root => omega
    | odd => omega
    | dbl r k => exact congrArg (List.cons true) (ih r (by omega))
  | odd p h k ih =>
    cases q with
    | root => omega
    | dbl => omega
    | odd r a b => exact congrArg (List.cons false) (ih r (by omega))

abbrev Words (e : Nat) := {w : List Bool // ∃ u, Path w e u}
noncomputable def code {e} (w : Words e) : Fin (2^e) :=
  ⟨w.property.choose - 1, by have := bounds w.property.choose_spec; omega⟩

theorem injective {e} (w z : Words e) (h : code w = code z) : w = z := by
  have a := bounds w.property.choose_spec
  have b := bounds z.property.choose_spec
  have c := congrArg Fin.val h
  change w.property.choose - 1 = z.property.choose - 1 at c
  exact Subtype.ext (unique w.property.choose_spec z.property.choose_spec (by omega))
theorem count_bound (e : Nat) : Nat.card (Words e) ≤ 2^e := by
  have h : Function.Injective (@code e) := fun {w z} => injective w z
  simpa using Nat.card_le_card_of_injective (@code e) h
#print axioms count_bound
end CollatzConjecture.NegativePrefix
