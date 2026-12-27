import Mathlib.Tactic

namespace CollatzConjecture
namespace SideDoorGlue

/-- Side-door glue: with T^j n = y (as values), the itinerary
identity for m (2^e * (T^e m) = 3^d * m + s), and
2^e * y = 3^d * m + s, we get T^j n = T^e m; with 0 < m < n this
is the MeetsSmaller data.  T, itinerary identity and MeetsSmaller
conversion are explicit inputs. -/
theorem meetsSmaller_of_sideDoorGlue
    {T : Nat → Nat} {MeetsSmaller : Nat → Prop}
    {n m y e d s j : Nat}
    (hmn : m < n) (hm : 0 < m)
    (hy : T^[j] n = y)
    (hiden : 2 ^ e * (T^[e] m) = 3 ^ d * m + s)
    (hside : 2 ^ e * y = 3 ^ d * m + s)
    (hconv : ∀ a b : Nat, 0 < b → b < a →
      (∃ i k : Nat, T^[i] a = T^[k] b) → MeetsSmaller a) :
    MeetsSmaller n := by
  have hpos : 0 < 2 ^ e := pow_pos (by norm_num) e
  have heq : T^[j] n = T^[e] m := by
    rw [hy]
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [hside, hiden])
  exact hconv n m hm hmn ⟨j, e, heq⟩

/-- Quotient form: from 0 < 2^e*y - s < 3^d*n, divisibility, and
the itinerary identity for m := (2^e*y - s)/3^d, derive
MeetsSmaller n. -/
theorem meetsSmaller_of_sideDoorQuotient
    {T : Nat → Nat} {MeetsSmaller : Nat → Prop}
    {n y e d s j : Nat}
    (hy : T^[j] n = y)
    (h1 : 0 < 2 ^ e * y - s)
    (h2 : 2 ^ e * y - s < 3 ^ d * n)
    (hdvd : 3 ^ d ∣ 2 ^ e * y - s)
    (hiden : 2 ^ e * (T^[e] ((2 ^ e * y - s) / 3 ^ d)) =
      3 ^ d * ((2 ^ e * y - s) / 3 ^ d) + s)
    (hconv : ∀ a b : Nat, 0 < b → b < a →
      (∃ i k : Nat, T^[i] a = T^[k] b) → MeetsSmaller a) :
    MeetsSmaller n := by
  set m := (2 ^ e * y - s) / 3 ^ d with hmdef
  have h3 : 0 < 3 ^ d := pow_pos (by norm_num) d
  have hmul : 3 ^ d * m = 2 ^ e * y - s := Nat.mul_div_cancel' hdvd
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hmul; simp at hmul; omega
    · exact h
  have hmn : m < n := by
    by_contra hle
    push_neg at hle
    have := Nat.mul_le_mul_left (3 ^ d) hle
    omega
  have hsle : s ≤ 2 ^ e * y := by omega
  have hside : 2 ^ e * y = 3 ^ d * m + s := by omega
  exact meetsSmaller_of_sideDoorGlue hmn hmpos hy hiden hside hconv

end SideDoorGlue
end CollatzConjecture
