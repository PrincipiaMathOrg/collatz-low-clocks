import Collatz.Community.Ledger.MenuLowerBoundCore

/- Multi-seed lower bounds of three and four
   distinct original ray-40 helpers
   (lean-2c691af753c0), second staged slice.
   Seed-class arithmetic at z = 11000161 and
   radius/menu cardinality bookkeeping. NOT
   established here: the eight grade graphs, the
   first 64 physical seeds, distinctness of helpers
   at z, or that no small menu suffices.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.MenuSeedClassCore

/-- Seed residues: z = 11000161 is odd, 1 mod 8,
    33 mod 64, 97 mod 256. -/
theorem seed_residues :
    Odd 11000161 ∧ 11000161 % 8 = 1 ∧
      11000161 % 64 = 33 ∧ 11000161 % 256 = 97 := by
  refine ⟨⟨5500080, by norm_num⟩, by norm_num,
    by norm_num, by norm_num⟩

/-- Seed classes: z + 2^30 t and z + 2^28 t are
    constant mod 2^28 resp. mod 2^30 in the
    appropriate direction: the depth-30 class is
    contained in the depth-28 class, since
    2^30 t = 2^28 * (4t). Distinct parameters give
    distinct seeds in each class. -/
theorem seed_classes (t : ℕ) :
    11000161 + 2 ^ 30 * t = 11000161 + 2 ^ 28 * (4 * t) ∧
      (11000161 + 2 ^ 28 * t) % 2 ^ 28 =
        11000161 % 2 ^ 28 := by
  constructor
  · ring
  · rw [Nat.add_mul_mod_self_left]

theorem seed_injective {t₁ t₂ : ℕ}
    (h : 11000161 + 2 ^ 28 * t₁ =
      11000161 + 2 ^ 28 * t₂) : t₁ = t₂ := by
  have h28 : (0 : ℕ) < 2 ^ 28 := by norm_num
  have := Nat.add_left_cancel h
  exact Nat.mul_left_cancel h28 this

/-- Menu cardinality bookkeeping: no menu of
    cardinality <= 2 suffices is the statement that
    every sufficient menu has cardinality >= 3;
    likewise <= 3 versus >= 4. The depth-28 bound
    (four helpers) is stronger than the depth-30
    bound (three) as a cardinality statement.
    Whether the bounds hold at z is NOT proved. -/
theorem menu_cardinality {n : ℕ} :
    (¬ n ≤ 2 ↔ 3 ≤ n) ∧ (¬ n ≤ 3 ↔ 4 ≤ n) ∧
      (4 ≤ n → 3 ≤ n) := by
  refine ⟨by omega, by omega, fun h => by omega⟩

/-- Radius bookkeeping: depths 23, 28, 30 are
    ordered, 2^28 divides 2^30 with quotient 4,
    and the 5135-entry menu and 64-seed parent
    counts satisfy 64 < 5135. -/
theorem radius_bookkeeping :
    (23 : ℕ) < 28 ∧ 28 < 30 ∧
      2 ^ 30 = 4 * 2 ^ 28 ∧ 64 < 5135 := by
  refine ⟨by norm_num, by norm_num, by ring, by norm_num⟩

/-- Composition interface: seed-class arithmetic
    plus grade-graph distinctness giving the menu
    lower bounds, as caller hypotheses. The grade
    graphs and distinctness are NOT proved here. -/
theorem menu_package {seed graphs bound : Prop}
    (hs : seed) (hg : seed → graphs)
    (hb : graphs → bound) : bound :=
  hb (hg hs)

end CollatzConjecture.MenuSeedClassCore
