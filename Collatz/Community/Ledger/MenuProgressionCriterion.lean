import Mathlib

/-!
# MenuProgressionCriterion

Abstract menu-progression criterion and AP-free countermodels from
findings note n-3ed89e4d16 (prior local formalization n-124a33f714 by
ryansandford, here landed): a diagonal menu progression in `U : Set ℕ`
is a finite menu `h s : Fin n → ℕ` with positive slopes `s i > 0` and
step `b > 0` such that every diagonal point `h i + s i * (a + b * t)`
lies in `U`. A menu-payment hypothesis (every reparameterized menu has
a diagonal point outside `U`) therefore excludes diagonal progressions
in `U`; finite sets contain no infinite arithmetic progression, let
alone a diagonal one; powers of two contain no 3-term arithmetic
progression; and translation invariance `U + D ⊆ U` promotes one
diagonal point to a full diagonal progression with the common-multiple
step `Δ = D * ∏ i, s i` in place of the lcm formulation of
n-3ed89e4d16 §5.

Remainder, stated exactly: identification of `U` with the actual
Source/Remaining unpaid set at the original tariff, Kelvin's
finite-menu payment theorem itself (n-4f0ac56bb9), and any arithmetic
theorem forcing a diagonal progression (or excluding AP-free unpaid
sets) for a genuine obstruction are not proved here. Both row-314
callbacks and ChartAsk remain open.
-/

namespace CollatzConjecture.MenuProgressionCriterion

/-- A diagonal menu progression in `U`: positive slopes, `b > 0`, and
every diagonal point `h i + s i * (a + b * t)` lies in `U`. -/
def DiagonalMenuProgression {n : ℕ} (U : Set ℕ) (h s : Fin n → ℕ) (a b : ℕ) :
    Prop :=
  (∀ i, 0 < s i) ∧ 0 < b ∧ ∀ i t, h i + s i * (a + b * t) ∈ U

/-- Abstract menu payment: every (reparameterized) nonempty finite
positive-slope menu has a diagonal point outside `U`. -/
def MenuPayment (U : Set ℕ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (h s : Fin n → ℕ), (∀ i, 0 < s i) →
    ∀ (a b : ℕ), 0 < b → ∃ a' b' : ℕ, 0 < b' ∧
      ∃ i t, (h i + s i * a) + (s i * b) * (a' + b' * t) ∉ U

/-- Menu payment excludes a diagonal menu progression in `U`. -/
theorem no_diagonal_of_menu_payment {n : ℕ} (hn : 0 < n) {U : Set ℕ}
    (hpay : MenuPayment U) {h s : Fin n → ℕ} {a b : ℕ}
    (hd : DiagonalMenuProgression U h s a b) : False := by
  obtain ⟨hs, hb, hmem⟩ := hd
  obtain ⟨a', b', -, i, t, hi⟩ := hpay hn h s hs a b hb
  apply hi
  have h1 := hmem i (a' + b' * t)
  rwa [show h i + s i * (a + b * (a' + b' * t)) =
      (h i + s i * a) + (s i * b) * (a' + b' * t) from by ring] at h1

/-- Contrapositive form: a diagonal menu progression in `U` refutes
menu payment for `U`. -/
theorem not_menu_payment_of_diagonal {n : ℕ} (hn : 0 < n) {U : Set ℕ}
    {h s : Fin n → ℕ} {a b : ℕ} (hd : DiagonalMenuProgression U h s a b) :
    ¬ MenuPayment U :=
  fun hpay => no_diagonal_of_menu_payment hn hpay hd

/-- Powers of two contain no 3-term arithmetic progression. -/
theorem pow_two_no_three_term_ap {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    2 ^ x + 2 ^ z ≠ 2 * 2 ^ y := by
  intro h
  have h1 : (2 : ℕ) ^ (z - x) * 2 ^ x = 2 ^ z := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt (hxy.trans hyz))]
  have h3 : (2 : ℕ) ^ (y + 1 - x) * 2 ^ x = 2 * 2 ^ y := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : x ≤ y + 1)]
    exact pow_succ' 2 y
  have h2 : (1 + 2 ^ (z - x)) * 2 ^ x = 2 ^ (y + 1 - x) * 2 ^ x := by
    calc (1 + 2 ^ (z - x)) * 2 ^ x = 2 ^ x + 2 ^ z := by
          rw [add_mul, one_mul, h1]
      _ = 2 * 2 ^ y := h
      _ = 2 ^ (y + 1 - x) * 2 ^ x := h3.symm
  have hpos : 0 < (2 : ℕ) ^ x := pow_pos (by norm_num) x
  have h4 : 1 + 2 ^ (z - x) = 2 ^ (y + 1 - x) := Nat.mul_right_cancel hpos h2
  have hle : (2 : ℕ) ^ (y + 1 - x) ≤ 2 ^ (z - x) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-- A finite set contains no full infinite arithmetic progression. -/
theorem not_infinite_ap_of_finite {U : Set ℕ} (hU : U.Finite) {a b : ℕ}
    (hb : 0 < b) : ¬ ∀ t, a + b * t ∈ U := by
  intro hmem
  have hmono : StrictMono fun t : ℕ => a + b * t := by
    apply strictMono_nat_of_lt_succ
    intro t
    show a + b * t < a + b * (t + 1)
    have h1 : a + b * (t + 1) = a + b * t + b := by ring
    omega
  have hinj : Function.Injective fun t : ℕ => a + b * t := hmono.injective
  have hrange : Set.range (fun t : ℕ => a + b * t) ⊆ U :=
    Set.range_subset_iff.mpr hmem
  have hinf : (Set.range fun t : ℕ => a + b * t).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf.not_finite (hU.subset hrange)

/-- A finite set contains no diagonal menu progression. -/
theorem no_diagonal_of_finite {n : ℕ} (hn : 0 < n) {U : Set ℕ} (hU : U.Finite)
    {h s : Fin n → ℕ} {a b : ℕ} (hd : DiagonalMenuProgression U h s a b) :
    False := by
  obtain ⟨hs, hb, hmem⟩ := hd
  have hb' : 0 < s ⟨0, hn⟩ * b := Nat.mul_pos (hs _) hb
  have hmem' : ∀ t, (h ⟨0, hn⟩ + s ⟨0, hn⟩ * a) + (s ⟨0, hn⟩ * b) * t ∈ U := by
    intro t
    have h1 := hmem ⟨0, hn⟩ t
    rwa [show h ⟨0, hn⟩ + s ⟨0, hn⟩ * (a + b * t) =
        (h ⟨0, hn⟩ + s ⟨0, hn⟩ * a) + (s ⟨0, hn⟩ * b) * t from by ring] at h1
  exact not_infinite_ap_of_finite hU hb' hmem'

/-- Translation invariance iterated: `x ∈ U` implies `x + k * D ∈ U`
for every `k`. -/
theorem mem_add_mul_of_translation {U : Set ℕ} {D : ℕ}
    (hD : ∀ x ∈ U, x + D ∈ U) {x : ℕ} (hx : x ∈ U) (k : ℕ) :
    x + k * D ∈ U := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
      have heq : x + (k + 1) * D = (x + k * D) + D := by ring
      rw [heq]
      exact hD _ ih

/-- Translation invariance promotes one diagonal point to a full
diagonal progression, with common-multiple step `Δ = D * ∏ i, s i`
(each `s i * Δ` is a multiple of `D`). -/
theorem diagonal_of_translation {n : ℕ} {U : Set ℕ} {D : ℕ} (hDpos : 0 < D)
    (hD : ∀ x ∈ U, x + D ∈ U) {h s : Fin n → ℕ} {a b t0 : ℕ}
    (hpt : ∀ i, h i + s i * (a + b * t0) ∈ U) (hb : 0 < b)
    (hs : ∀ i, 0 < s i) :
    DiagonalMenuProgression U h s (a + b * t0) (b * (D * ∏ j : Fin n, s j)) := by
  have hprodpos : 0 < ∏ j : Fin n, s j :=
    Finset.prod_pos (fun j _ => hs j)
  refine ⟨hs, Nat.mul_pos hb (Nat.mul_pos hDpos hprodpos), fun i t => ?_⟩
  have hmem := mem_add_mul_of_translation hD (hpt i) (s i * b * t * ∏ j : Fin n, s j)
  rwa [show h i + s i * ((a + b * t0) + (b * (D * ∏ j : Fin n, s j)) * t) =
      (h i + s i * (a + b * t0)) + (s i * b * t * ∏ j : Fin n, s j) * D from by ring]

end CollatzConjecture.MenuProgressionCriterion
