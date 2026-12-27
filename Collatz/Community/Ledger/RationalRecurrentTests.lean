import Mathlib

/-!
# Recurrent finite checks and rational addresses (abstract core)

Part lean-3941e1f1cb66, from findings note n-126c47eb8b (building on Kelvin's recurrent
tests n-a007521779 and on n-f7bd6cb87d). Abstract statements; no `ℤ₂` library needed.

1. `periodic_affine_eq` : if `2^L ≠ 3^o` and `α = (3^o α + C)/2^L` over `ℚ`, then
   `α = C / (2^L - 3^o)`. `tau_rational_of_affine` : if `α = (3^o' (a + s τ) + C')/2^m`
   with `α, a, s, C'` rational, `s ≠ 0`, then `τ` is rational.
2. `connected_by_bound` : ports `i : ι` carry centres `centre h i` and slopes `slope h i` at
   each depth `h`; contact at depth `h` means equal centre and equal slope, it persists to
   deeper levels; centres are `L`-periodic from depth `H` on (`L ≥ 1`), and once two centres
   agree the equality of their slopes does not depend on the depth. Then two buyers that are
   connected at some depth (through contacts and fixed helper edges) are connected at depth
   `H + L - 1`. So connectivity is decided by one finite check.
3. `slope_ne_of_incompatible` : if no `a b` give `u * 3^a = u' * 3^b`, slopes `u * 3^o`,
   `u' * 3^o'` are never equal.

This does not claim that rational tests detect every failure (`F_S ∩ ℚ ≠ ∅`); see
lean-2efcaf395dd1.
-/

namespace RationalRecurrentTests

/-! ## 1. Periodic affine equations force rational addresses -/

theorem periodic_affine_eq {L o : ℕ} {C α : ℚ} (hne : (2 : ℚ) ^ L ≠ 3 ^ o)
    (h : α = (3 ^ o * α + C) / 2 ^ L) : α = C / (2 ^ L - 3 ^ o) := by
  have h2 : (2 : ℚ) ^ L ≠ 0 := pow_ne_zero _ two_ne_zero
  have hd : (2 : ℚ) ^ L - 3 ^ o ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hd]
  rw [eq_div_iff h2] at h
  linear_combination h

/-- The solved form of an affine address. -/
theorem tau_eq_of_affine {K : Type*} [Field K] {m o : ℕ} {α a s τ C : K} (hs : s ≠ 0)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (h : α = (3 ^ o * (a + s * τ) + C) / 2 ^ m) :
    τ = ((2 ^ m * α - C) / 3 ^ o - a) / s := by
  have h2m : (2 : K) ^ m ≠ 0 := pow_ne_zero _ h2
  have h3o : (3 : K) ^ o ≠ 0 := pow_ne_zero _ h3
  rw [eq_div_iff h2m] at h
  rw [eq_div_iff hs, eq_sub_iff_add_eq, eq_div_iff h3o]
  linear_combination -h

/-- A real address solving a rational affine equation is rational. -/
theorem tau_rational_of_affine {m o : ℕ} {α a s C : ℚ} {τ : ℝ} (hs : s ≠ 0)
    (h : (α : ℝ) = (3 ^ o * ((a : ℝ) + (s : ℝ) * τ) + (C : ℝ)) / 2 ^ m) :
    ∃ q : ℚ, τ = q := by
  refine ⟨((2 ^ m * α - C) / 3 ^ o - a) / s, ?_⟩
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [tau_eq_of_affine hs' two_ne_zero three_ne_zero h]
  push_cast
  ring

/-! ## 2. Recurrent finite check -/

section Recurrent

variable {ι α β : Type*} (centre : ℕ → ι → α) (slope : ℕ → ι → β)

/-- Contact at depth `h`: equal centre and equal slope. -/
abbrev Contact (h : ℕ) (i j : ι) : Prop := centre h i = centre h j ∧ slope h i = slope h j

/-- Connectivity at depth `h` through contacts and fixed helper edges. -/
def Connected (E : ι → ι → Prop) (h : ℕ) : ι → ι → Prop :=
  Relation.ReflTransGen (fun i j => Contact centre slope h i j ∨ E i j)

variable {centre slope}

theorem centre_periodic_iter {H L : ℕ} (hper : ∀ h, H ≤ h → ∀ i, centre (h + L) i = centre h i)
    {h : ℕ} (hH : H ≤ h) (k : ℕ) (i : ι) : centre (h + k * L) i = centre h i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show h + (k + 1) * L = (h + k * L) + L by ring, hper (h + k * L) (by omega) i, ih]

/-- Every contact at any depth already holds at depth `H + L - 1`. -/
theorem contact_by_bound {H L : ℕ} (hL : 1 ≤ L)
    (hmono : ∀ h h' i j, h ≤ h' → Contact centre slope h i j → Contact centre slope h' i j)
    (hper : ∀ h, H ≤ h → ∀ i, centre (h + L) i = centre h i)
    (hstab : ∀ h h' i j, h ≤ h' → centre h i = centre h j →
      (slope h i = slope h j ↔ slope h' i = slope h' j))
    {h : ℕ} {i j : ι} (hc : Contact centre slope h i j) :
    Contact centre slope (H + L - 1) i j := by
  by_cases hh : h ≤ H + L - 1
  · exact hmono _ _ _ _ hh hc
  · -- reduce `h` into the window `[H, H + L - 1]`
    set h0 := H + (h - H) % L with hh0
    have hmod := Nat.mod_lt (h - H) (by omega : 0 < L)
    have hdiv := Nat.div_add_mod (h - H) L
    have hrep : h = h0 + ((h - H) / L) * L := by
      have : (h - H) / L * L = L * ((h - H) / L) := Nat.mul_comm _ _
      omega
    have hH0 : H ≤ h0 := by omega
    have hci := centre_periodic_iter hper hH0 ((h - H) / L) i
    have hcj := centre_periodic_iter hper hH0 ((h - H) / L) j
    rw [← hrep] at hci hcj
    obtain ⟨hc1, hc2⟩ := hc
    have hcen : centre h0 i = centre h0 j := by rw [← hci, ← hcj]; exact hc1
    have hslope : slope h0 i = slope h0 j :=
      (hstab h0 h i j (by omega) hcen).2 hc2
    exact hmono h0 _ _ _ (by omega) ⟨hcen, hslope⟩

/-- Buyers connected at some depth are connected at depth `H + L - 1`. -/
theorem connected_by_bound {H L : ℕ} (hL : 1 ≤ L) (E : ι → ι → Prop)
    (hmono : ∀ h h' i j, h ≤ h' → Contact centre slope h i j → Contact centre slope h' i j)
    (hper : ∀ h, H ≤ h → ∀ i, centre (h + L) i = centre h i)
    (hstab : ∀ h h' i j, h ≤ h' → centre h i = centre h j →
      (slope h i = slope h j ↔ slope h' i = slope h' j))
    {h : ℕ} {b b' : ι} (hconn : Connected centre slope E h b b') :
    Connected centre slope E (H + L - 1) b b' := by
  unfold Connected at hconn ⊢
  induction hconn with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hij ih =>
    refine ih.tail ?_
    rcases hij with hc | he
    · exact Or.inl (contact_by_bound hL hmono hper hstab hc)
    · exact Or.inr he

end Recurrent

/-! ## 3. Slope incompatibility -/

theorem slope_ne_of_incompatible {u u' : ℕ}
    (hinc : ¬ ∃ a b : ℕ, u * 3 ^ a = u' * 3 ^ b) (o o' : ℕ) : u * 3 ^ o ≠ u' * 3 ^ o' :=
  fun h => hinc ⟨o, o', h⟩

/-- Depth form: slopes `u * 3^(o h)`, `u' * 3^(o' h)` differ at every depth. -/
theorem slopes_never_equal {u u' : ℕ} (hinc : ¬ ∃ a b : ℕ, u * 3 ^ a = u' * 3 ^ b)
    (o o' : ℕ → ℕ) (h : ℕ) : u * 3 ^ o h ≠ u' * 3 ^ o' h :=
  slope_ne_of_incompatible hinc (o h) (o' h)

end RationalRecurrentTests
