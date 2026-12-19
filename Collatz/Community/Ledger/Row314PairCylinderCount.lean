import Mathlib.Tactic

/-! Binary-cylinder counting bridge for order-normalized pair transitions
(lean-82e593dbec62), after kelvinleung n-9bbdaa0c83.

Plain significance: formalization of the counting bridge only. The concrete
h39551 chart, its 111671 scanned classes and their Paid receipts are
explicit inputs from the source part, not reproved here. What is proved:
an odd-slope affine form determines the index modulo 2^k uniquely (so a
length-k bit sequence cuts out exactly one residue class), distinct
residue classes are disjoint (so receipts at a fixed depth count without
overlap), the odd-slope property survives cylinder restriction/halving
and arm swap (multiplication by 3^r), the pair-transition numerator is
even (so b' is integral), and hitting (r,b) = (0,0) gives equality of
the two arms. No callback discharged, Collatz not proved. -/
namespace CollatzConjecture.Row314PairCylinderCount

/-- Initial chart slope is odd: x = 336818500553 + 7625597484987 * v. -/
theorem initial_slope_odd : Odd 7625597484987 := by decide

theorem chart_exponent : (243 : ℕ) = 3 ^ 5 := by norm_num

/-- Odd slope is coprime to every power of two. -/
theorem coprime_pow_two {s k : ℕ} (hs : Odd s) : Nat.Coprime s (2 ^ k) := by
  apply Nat.Coprime.pow_right
  exact Nat.coprime_two_right.mpr hs

/-- Cylinder uniqueness: for odd slope s, the affine value a + s*v
determines v modulo 2^k. Hence each length-k sequence of parity bits
(which determines a + s*v modulo 2^k) cuts out at most one class. -/
theorem cylinder_unique {a s k v w : ℕ} (hs : Odd s)
    (h : (a + s * v) % 2 ^ k = (a + s * w) % 2 ^ k) :
    v % 2 ^ k = w % 2 ^ k := by
  have hmod : a + s * v ≡ a + s * w [MOD 2 ^ k] := h
  have h2 : s * v ≡ s * w [MOD 2 ^ k] := Nat.ModEq.add_left_cancel' a hmod
  have h3 := Nat.ModEq.cancel_left_div_gcd (pow_pos (by norm_num) k) h2
  have hgcd : Nat.gcd (2 ^ k) s = 1 := (coprime_pow_two hs).symm
  rw [hgcd, Nat.div_one] at h3
  exact h3

/-- Existence: every residue modulo 2^k is hit by a + s*v for odd s,
so each bit sequence cuts out exactly one class. -/
theorem cylinder_exists {a s k t : ℕ} (hs : Odd s) :
    ∃ v, v < 2 ^ k ∧ (a + s * v) % 2 ^ k = t % 2 ^ k := by
  -- pigeonhole: the map v ↦ (a + s*v) % 2^k is injective on range (2^k)
  have hinj : Set.InjOn (fun v => (a + s * v) % 2 ^ k) (Finset.range (2 ^ k)) := by
    intro v hv w hw h
    simp only [Finset.coe_range, Set.mem_Iio] at hv hw
    have := cylinder_unique hs h
    rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this
  have hsurj : (Finset.range (2 ^ k)).image (fun v => (a + s * v) % 2 ^ k)
      = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨v, _, rfl⟩ := hx
      exact Nat.mod_lt _ (pow_pos (by norm_num) k)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj, Finset.card_range]
  have ht : t % 2 ^ k ∈ Finset.range (2 ^ k) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by norm_num) k))
  rw [← hsurj] at ht
  simp only [Finset.mem_image, Finset.mem_range] at ht
  obtain ⟨v, hv, hvv⟩ := ht
  exact ⟨v, hv, hvv⟩

/-- Distinct residue classes modulo M are disjoint: no index lies in two. -/
theorem residue_classes_disjoint {M v r r' : ℕ}
    (h : v % M = r) (h' : v % M = r') (hne : r ≠ r') : False :=
  hne (h ▸ h')

/-- Fixed-depth receipts count without overlap: the number of indices
below M lying in a set of residue classes is at most the number of
classes times one index per class per block; in one block, exactly the
cardinality of the class set intersected with range M. -/
theorem count_in_classes_le {M : ℕ} (R : Finset ℕ) :
    (Finset.range M |>.filter (fun v => v % M ∈ R)).card ≤ R.card := by
  apply Finset.card_le_card_of_injOn (fun v => v % M)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hv
    exact hv.2
  · intro v hv w hw h
    simp only [Finset.mem_coe, Finset.mem_filter] at hv hw
    have : v % M = w % M := h
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hv.1), Nat.mod_eq_of_lt (Finset.mem_range.mp hw.1)] at this

/-- Odd slope survives arm swap: multiplying by 3^r keeps it odd. -/
theorem odd_slope_swap {s r : ℕ} (hs : Odd s) : Odd (3 ^ r * s) :=
  (Odd.pow (by norm_num : Odd (3 : ℕ))).mul hs

/-- Odd slope survives cylinder restriction and halving: on the class
v = v₀ + 2u, if A + S*v₀ is even then (A + S*v)/2 = A' + S*u with the
same odd slope S in the remaining index u. -/
theorem odd_slope_halving {A S v₀ : ℤ} (hS : Odd S) (heven : Even (A + S * v₀)) :
    ∃ A', (∀ u : ℤ, A + S * (v₀ + 2 * u) = 2 * (A' + S * u)) ∧ Odd S := by
  obtain ⟨A', hA'⟩ := heven
  exact ⟨A', fun u => by have h := hA'; ring_nf; ring_nf at h; omega, hS⟩

/-- Pair-transition numerator is even, so b' is integral:
b' = (3^q * b + q - 3^r' * p) / 2 with p, q ∈ {0,1} and q ≡ b + p (mod 2). -/
theorem transition_numerator_even {b : ℤ} {p q r' : ℕ}
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (hpar : (b + p - q) % 2 = 0) :
    ((3 : ℤ) ^ q * b + q - (3 : ℤ) ^ r' * p) % 2 = 0 := by
  have h3q : (3 : ℤ) ^ q ≡ 1 [ZMOD 2] := by
    have : Odd ((3 : ℤ) ^ q) := Odd.pow (by norm_num)
    obtain ⟨m, hm⟩ := this
    rw [hm]; exact Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩
  have h3r : (3 : ℤ) ^ r' ≡ 1 [ZMOD 2] := by
    have : Odd ((3 : ℤ) ^ r') := Odd.pow (by norm_num)
    obtain ⟨m, hm⟩ := this
    rw [hm]; exact Int.modEq_iff_dvd.mpr ⟨-m, by ring⟩
  have hnum : (3 : ℤ) ^ q * b + q - (3 : ℤ) ^ r' * p ≡ b + q - p [ZMOD 2] := by
    have h1 : (3 : ℤ) ^ q * b ≡ b [ZMOD 2] := by
      simpa using h3q.mul_right b
    have h2 : (3 : ℤ) ^ r' * (p : ℤ) ≡ p [ZMOD 2] := by
      simpa using h3r.mul_right (p : ℤ)
    exact (h1.add_right q).sub h2
  have hpar' : b + p - q ≡ 0 [ZMOD 2] := by
    rw [Int.modEq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hpar
  have hfin : b + q - p ≡ 0 [ZMOD 2] := by
    have hdiff : (b + q - p) - (b + p - q) = 2 * (q - p) := by ring
    rw [Int.modEq_zero_iff_dvd] at hpar' ⊢
    obtain ⟨m, hm⟩ := hpar'
    exact ⟨m + (q - p), by omega⟩
  exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_zero_iff_dvd.mp (hnum.trans hfin))

/-- Hitting (r, b) = (0, 0) gives equality of the arms: y = 3^0 * x + 0. -/
theorem hit_zero_eq {x y : ℤ} (h : y = 3 ^ 0 * x + 0) : y = x := by
  simpa using h

#print axioms cylinder_unique
#print axioms cylinder_exists
#print axioms count_in_classes_le
#print axioms transition_numerator_even
#print axioms odd_slope_halving

end CollatzConjecture.Row314PairCylinderCount
