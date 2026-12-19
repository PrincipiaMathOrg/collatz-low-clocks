import Mathlib
import Collatz.Community.Ledger.SparseMixedPurchase

/-!
# The original mixed-block link forces `v₃(k) = 4` exactly

`SparseMixedGate.Link l q w v` says `3 ≤ q`, `3 ^ q * w = 55 + 65536 * l` and
`2 ^ q * w = tower v = 17 + 243 * v`.  Reading both equations modulo `3`:

* binary side: `17 + 243 * v ≡ 2`, so `3 ∤ w` (and `w ≠ 0`);
* ternary side: `55 + 65536 * l ≡ 1 + l`, and the left side is `≡ 0` once
  `q ≥ 1`, so `l ≡ 2 (mod 3)`.

Hence `v₃(55 + 65536 * l) = q` and, for `k = 81 * l`, `v₃(k) = 4` exactly
(`v₃` is Mathlib's `multiplicity 3`; the exact-divisibility forms are also stated).
No link at all (any `q`, without the depth hypothesis) has `3 ∣ l`, so the
`v₃(k) ≥ 5` part of the mixed block contains no `SparseMixedPurchase.Success`
point: the count there is zero, and a modified word is needed for it.
-/

namespace CollatzConjecture.MixedObstructionExact

open SparseMixedGate

/-- `tower v = 17 + 243 * v`, the binary side in plain form. -/
theorem bin_plain {l q w v : ℕ} (h : Link l q w v) : 2 ^ q * w = 17 + 243 * v :=
  h.bin.trans (by unfold SparseReverseBlocks.tower; ring)

/-- Binary side mod 3: no equation `2 ^ q * w = 17 + 243 * v` has `3 ∣ w`
(any `q`). -/
theorem w_not_dvd_of_bin {q w v : ℕ} (b : 2 ^ q * w = 17 + 243 * v) : ¬ 3 ∣ w := by
  rintro ⟨t, rfl⟩
  have e : 2 ^ q * (3 * t) = 3 * (2 ^ q * t) := by ring
  rw [e] at b
  omega

/-- In every link, `3 ∤ w`. -/
theorem w_not_dvd {l q w v : ℕ} (h : Link l q w v) : ¬ 3 ∣ w :=
  w_not_dvd_of_bin (bin_plain h)

/-- In every link, `w ≠ 0`. -/
theorem w_ne_zero {l q w v : ℕ} (h : Link l q w v) : w ≠ 0 := by
  rintro rfl
  exact w_not_dvd h (dvd_zero 3)

/-- Ternary side mod 3: for `q ≥ 1`, `3 ^ q * w = 55 + 65536 * l` forces
`l % 3 = 2`. -/
theorem l_mod_three_of_tern {l q w : ℕ} (hq : 1 ≤ q)
    (t : 3 ^ q * w = 55 + 65536 * l) : l % 3 = 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have e : 3 ^ (r + 1) * w = 3 * (3 ^ r * w) := by ring
  rw [e] at t
  omega

/-- In every link, `l ≡ 2 (mod 3)`. -/
theorem l_mod_three {l q w v : ℕ} (h : Link l q w v) : l % 3 = 2 :=
  l_mod_three_of_tern (by have := h.depth; omega) h.tern

/-- Degenerate depth `q = 0`: the two equations force `l ≡ 1 (mod 3)`. -/
theorem l_mod_three_depth_zero {l w v : ℕ} (t : 3 ^ 0 * w = 55 + 65536 * l)
    (b : 2 ^ 0 * w = 17 + 243 * v) : l % 3 = 1 := by
  simp only [pow_zero, one_mul] at t b
  omega

/-- The mod-3 obstruction for every depth `q ≥ 0`, with no depth hypothesis:
no pair of link equations has `3 ∣ l`. -/
theorem no_three_dvd_l_any {l q w v : ℕ} (t : 3 ^ q * w = 55 + 65536 * l)
    (b : 2 ^ q * w = 17 + 243 * v) : ¬ 3 ∣ l := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have := l_mod_three_depth_zero t b
    omega
  · have := l_mod_three_of_tern hq t
    omega

/-- In every link, `3 ∤ l`. -/
theorem l_not_dvd {l q w v : ℕ} (h : Link l q w v) : ¬ 3 ∣ l :=
  no_three_dvd_l_any h.tern (bin_plain h)

/-- Degenerate `l = 0`: no pair of link equations exists, for any `q`. -/
theorem no_equations_l_zero {q w v : ℕ} :
    ¬ (3 ^ q * w = 55 + 65536 * 0 ∧ 2 ^ q * w = 17 + 243 * v) := by
  rintro ⟨t, b⟩
  exact no_three_dvd_l_any t b (dvd_zero 3)

/-- `v₃(n) = k`, as Mathlib's `multiplicity 3 n`, from exact divisibility
`3 ^ k ∣ n`, `3 ^ (k + 1) ∤ n`. -/
theorem mult_eq_of_exact {n k : ℕ} (hn : n ≠ 0) (a : 3 ^ k ∣ n)
    (b : ¬ 3 ^ (k + 1) ∣ n) : multiplicity 3 n = k := by
  have key : ∀ j, 3 ^ j ∣ n ↔ j ≤ multiplicity 3 n := by
    intro j
    first
    | exact multiplicity_dvd_iff_le hn
    | exact padicValNat_dvd_iff_le hn
    | exact (pow_dvd_iff_le_multiplicity_of_ne_zero hn)
  have h1 : k ≤ multiplicity 3 n := (key k).mp a
  have h2 : ¬ k + 1 ≤ multiplicity 3 n := fun c => b ((key (k + 1)).mpr c)
  omega

/-- `3 ^ q ∣ 55 + 65536 * l` but `3 ^ (q + 1) ∤ 55 + 65536 * l`. -/
theorem tern_exact {l q w v : ℕ} (h : Link l q w v) :
    3 ^ q ∣ 55 + 65536 * l ∧ ¬ 3 ^ (q + 1) ∣ 55 + 65536 * l := by
  refine ⟨⟨w, h.tern.symm⟩, ?_⟩
  rw [← h.tern, pow_succ]
  intro d
  exact w_not_dvd h ((Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) q)).mp d)

/-- `v₃(55 + 65536 * l) = q` exactly. -/
theorem mult_tern {l q w v : ℕ} (h : Link l q w v) :
    multiplicity 3 (55 + 65536 * l) = q :=
  mult_eq_of_exact (by omega) (tern_exact h).1 (tern_exact h).2

/-- For `k = 81 * l`, `v₃(k) = 4` exactly. -/
theorem mult_k {l q w v : ℕ} (h : Link l q w v) : multiplicity 3 (81 * l) = 4 := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact l_not_dvd h (dvd_zero 3)
  refine mult_eq_of_exact (by omega) ⟨l, by norm_num⟩ ?_
  rintro ⟨m, hm⟩
  norm_num at hm
  exact l_not_dvd h ⟨m, by omega⟩

/-- Factorization form: `81 * l = 3 ^ 4 * l` with `3 ∤ l`, and `3 ^ 5 ∤ 81 * l`. -/
theorem k_exact {l q w v : ℕ} (h : Link l q w v) :
    81 * l = 3 ^ 4 * l ∧ ¬ 3 ∣ l ∧ ¬ 3 ^ 5 ∣ 81 * l := by
  refine ⟨by norm_num, l_not_dvd h, ?_⟩
  rintro ⟨m, hm⟩
  norm_num at hm
  exact l_not_dvd h ⟨m, by omega⟩

/-- No link has `3 ^ 5 ∣ 81 * l`. -/
theorem no_link_v3_ge_five :
    ¬ ∃ l q w v, Link l q w v ∧ 3 ^ 5 ∣ 81 * l := by
  rintro ⟨l, q, w, v, h, d⟩
  exact (k_exact h).2.2 d

/-- No mixed-block purchase `SparseMixedPurchase.Success l q` has
`3 ^ 5 ∣ 81 * l`. -/
theorem no_success_v3_ge_five :
    ¬ ∃ l q, 3 ^ 5 ∣ 81 * l ∧ SparseMixedPurchase.Success l q := by
  rintro ⟨l, q, d, s⟩
  unfold SparseMixedPurchase.Success at s
  obtain ⟨w, v, h, -⟩ := s
  exact (k_exact h).2.2 d

/-- Count zero: every finite set of `k` with `3 ^ 5 ∣ k` that are mixed-block
purchases `k = 81 * l`, `Success l q`, is empty.  This is the `v₃ ≥ 5`
counterpart of `SparseMixedClassCount.exists_count`. -/
theorem count_v3_ge_five_zero (S : Finset ℕ)
    (hS : ∀ k ∈ S, 3 ^ 5 ∣ k ∧ ∃ l q, k = 81 * l ∧ SparseMixedPurchase.Success l q) :
    S.card = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨d, l, q, rfl, s⟩ := hS k hk
  exact no_success_v3_ge_five ⟨l, q, d, s⟩

/-- Every mixed-block purchase point `k = 81 * l` has `v₃(k) = 4`. -/
theorem success_mult_k {l q : ℕ} (s : SparseMixedPurchase.Success l q) :
    multiplicity 3 (81 * l) = 4 := by
  unfold SparseMixedPurchase.Success at s
  obtain ⟨w, v, h, -⟩ := s
  exact mult_k h

#print axioms w_not_dvd
#print axioms l_mod_three
#print axioms no_three_dvd_l_any
#print axioms no_equations_l_zero
#print axioms mult_tern
#print axioms tern_exact
#print axioms mult_k
#print axioms k_exact
#print axioms no_link_v3_ge_five
#print axioms no_success_v3_ge_five
#print axioms count_v3_ge_five_zero
#print axioms success_mult_k

end CollatzConjecture.MixedObstructionExact
