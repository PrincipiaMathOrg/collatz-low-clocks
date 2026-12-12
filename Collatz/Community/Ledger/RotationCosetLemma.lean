import Mathlib

/-! # Coset lemma for cyclic words and their rotations

For a word `f : G → β` on a finite additive group (a cyclic word when `G = ZMod k`) and a
shift `s`, call `i` a *mismatch* when `f (i + s) ≠ f i`.  Along each coset `i + ⟨s⟩` the letters
form a cyclic sequence whose change points are exactly the mismatches, so:

* `second_mismatch`: a coset with one mismatch has a second one;
* `at_most_two_cosets`: fewer than 6 mismatches (in particular exactly 4) lie in at most two
  cosets of `⟨s⟩`;
* `coset_lemma`: outside those two cosets `f` is invariant under every `t ∈ ⟨s⟩`;
* `zmod_coset_lemma`: for `G = ZMod k`, `t = gcd(s,k)`, so the word is `gcd(s,k)`-periodic
  outside at most two residue classes mod `gcd(s,k)`.

This is Lead 3 of n-82c74555bf (the coset lemma for four-place rotations).  Pure combinatorics. -/

namespace CollatzConjecture.RotationCosetLemma

open Finset

variable {G β : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [DecidableEq β]

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- A cyclic sequence with no change point along `n ↦ i + n•s` is constant there. -/
theorem orbit_const (f : G → β) (s i : G) (h : ∀ n : ℕ, f (i + n • s + s) = f (i + n • s)) :
    ∀ n : ℕ, f (i + n • s) = f i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, h n, ih]

/-- A mismatch has a second mismatch, distinct from it, in its own `⟨s⟩`-coset. -/
theorem second_mismatch (f : G → β) (s i : G) (hi : f (i + s) ≠ f i) :
    ∃ n : ℕ, n • s ≠ 0 ∧ f (i + n • s + s) ≠ f (i + n • s) := by
  by_contra hcon
  push_neg at hcon
  have hpos : 0 < addOrderOf s := addOrderOf_pos s
  have key : ∀ n : ℕ, 1 ≤ n → n ≤ addOrderOf s → f (i + n • s) = f (i + s) := by
    intro n h1 h2
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp
      · have hne : n • s ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
        rw [succ_nsmul, ← add_assoc, hcon n hne, ih hn (by omega)]
  have := key (addOrderOf s) hpos le_rfl
  rw [addOrderOf_nsmul_eq_zero, add_zero] at this
  exact hi this.symm

private theorem ne_of_cosets {Z : AddSubgroup G} {x y a b : G} (hx : x - a ∈ Z) (hy : y - b ∈ Z)
    (hab : a - b ∉ Z) : x ≠ y := by
  intro hxy
  subst hxy
  apply hab
  have := Z.sub_mem hy hx
  simpa using this

/-- Fewer than six mismatches lie in at most two cosets of `⟨s⟩`. -/
theorem at_most_two_cosets (f : G → β) (s : G)
    (hM : (univ.filter (fun i => f (i + s) ≠ f i)).card < 6) :
    ∃ r₁ r₂ : G, ∀ i, f (i + s) ≠ f i →
      i - r₁ ∈ AddSubgroup.zmultiples s ∨ i - r₂ ∈ AddSubgroup.zmultiples s := by
  by_contra hcon
  push_neg at hcon
  set Z := AddSubgroup.zmultiples s
  obtain ⟨i₁, b₁, -, -⟩ := hcon 0 0
  obtain ⟨i₂, b₂, h21, -⟩ := hcon i₁ i₁
  obtain ⟨i₃, b₃, h31, h32⟩ := hcon i₁ i₂
  obtain ⟨n₁, z₁, c₁⟩ := second_mismatch f s i₁ b₁
  obtain ⟨n₂, z₂, c₂⟩ := second_mismatch f s i₂ b₂
  obtain ⟨n₃, z₃, c₃⟩ := second_mismatch f s i₃ b₃
  set j₁ := i₁ + n₁ • s
  set j₂ := i₂ + n₂ • s
  set j₃ := i₃ + n₃ • s
  have m (a : G) (n : ℕ) : a + n • s - a ∈ Z := by
    rw [add_sub_cancel_left]; exact AddSubgroup.nsmul_mem_zmultiples s n
  have o (a : G) : a - a ∈ Z := by simp
  have q₁ : j₁ - i₁ ∈ Z := m i₁ n₁
  have q₂ : j₂ - i₂ ∈ Z := m i₂ n₂
  have q₃ : j₃ - i₃ ∈ Z := m i₃ n₃
  have e₁ : j₁ ≠ i₁ := by intro h; apply z₁; simpa [j₁] using h
  have e₂ : j₂ ≠ i₂ := by intro h; apply z₂; simpa [j₂] using h
  have e₃ : j₃ ≠ i₃ := by intro h; apply z₃; simpa [j₃] using h
  -- cross-coset distinctness
  have a1 := ne_of_cosets (o i₂) (o i₁) h21
  have a2 := ne_of_cosets (o i₂) (q₁) h21
  have a3 := ne_of_cosets q₂ (o i₁) h21
  have a4 := ne_of_cosets q₂ q₁ h21
  have a5 := ne_of_cosets (o i₃) (o i₁) h31
  have a6 := ne_of_cosets (o i₃) q₁ h31
  have a7 := ne_of_cosets q₃ (o i₁) h31
  have a8 := ne_of_cosets q₃ q₁ h31
  have a9 := ne_of_cosets (o i₃) (o i₂) h32
  have a10 := ne_of_cosets (o i₃) q₂ h32
  have a11 := ne_of_cosets q₃ (o i₂) h32
  have a12 := ne_of_cosets q₃ q₂ h32
  clear_value j₁ j₂ j₃
  have hnd : [i₁, j₁, i₂, j₂, i₃, j₃].Nodup := by
    simp [List.nodup_cons, e₁, e₁.symm, e₂, e₂.symm, e₃, e₃.symm, a1, a1.symm, a2, a2.symm,
      a3, a3.symm, a4, a4.symm, a5, a5.symm, a6, a6.symm, a7, a7.symm, a8, a8.symm, a9, a9.symm,
      a10, a10.symm, a11, a11.symm, a12, a12.symm]
  have hsub : [i₁, j₁, i₂, j₂, i₃, j₃].toFinset ⊆ univ.filter (fun i => f (i + s) ≠ f i) := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact b₁
    · exact c₁
    · exact b₂
    · exact c₂
    · exact b₃
    · exact c₃
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- **Coset lemma.** With fewer than six mismatches (e.g. exactly four places), there are two
cosets of `⟨s⟩` outside of which the word is invariant under every element of `⟨s⟩`. -/
theorem coset_lemma (f : G → β) (s : G)
    (hM : (univ.filter (fun i => f (i + s) ≠ f i)).card < 6) :
    ∃ r₁ r₂ : G, ∀ i t, t ∈ AddSubgroup.zmultiples s →
      i - r₁ ∉ AddSubgroup.zmultiples s → i - r₂ ∉ AddSubgroup.zmultiples s →
      f (i + t) = f i := by
  obtain ⟨r₁, r₂, hr⟩ := at_most_two_cosets f s hM
  refine ⟨r₁, r₂, fun i t ht h1 h2 => ?_⟩
  set Z := AddSubgroup.zmultiples s
  have good : ∀ n : ℕ, f (i + n • s + s) = f (i + n • s) := by
    intro n
    by_contra hb
    have hn : i + n • s - i ∈ Z := by
      rw [add_sub_cancel_left]; exact AddSubgroup.nsmul_mem_zmultiples s n
    rcases hr _ hb with h | h
    · have := Z.sub_mem h hn
      rw [show i + n • s - r₁ - (i + n • s - i) = i - r₁ by abel] at this
      exact h1 this
    · have := Z.sub_mem h hn
      rw [show i + n • s - r₂ - (i + n • s - i) = i - r₂ by abel] at this
      exact h2 this
  have ht' : t ∈ AddSubmonoid.multiples s := (mem_multiples_iff_mem_zmultiples).mpr ht
  obtain ⟨n, rfl⟩ := ht'
  exact orbit_const f s i good n

/-- `gcd(s,k)` lies in the subgroup of `ZMod k` generated by `s`. -/
theorem gcd_mem_zmultiples (k s : ℕ) :
    ((Nat.gcd s k : ℕ) : ZMod k) ∈ AddSubgroup.zmultiples (s : ZMod k) := by
  refine ⟨Nat.gcdA s k, ?_⟩
  have h := Nat.gcd_eq_gcd_ab s k
  have h' : ((Nat.gcd s k : ℤ) : ZMod k) = ((s * Nat.gcdA s k + k * Nat.gcdB s k : ℤ) : ZMod k) := by
    rw [h]
  push_cast at h'
  rw [ZMod.natCast_self, zero_mul, add_zero] at h'
  show (Nat.gcdA s k) • (s : ZMod k) = _
  rw [zsmul_eq_mul, h', mul_comm]

/-- **Coset lemma on cyclic words.** A cyclic word of length `k` whose rotation by `s` differs
from it in at most five places (in particular exactly four) is `gcd(s,k)`-periodic outside at
most two cosets `r₁ + ⟨s⟩`, `r₂ + ⟨s⟩` (residue classes mod `gcd(s,k)`). -/
theorem zmod_coset_lemma (k : ℕ) [NeZero k] (s : ℕ) (f : ZMod k → β)
    (hM : (univ.filter (fun i : ZMod k => f (i + s) ≠ f i)).card < 6) :
    ∃ r₁ r₂ : ZMod k, ∀ i : ZMod k,
      i - r₁ ∉ AddSubgroup.zmultiples (s : ZMod k) → i - r₂ ∉ AddSubgroup.zmultiples (s : ZMod k) →
      f (i + (Nat.gcd s k : ℕ)) = f i := by
  obtain ⟨r₁, r₂, h⟩ := coset_lemma f (s : ZMod k) hM
  exact ⟨r₁, r₂, fun i h1 h2 => h i _ (gcd_mem_zmultiples k s) h1 h2⟩

end CollatzConjecture.RotationCosetLemma

#print axioms CollatzConjecture.RotationCosetLemma.second_mismatch
#print axioms CollatzConjecture.RotationCosetLemma.at_most_two_cosets
#print axioms CollatzConjecture.RotationCosetLemma.coset_lemma
#print axioms CollatzConjecture.RotationCosetLemma.zmod_coset_lemma
