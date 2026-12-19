import Mathlib
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# Uniform paired offset block at 16 steps (part lean-3cd50cf0dea2, findings n-40065a1fe4)

`A = {x < 2^16 : shortcutOddCount 16 x = 12}`. Main theorem `uniform_offset_16`:
for every `e < 2^16` there is `x < 2^16` with `x ∈ A` and `(3x + e) % 2^16 ∈ A`
(that is, `A − 3A = ℤ/2^16`).

Certificate: `G16` is the list of the 1,820 members of `A`, computed by filtering
`[0, 2^16)`. The bitmask `M = Σ_{g∈G16} 2^g` and the union of its circular right rotations
by `3g mod 2^16`, over `g ∈ G16`, is checked to have all `2^16` low bits set (`union_full`).
The soundness lemmas `testBit_maskOf`, `testBit_union` and `rot_spec` turn the bit identity
into the ∀∃ statement. No search is trusted.

The `n = 23, k = 18` version (33,649 residues over `2^23` offsets) is not attempted here: the same
kernel computation would be about 150 times larger.
-/

namespace CollatzConjecture.UniformOffsetBlock

/-- The members of `A`, computed. -/
def G16 : List ℕ := (List.range 65536).filter (fun x => shortcutOddCount 16 x == 12)

/-- Bitmask of a finite list of positions. -/
def maskOf (G : List ℕ) : ℕ := G.foldr (fun g m => m ||| (1 <<< g)) 0

/-- Circular right rotation by `s` on `N` low bits (bits at or above `N` are ignored). -/
def rotR (N M s : ℕ) : ℕ := (M >>> s) ||| (M <<< (N - s))

/-- Union of the rotations of `M` by `3g mod N`, over `g ∈ G`. -/
def unionOf (N M : ℕ) (G : List ℕ) : ℕ := G.foldr (fun g u => u ||| rotR N M ((3 * g) % N)) 0

theorem testBit_maskOf (G : List ℕ) (y : ℕ) : (maskOf G).testBit y = true ↔ y ∈ G := by
  induction G with
  | nil => simp [maskOf]
  | cons g G ih =>
    have e : maskOf (g :: G) = maskOf G ||| (1 <<< g) := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

theorem testBit_union {N M : ℕ} {G : List ℕ} {e : ℕ} (h : (unionOf N M G).testBit e = true) :
    ∃ g ∈ G, (rotR N M ((3 * g) % N)).testBit e = true := by
  induction G with
  | nil => simp [unionOf] at h
  | cons g G ih =>
    have eq : unionOf N M (g :: G) = unionOf N M G ||| rotR N M ((3 * g) % N) := rfl
    rw [eq, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨g', hg', h'⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩
    · exact ⟨g, by simp, h⟩

theorem rot_spec {N M s e : ℕ} (hs : s < N) (he : e < N)
    (hM : ∀ y, M.testBit y = true → y < N) (h : (rotR N M s).testBit e = true) :
    M.testBit ((e + s) % N) = true := by
  unfold rotR at h
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftLeft] at h
  rcases h with h | h
  · have hlt := hM _ h
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    exact h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : e + s = (e - (N - s)) + N := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact h2

theorem union_full : unionOf 65536 (maskOf G16) G16 % 2 ^ 65536 = 2 ^ 65536 - 1 := by
  decide +kernel

/-- `A − 3A` covers all residues mod `2^16`, with `A = {x < 2^16 : 12 odd steps among 16}`. -/
theorem uniform_offset_16 (e : ℕ) (he : e < 2 ^ 16) :
    ∃ x < 2 ^ 16, shortcutOddCount 16 x = 12 ∧ shortcutOddCount 16 ((3 * x + e) % 2 ^ 16) = 12 := by
  have p : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [p] at he ⊢
  have good : ∀ g ∈ G16, g < 65536 ∧ shortcutOddCount 16 g = 12 := by
    intro g hg
    unfold G16 at hg
    rw [List.mem_filter, List.mem_range, beq_iff_eq] at hg
    exact hg
  have bit : (unionOf 65536 (maskOf G16) G16).testBit e = true := by
    have h : Nat.testBit (unionOf 65536 (maskOf G16) G16 % 2 ^ 65536) e =
        Nat.testBit (2 ^ 65536 - 1) e := by rw [union_full]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at h
    have d : decide (e < 65536) = true := decide_eq_true he
    rw [d, Bool.true_and] at h
    exact h
  obtain ⟨g, hg, hr⟩ := testBit_union bit
  have hM : ∀ y, (maskOf G16).testBit y = true → y < 65536 := fun y hy =>
    (good y ((testBit_maskOf G16 y).mp hy)).1
  have hm := rot_spec (Nat.mod_lt _ (by norm_num)) he hM hr
  rw [testBit_maskOf] at hm
  have eq : (e + 3 * g % 65536) % 65536 = (3 * g + e) % 65536 := by omega
  rw [eq] at hm
  exact ⟨g, (good g hg).1, (good g hg).2, (good _ hm).2⟩

#print axioms uniform_offset_16

end CollatzConjecture.UniformOffsetBlock
