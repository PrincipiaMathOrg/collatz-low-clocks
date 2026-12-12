import Collatz.Community.Ledger.MersenneFairBitChain

/-!
# The mismatch clock of the fair-bit affine chain (n-c1d3deb826)

On `MersenneFairBitChain.step`:
* `mismatch_within` / `mismatch_next`: for `d ≥ 1` with `3^d - 1 = 2^t·u`, `u` odd, from any
  offset some bit list of length `≤ t` keeps `d` and ends at an odd offset, after which either
  bit changes `d`. So each block of `t+1` fair bits contains a mismatch with probability
  `≥ 2^{-t}`, the source of `Eτ ≤ (t+1)·2^t` in the note.
* `d_zero_clock` / `d_zero_clock_next`: from `(0, 2^m·w)` with `w` odd, every bit list of length
  `≤ m` stays at `d = 0` with offset `2^{m-len}·(odd)`, and after exactly `m` bits every bit
  moves to `d = 1`: at `d = 0`, `τ = 1 + v₂(z)` on every path.
-/

namespace CollatzConjecture
namespace MersenneFairBitChain

private lemma run_nil' (s : ℕ × ℤ) : run s [] = s := rfl

private lemma run_cons' (s : ℕ × ℤ) (b : Bool) (bs : List Bool) :
    run s (b :: bs) = run (step s b) bs := rfl

theorem run_append (s : ℕ × ℤ) (bs cs : List Bool) :
    run s (bs ++ cs) = run (run s bs) cs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, run_cons', run_cons', ih]

/-- Halving at `d ≥ 1` by bit `0`. -/
theorem halve_run (d m : ℕ) : ∀ w : ℤ,
    run (d + 1, 2 ^ m * w) (List.replicate m false) = (d + 1, w) := by
  induction m with
  | zero => intro w; simp [run_nil']
  | succ m ih =>
    intro w
    have he : (2 : ℤ) ^ (m + 1) * w = 2 * (2 ^ m * w) := by ring
    rw [List.replicate_succ, run_cons', he]
    generalize hy : (2 : ℤ) ^ m * w = y
    have h0 : (2 * y) % 2 = 0 := by omega
    have hq : (2 * y) / 2 = y := by omega
    simp only [step, h0, ite_true, hq, norm_succ]
    rw [← hy]; exact ih w

/-- Every integer is `2^m·(odd)` with `m ≤ k`, or divisible by `2^(k+1)`. -/
theorem two_adic_split (k : ℕ) (z : ℤ) :
    (∃ m w, m ≤ k ∧ z = 2 ^ m * w ∧ w % 2 = 1) ∨ ∃ y, z = 2 ^ (k + 1) * y := by
  induction k with
  | zero =>
    by_cases h : z % 2 = 1
    · exact Or.inl ⟨0, z, le_refl _, by simp, h⟩
    · exact Or.inr ⟨z / 2, by rw [zero_add, pow_one]; omega⟩
  | succ k ih =>
    rcases ih with ⟨m, w, hm, hz, hw⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨m, w, by omega, hz, hw⟩
    · by_cases h : y % 2 = 1
      · exact Or.inl ⟨k + 1, y, le_refl _, hy, h⟩
      · refine Or.inr ⟨y / 2, ?_⟩
        have hy2 : y = 2 * (y / 2) := by omega
        calc z = 2 ^ (k + 1) * y := hy
          _ = 2 ^ (k + 1) * (2 * (y / 2)) := by rw [← hy2]
          _ = 2 ^ (k + 1 + 1) * (y / 2) := by ring

/-- Mismatch within `t` bits at `d ≥ 1`. -/
theorem mismatch_within (d t : ℕ) (u : ℤ) (hdt : (3 : ℤ) ^ (d + 1) - 1 = 2 ^ t * u)
    (hu : u % 2 = 1) (z : ℤ) :
    ∃ bs : List Bool, bs.length ≤ t ∧ (run (d + 1, z) bs).1 = d + 1 ∧
      (run (d + 1, z) bs).2 % 2 = 1 := by
  obtain ⟨r, hr⟩ := odd_pow_three (d + 1)
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; rw [pow_zero, one_mul] at hdt; omega
    · exact ⟨t - 1, by omega⟩
  rcases two_adic_split (s + 1) z with ⟨m, w, hm, hz, hw⟩ | ⟨y, hy⟩
  · refine ⟨List.replicate m false, by simpa using hm, ?_⟩
    rw [hz, halve_run]; exact ⟨rfl, hw⟩
  · refine ⟨true :: List.replicate s false, by simp, ?_⟩
    have h3 : (3 : ℤ) ^ (d + 1) = 2 ^ (s + 1) * u + 1 := by linarith
    have he : (2 : ℤ) ^ (s + 1 + 1) * y = 2 * (2 ^ (s + 1) * y) := by ring
    have hnum : 3 * ((2 : ℤ) ^ (s + 1 + 1) * y) + 1 - 3 ^ (d + 1)
        = 2 * (2 ^ s * (6 * y - u)) := by rw [h3]; ring
    have hq : (3 * ((2 : ℤ) ^ (s + 1 + 1) * y) + 1 - 3 ^ (d + 1)) / 2 = 2 ^ s * (6 * y - u) := by
      rw [hnum]; generalize (2 : ℤ) ^ s * (6 * y - u) = q; omega
    have h0 : ((2 : ℤ) ^ (s + 1 + 1) * y) % 2 = 0 := by
      rw [he]; generalize (2 : ℤ) ^ (s + 1) * y = q; omega
    rw [run_cons', hy]
    simp only [step, h0, ite_true, hq, norm_succ]
    rw [halve_run]
    exact ⟨rfl, show (6 * y - u) % 2 = 1 by omega⟩

/-- After the `≤ t` bits of `mismatch_within`, either next bit changes `d`. -/
theorem mismatch_next (d t : ℕ) (u : ℤ) (hdt : (3 : ℤ) ^ (d + 1) - 1 = 2 ^ t * u)
    (hu : u % 2 = 1) (z : ℤ) :
    ∃ bs : List Bool, bs.length ≤ t ∧ ∀ b : Bool, (run (d + 1, z) (bs ++ [b])).1 ≠ d + 1 := by
  obtain ⟨bs, hlen, h1, h2⟩ := mismatch_within d t u hdt hu z
  refine ⟨bs, hlen, fun b => ?_⟩
  rw [run_append, run_cons', run_nil']
  have hs : run (d + 1, z) bs = (d + 1, (run (d + 1, z) bs).2) := Prod.ext h1 rfl
  rw [hs]
  have hodd : (run (d + 1, z) bs).2 % 2 ≠ 0 := by omega
  cases b
  · rw [fst_step_odd_false _ _ hodd]; omega
  · rw [fst_step_odd_true _ _ hodd]; omega

/-- One bit at `d = 0` from an even offset `2^(m+1)·w`, `w` odd. -/
theorem step_d_zero_even (m : ℕ) (w : ℤ) (hw : w % 2 = 1) (b : Bool) :
    ∃ w2 : ℤ, w2 % 2 = 1 ∧ step (0, 2 ^ (m + 1) * w) b = (0, 2 ^ m * w2) := by
  have he : (2 : ℤ) ^ (m + 1) * w = 2 * (2 ^ m * w) := by ring
  have hP : (0 : ℤ) ≤ 2 ^ m := by positivity
  rw [he]
  have h0 : (2 * (2 ^ m * w)) % 2 = 0 := by generalize (2 : ℤ) ^ m * w = q; omega
  cases b
  · have hq : (2 * (2 ^ m * w)) / 2 = 2 ^ m * w := by generalize (2 : ℤ) ^ m * w = q; omega
    simp only [step, h0, ite_true, hq, norm_zero]
    refine ⟨|w|, ?_, ?_⟩
    · rcases abs_cases w with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    · rw [abs_mul, abs_of_nonneg hP]
  · have hq : (3 * (2 * (2 ^ m * w)) + 1 - 3 ^ 0) / 2 = 2 ^ m * (3 * w) := by
      have : 3 * (2 * (2 ^ m * w)) + 1 - (3 : ℤ) ^ 0 = 2 * (2 ^ m * (3 * w)) := by ring
      rw [this]; generalize (2 : ℤ) ^ m * (3 * w) = q; omega
    simp only [step, h0, ite_true, hq, norm_zero]
    refine ⟨|3 * w|, ?_, ?_⟩
    · rcases abs_cases (3 * w) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    · rw [abs_mul, abs_of_nonneg hP]

/-- At `d = 0` the clock is deterministic: from `(0, 2^m·w)`, `w` odd, every bit list of
length `≤ m` keeps `d = 0` with offset `2^(m - length)·(odd)`. -/
theorem d_zero_clock : ∀ m : ℕ, ∀ w : ℤ, w % 2 = 1 → ∀ bs : List Bool, bs.length ≤ m →
    (run (0, 2 ^ m * w) bs).1 = 0 ∧
      ∃ w' : ℤ, w' % 2 = 1 ∧ (run (0, 2 ^ m * w) bs).2 = 2 ^ (m - bs.length) * w' := by
  intro m
  induction m with
  | zero =>
    intro w hw bs hbs
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨rfl, w, hw, by simp [run_nil']⟩
  | succ m ih =>
    intro w hw bs hbs
    cases bs with
    | nil => exact ⟨rfl, w, hw, by simp [run_nil']⟩
    | cons b bs =>
      obtain ⟨w2, hw2, hst⟩ := step_d_zero_even m w hw b
      rw [run_cons', hst]
      have hl : bs.length ≤ m := by simp at hbs; omega
      obtain ⟨h1, w', hw', h2⟩ := ih w2 hw2 bs hl
      refine ⟨h1, w', hw', ?_⟩
      rw [h2]; simp

/-- After exactly `m` bits from `(0, 2^m·w)`, `w` odd, every next bit moves to `d = 1`. -/
theorem d_zero_clock_next (m : ℕ) (w : ℤ) (hw : w % 2 = 1) (bs : List Bool)
    (hbs : bs.length = m) (b : Bool) : (run (0, 2 ^ m * w) (bs ++ [b])).1 = 1 := by
  obtain ⟨h1, w', hw', h2⟩ := d_zero_clock m w hw bs (le_of_eq hbs)
  rw [run_append, run_cons', run_nil']
  have hs : run (0, 2 ^ m * w) bs = (0, w') := by
    apply Prod.ext h1; rw [h2, hbs]; simp
  rw [hs]
  have hodd : w' % 2 ≠ 0 := by omega
  cases b
  · exact fst_step_odd_false 0 w' hodd
  · simp [step, hodd]

end MersenneFairBitChain
end CollatzConjecture
