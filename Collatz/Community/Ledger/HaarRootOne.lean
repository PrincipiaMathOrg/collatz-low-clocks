import Collatz.Community.Ledger.HaarSignedPrefixes

/-! ## The case `s = 1` after the extra `E` (n-89277aaf97, "After the extra E")

A prefix that ends at its only `I` is `D^h I` (`one_I_shape`). For even
`h ≥ 2` its endpoint `w` has `3w = 2^(h+1) + 1`, so the new root is
`a_h = 2^(h-1) - w = -(2^(h-1) + 1)/3` (`root_one`, stated with the factor 3
cleared, in `ℤ`).
-/

namespace CollatzConjecture.HaarInverseWordSum

theorem pureD_eq : ∀ t : List Bool, t.count true = 0 → t = List.replicate (t.count false) false
  | [], _ => rfl
  | false :: t, h => by
      have ht : t.count true = 0 := by simpa using h
      have hc : (false :: t).count false = t.count false + 1 := by simp
      rw [hc, List.replicate_succ, ← pureD_eq t ht]
  | true :: t, h => by simp at h

/-- A prefix ending at its only `I` is `D^h I`. -/
theorem one_I_shape (u : List Bool) (hh : u.head? = some true) (hc : u.count true = 1) :
    u = true :: List.replicate (u.count false) false := by
  match u, hh, hc with
  | [], hh, _ => simp at hh
  | false :: _, hh, _ => simp at hh
  | true :: t, _, hc =>
      have ht : t.count true = 0 := by simpa using hc
      have hcf : (true :: t).count false = t.count false := by simp
      rw [hcf, ← pureD_eq t ht]

/-- For even `h ≥ 2` the root after `D^h I` is `a_h = -(2^(h-1)+1)/3`. -/
theorem root_one (h : ℕ) (hh : h % 2 = 0) (h2 : 2 ≤ h) :
    ∃ w, sgn (true :: List.replicate h false) = some w ∧ 3 * w = 2 ^ (h + 1) + 1 ∧
      ((2 : ℤ) ^ (h - 1) - w) * 3 = -((2 : ℤ) ^ (h - 1) + 1) := by
  have hz : ∀ n, (List.replicate n false).count true = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.count_cons, ih]; rfl
  have hf : ∀ n, (List.replicate n false).count false = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.count_cons, ih]; rfl
  have hp : sgn (List.replicate h false) = some (2 ^ h) := by
    have := sgn_pureD (List.replicate h false) (hz h)
    rwa [hf h] at this
  have hm : 2 ^ h % 3 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := ⟨h / 2, by omega⟩
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hs : sgn (true :: List.replicate h false) = some ((2 * 2 ^ h + 1) / 3) := by
    simp only [sgn, hp, hm, eq_self_iff_true, if_true]
  have hsplit : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  refine ⟨(2 * 2 ^ h + 1) / 3, hs, ?_, ?_⟩
  · rw [pow_succ]
    generalize 2 ^ h = M at hm ⊢
    omega
  · have h3 : 3 * ((2 * 2 ^ h + 1) / 3) = 4 * 2 ^ (h - 1) + 1 := by
      have hm' := hm
      rw [hsplit] at hm' ⊢
      generalize 2 ^ (h - 1) = M at hm' ⊢
      omega
    have h3z : (3 : ℤ) * (((2 * 2 ^ h + 1) / 3 : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (h - 1) + 1 := by
      exact_mod_cast h3
    linarith


end CollatzConjecture.HaarInverseWordSum
