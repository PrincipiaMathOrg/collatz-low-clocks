import Collatz.Community.Ledger.PairedOrbitCover

namespace CollatzConjecture.PairedOrbitCover

theorem same_refl (x : ℕ) : Same x x := ⟨0, 0, rfl⟩

theorem same_symm {x y : ℕ} (h : Same x y) : Same y x := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, hij.symm⟩

theorem same_trans {x y z : ℕ} (h₁ : Same x y) (h₂ : Same y z) :
    Same x z := by
  obtain ⟨i, j, hij⟩ := h₁
  obtain ⟨k, l, hkl⟩ := h₂
  refine ⟨k + i, j + l, ?_⟩
  rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
    Nat.add_comm k j, Function.iterate_add_apply, hkl,
    ← Function.iterate_add_apply]

set_option maxRecDepth 8192 in
/-- The 63-step endpoint of the `B` arm. -/
theorem shortcutIterate_sixtythree_B {p : ℕ} (hp : 0 < p) :
    shortcutStep^[63] (2 ^ 63 * p - 5) = 3 ^ 42 * p - 5 := by
  have hbase : shortcutStep^[63] (2 ^ 63 - 5) = 3 ^ 42 - 5 := by decide
  have hoc : shortcutOddCount 63 (2 ^ 63 - 5) = 42 := by decide
  have harg : 2 ^ 63 * p - 5 = (2 ^ 63 - 5) + 2 ^ 63 * (p - 1) := by
    have h5 : 5 ≤ 2 ^ 63 := by norm_num
    cases p with
    | zero => omega
    | succ p =>
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
      omega
  rw [harg, shortcutIterate_add_two_pow_mul, hbase, hoc]
  have h5 : 5 ≤ 3 ^ 42 := by norm_num
  cases p with
  | zero => omega
  | succ p =>
    simp only [Nat.add_sub_cancel, Nat.mul_succ]
    omega

theorem same_B {p : ℕ} (hp : 0 < p) : Same (B p) (3 ^ 42 * p - 5) :=
  ⟨63, 0, shortcutIterate_sixtythree_B hp⟩

/-- Cover `H` in its exact least-member form. This pins the statement
targeted by S46 Gap A; it proves no link of the chain by itself. -/
theorem coverH_iff_least_member :
    (∀ n, 0 < n → Hit n (n / 2 ^ 40 + 1)) ↔
      ∀ M, 0 < M → ¬ Same M 1 →
        (∀ m, 0 < m → m < M → ¬ Same m M) →
        ∃ p, 0 < p ∧ 2 ^ 40 * p ≤ M ∧ Same (3 ^ 42 * p - 5) M := by
  constructor
  · intro hH M hM hnot1 _hleast
    rcases hH M hM with h1 | ⟨p, hp, hplt, hsame⟩
    · exact absurd h1 hnot1
    · refine ⟨p, hp, ?_, ?_⟩
      · have hple : p ≤ M / 2 ^ 40 := by omega
        have h := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 40)).mp hple
        calc 2 ^ 40 * p = p * 2 ^ 40 := by ring
          _ ≤ M := h
      · exact same_trans (same_symm (same_B hp)) (same_symm hsame)
  · intro hR n hn
    by_cases h1 : Same n 1
    · exact Or.inl h1
    · -- Least positive member of the `Same`-class of `n`.
      classical
      have hex : ∃ m, 0 < m ∧ Same m n := ⟨n, hn, same_refl n⟩
      set M := Nat.find hex with hMdef
      obtain ⟨hMpos, hMn⟩ := Nat.find_spec hex
      have hMle : M ≤ n := Nat.find_min' hex ⟨hn, same_refl n⟩
      have hMnot1 : ¬ Same M 1 := by
        intro h
        exact h1 (same_trans (same_symm hMn) h)
      have hleast : ∀ m, 0 < m → m < M → ¬ Same m M := by
        intro m hm hlt hsame
        have hmn : Same m n := same_trans hsame hMn
        have := Nat.find_min' hex ⟨hm, hmn⟩
        omega
      obtain ⟨p, hp, hple, hsame⟩ := hR M hMpos hMnot1 hleast
      refine Or.inr ⟨p, hp, ?_, ?_⟩
      · have hpa : p * 2 ^ 40 ≤ n := by
          calc p * 2 ^ 40 = 2 ^ 40 * p := by ring
            _ ≤ M := hple
            _ ≤ n := hMle
        have hple2 : p ≤ n / 2 ^ 40 :=
          (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 40)).mpr hpa
        omega
      · exact same_trans (same_symm hMn)
          (same_trans (same_symm hsame) (same_symm (same_B hp)))

end CollatzConjecture.PairedOrbitCover
