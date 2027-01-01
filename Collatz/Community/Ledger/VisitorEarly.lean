import Mathlib
import Collatz.Community.Ledger.VisitorSameTime

/-!
# Early visitors on a protected prefix; smaller visitors must arrive late and rise

Follows `VisitorSameTime` (n-d807223981). Under the protected-prefix hypotheses through date `t`
(`x` odd or `≡ 2 mod 3`; every even entry before `t` followed by two odd entries):
* `le_of_early_visitor`: `T^[u] y = T^[t] x` with `u ≤ t` forces `T^[t-u] x ≤ y`
  (merge lemma applied to the shifted owner, which is again protected);
* `smaller_visitor_late`: if also `x ≤ T^[j] x` for all `j ≤ t`, then any `0 < y < x` visiting
  `T^[t] x` arrives at a date `u > t`, and `x ≤ T^[u-t] y`.
-/

namespace CollatzConjecture.VisitorEarly

open CollatzConjecture.VisitorMergeLemma CollatzConjecture.VisitorSameTime

/-- **Early visitors sit above the shifted owner.** Under the protected-prefix hypotheses through
date `t`, any positive `y` with `T^[u] y = T^[t] x` at a date `u ≤ t` satisfies
`T^[t - u] x ≤ y`. -/
theorem le_of_early_visitor {x y t u : ℕ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : x % 2 = 1 ∨ x % 3 = 2) (hut : u ≤ t) (hvis : T^[u] y = T^[t] x)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1)) :
    T^[t - u] x ≤ y := by
  rcases Nat.eq_zero_or_pos u with hu0 | hupos
  · subst hu0
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero] at hvis ⊢
    omega
  set d := t - u with hd
  have hx' : T^[d] x % 2 = 1 ∨ T^[d] x % 3 = 2 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0]; simpa using hx
    · rcases Nat.mod_two_eq_zero_or_one (T^[d] x) with he | ho
      · right
        obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
        rw [hk] at he ⊢
        have hk : T^[k] x % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with hke | hko
          · have := (hrun k (by omega) hke).1 (by omega)
            omega
          · exact hko
        have h2 := T_odd hk
        rw [Function.iterate_succ_apply'] at he ⊢
        omega
      · left; exact ho
  have hv : T^[u] y = T^[u] (T^[d] x) := by
    rw [← Function.iterate_add_apply, show u + d = t by omega]; exact hvis
  by_cases heq : y = T^[d] x
  · omega
  · have hrun' : ∀ i < u, T^[i] (T^[d] x) % 2 = 0 →
        (i + 1 < u → T^[i + 1] (T^[d] x) % 2 = 1) ∧
        (i + 2 < u → T^[i + 2] (T^[d] x) % 2 = 1) := by
      intro i hi he
      simp only [← Function.iterate_add_apply] at he ⊢
      have h := hrun (i + d) (by omega) he
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · have := h.1 (by omega); rwa [show i + 1 + d = i + d + 1 by omega]
      · have := h.2 (by omega); rwa [show i + 2 + d = i + d + 2 by omega]
    exact (lt_of_same_time_visitor (iterate_T_pos hx0 d) hy0 hx' hv heq hrun').le

/-- **Smaller visitors must arrive late and rise.** If moreover the owner never drops below `x`
through date `t`, then any `0 < y < x` with `T^[u] y = T^[t] x` arrives strictly after date `t`,
and its orbit has already reached `x` or more at time `u - t`. -/
theorem smaller_visitor_late {x y t u : ℕ} (hx0 : 0 < x) (hy0 : 0 < y) (hyx : y < x)
    (hx : x % 2 = 1 ∨ x % 3 = 2) (hvis : T^[u] y = T^[t] x)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1))
    (habove : ∀ j ≤ t, x ≤ T^[j] x) :
    t < u ∧ x ≤ T^[u - t] y := by
  have htu : t < u := by
    by_contra h
    have := le_of_early_visitor hx0 hy0 hx (by omega) hvis hrun
    have := habove (t - u) (by omega)
    omega
  exact ⟨htu, le_of_late_visitor hx0 hy0 hx htu.le hvis hrun⟩

end CollatzConjecture.VisitorEarly
