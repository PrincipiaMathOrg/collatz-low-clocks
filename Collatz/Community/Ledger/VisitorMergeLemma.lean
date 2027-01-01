import Mathlib
import Collatz.Community.Ledger.VisitorAutomatonLemmaP

/-!
# Merge lemma: no smaller same-time preimage for owners whose `E`s are followed by two `O`s

Part lean-f4192cd8c24e, from note n-6681877032 §2 and the landed automaton
`VisitorAutomatonLemmaP` (n-94144cba4f). `T` is the shortcut map. If `x` is odd or `x ≡ 2 (mod 3)`,
`T^[s+1] y = T^[s+1] x` with `T^[s] y ≠ T^[s] x`, and in the parity word of `x` through index `s`
every even entry is followed by odd entries at the next two indices (as far as they are `≤ s`),
then `x < y`.

Proof: the step at `s` is odd for `x` and even for `y`, so `T^[s] y = 3 T^[s] x + 1`. Going backward,
`T^[j] y = 3^e T^[j] x + r`, and each step is a move of `VisitorAutomatonLemmaP.Reach`. The owner
counter is the number of odd indices since the last even one, starting at `2`. An exit below
level `0` would need `r ≡ 1 (mod 3)` at a level-`0` state with counter `≥ 2`, which `no_exit`
forbids; here even `x`-values are `≡ 2 (mod 3)` because an odd step precedes them, or by hypothesis
at index `0`. At index `0`, `inv_of_reach` gives `y ≥ x`, and `y ≠ x` because the orbits merge
only at `s + 1`.
-/

namespace CollatzConjecture.VisitorMergeLemma

open CollatzConjecture.VisitorAutomatonLemmaP

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  unfold T; rw [if_pos h]; omega

theorem T_odd {n : ℕ} (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

/-- The owner counter after `k` backward steps from index `s` (uncapped). -/
def cnt (X : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => if X (s - (k + 1)) % 2 = 0 then 0 else cnt X s k + 1

theorem step_reach {a b : ℕ × ℤ × ℕ} (h : Relation.ReflTransGen Step (1, 1, 2) a)
    (hs : Step a b) : Relation.ReflTransGen Step (1, 1, 2) b := h.tail hs

/-- **Merge lemma.** -/
theorem lt_of_merge {x y s : ℕ} (hx0 : 0 < x) (_hy0 : 0 < y) (hx : x % 2 = 1 ∨ x % 3 = 2)
    (hmerge : T^[s + 1] y = T^[s + 1] x) (hne : T^[s] y ≠ T^[s] x)
    (hrun : ∀ i ≤ s, T^[i] x % 2 = 0 →
      (i + 1 ≤ s → T^[i + 1] x % 2 = 1) ∧ (i + 2 ≤ s → T^[i + 2] x % 2 = 1)) :
    x < y := by
  set X : ℕ → ℕ := fun i => T^[i] x with hXdef
  set Y : ℕ → ℕ := fun i => T^[i] y with hYdef
  have hXs : ∀ i, X (i + 1) = T (X i) := fun i => Function.iterate_succ_apply' T i x
  have hYs : ∀ i, Y (i + 1) = T (Y i) := fun i => Function.iterate_succ_apply' T i y
  have hrun' : ∀ i ≤ s, X i % 2 = 0 →
      (i + 1 ≤ s → X (i + 1) % 2 = 1) ∧ (i + 2 ≤ s → X (i + 2) % 2 = 1) := hrun
  -- even owner values are ≡ 2 mod 3
  have hmod3 : ∀ i ≤ s, X i % 2 = 0 → X i % 3 = 2 := by
    intro i hi he
    rcases i with _ | i
    · have : X 0 = x := rfl
      rw [this] at he ⊢; omega
    · have hprev : X i % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (X i) with h | h
        · have := (hrun' i (by omega) h).1 (by omega); omega
        · exact h
      have := T_odd hprev
      rw [hXs i]; omega
  -- the counter is ≥ 2 before an owner D
  have hcnt : ∀ k, k + 1 ≤ s → X (s - (k + 1)) % 2 = 0 → 2 ≤ cnt X s k := by
    intro k hk he
    rcases k with _ | k
    · simp [cnt]
    · have h1 := (hrun' (s - (k + 2)) (by omega) he).1 (by omega)
      have e1 : s - (k + 2) + 1 = s - (k + 1) := by omega
      rw [e1] at h1
      simp only [cnt, show X (s - (k + 1)) % 2 ≠ 0 by omega, if_false]
      rcases k with _ | k
      · simp [cnt]
      · have h2 := (hrun' (s - (k + 3)) (by omega) he).2 (by omega)
        have e2 : s - (k + 3) + 2 = s - (k + 1) := by omega
        rw [e2] at h2
        simp only [cnt, show X (s - (k + 1)) % 2 ≠ 0 by omega, if_false]
        omega
  -- base: the merge step
  have hbase : X s % 2 = 1 ∧ Y s = 3 * X s + 1 := by
    have hm : T (Y s) = T (X s) := by rw [← hXs, ← hYs]; exact hmerge
    have hne' : Y s ≠ X s := hne
    rcases Nat.mod_two_eq_zero_or_one (X s) with hxe | hxo
    · have h3 := hmod3 s le_rfl hxe
      have ha := T_even hxe
      rcases Nat.mod_two_eq_zero_or_one (Y s) with hye | hyo
      · have := T_even hye; omega
      · have := T_odd hyo; omega
    · have ha := T_odd hxo
      rcases Nat.mod_two_eq_zero_or_one (Y s) with hye | hyo
      · have := T_even hye; exact ⟨hxo, by omega⟩
      · have := T_odd hyo; omega
  -- backward induction
  have main : ∀ k ≤ s, ∃ (e : ℕ) (r : ℤ), Reach e r (cnt X s k) ∧
      ((Y (s - k) : ℕ) : ℤ) = 3 ^ e * (X (s - k) : ℤ) + r := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, 1, Relation.ReflTransGen.refl, ?_⟩
      simp only [Nat.sub_zero, hbase.2]; push_cast; ring
    | succ k ih =>
      intro hk
      obtain ⟨e, r, hR, hrel⟩ := ih (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j = s - (k + 1) := ⟨_, rfl⟩
      have hjk : s - k = j + 1 := by omega
      rw [hjk] at hrel
      rw [← hj]
      have hX1 := hXs j
      have hY1 := hYs j
      have hcdef : cnt X s (k + 1) = if X j % 2 = 0 then 0 else cnt X s k + 1 := by
        simp only [cnt, ← hj]
      rw [hcdef]
      rcases Nat.mod_two_eq_zero_or_one (X j) with hxe | hxo
      · -- owner D
        rw [if_pos hxe]
        have hc2 : 2 ≤ cnt X s k := hcnt k hk (by rw [← hj]; exact hxe)
        have hxa := T_even hxe
        rcases Nat.mod_two_eq_zero_or_one (Y j) with hye | hyo
        · -- (D,D)
          have hya := T_even hye
          refine ⟨e, 2 * r, step_reach hR (Or.inr (Or.inr (Or.inl ⟨hc2, rfl⟩))), ?_⟩
          have e1 : (X j : ℤ) = 2 * (X (j + 1) : ℤ) := by rw [hX1]; exact_mod_cast hxa.symm
          have e2 : (Y j : ℤ) = 2 * (Y (j + 1) : ℤ) := by rw [hY1]; exact_mod_cast hya.symm
          rw [e1, e2, hrel]; ring
        · -- (D,S)
          have hya := T_odd hyo
          have e1 : (X j : ℤ) = 2 * (X (j + 1) : ℤ) := by rw [hX1]; exact_mod_cast hxa.symm
          have e2 : 2 * (Y (j + 1) : ℤ) = 3 * (Y j : ℤ) + 1 := by
            rw [hY1]; exact_mod_cast hya
          rcases e with _ | e
          · -- exit at level 0: impossible
            exfalso
            have h3 := hmod3 j (by omega) hxe
            have hr : r % 3 = 1 := by
              rw [pow_zero, one_mul] at hrel
              have h3' : (X j : ℤ) % 3 = 2 := by exact_mod_cast h3
              omega
            exact no_exit hR hc2 hr
          · have hP' : (3 : ℤ) ^ (e + 1) = 3 * 3 ^ e := by rw [pow_succ]; ring
            have hdiv : 2 * r - 1 = 3 * ((Y j : ℤ) - 3 ^ e * (X j : ℤ)) := by
              rw [hP'] at hrel; rw [e1]; linear_combination e2 - 2 * hrel
            have hr3 : r % 3 = 2 := by omega
            refine ⟨e, (2 * r - 1) / 3, step_reach hR
              (Or.inr (Or.inr (Or.inr ⟨hc2, hr3, by simp, by simp⟩))), ?_⟩
            rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num)]; ring
      · -- owner S
        rw [if_neg (by omega)]
        have hxa := T_odd hxo
        have e1 : 2 * (X (j + 1) : ℤ) = 3 * (X j : ℤ) + 1 := by rw [hX1]; exact_mod_cast hxa
        rcases Nat.mod_two_eq_zero_or_one (Y j) with hye | hyo
        · -- (S,D)
          have hya := T_even hye
          have e2 : (Y j : ℤ) = 2 * (Y (j + 1) : ℤ) := by rw [hY1]; exact_mod_cast hya.symm
          refine ⟨e + 1, 3 ^ e + 2 * r, step_reach hR (Or.inl rfl), ?_⟩
          rw [e2, hrel, pow_succ]; linear_combination (3 ^ e : ℤ) * e1
        · -- (S,S)
          have hya := T_odd hyo
          have e2 : 2 * (Y (j + 1) : ℤ) = 3 * (Y j : ℤ) + 1 := by
            rw [hY1]; exact_mod_cast hya
          have hdiv : 3 ^ e + 2 * r - 1 = 3 * ((Y j : ℤ) - 3 ^ e * (X j : ℤ)) := by
            linear_combination e2 - 2 * hrel - (3 ^ e : ℤ) * e1
          have hc1 : 1 ≤ e → r % 3 = 2 := by
            intro he
            obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
            have : (3 : ℤ) ^ (e' + 1) = 3 * 3 ^ e' := by rw [pow_succ]; ring
            rw [this] at hdiv; omega
          have hc0 : e = 0 → r % 3 = 0 := by
            intro he; subst he; simp at hdiv; omega
          refine ⟨e, (3 ^ e + 2 * r - 1) / 3, step_reach hR (Or.inr (Or.inl ⟨hc1, hc0, rfl⟩)), ?_⟩
          rw [hdiv, Int.mul_ediv_cancel_left _ (by norm_num)]; ring
  -- conclusion at index 0
  obtain ⟨e, r, hR, hrel⟩ := main s le_rfl
  simp only [Nat.sub_self] at hrel
  have hX0 : X 0 = x := rfl
  have hY0 : Y 0 = y := rfl
  rw [hX0, hY0] at hrel
  obtain ⟨h1, -, -⟩ := inv_of_reach hR
  have hxy : y ≠ x := by
    intro h; apply hne; show Y s = X s; simp only [hXdef, hYdef, h]
  rcases pow_cases e with ⟨hp, -⟩ | ⟨hp, -⟩
  · rw [hp] at hrel h1
    have : (x : ℤ) ≤ y := by omega
    have : x ≤ y := by exact_mod_cast this
    omega
  · have hxz : (0 : ℤ) ≤ x := by positivity
    have : (x : ℤ) < y := by nlinarith
    exact_mod_cast this

end CollatzConjecture.VisitorMergeLemma
