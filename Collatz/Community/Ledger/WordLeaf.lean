import Collatz.Community.Ledger.CrestMulPow

/-!
# Word leaves for the `M_e` cover, in closed form, for every word and every `e`

Part `think-11fe72cb46d1` (source: note `n-ff83474539`, section 1(a)).

A backward word is a `List Bool` (`false` = `a : x ↦ 2x`, `true` = `b : x ↦ (2x-1)/3`), read from the
front. `wordB w` counts the letters `b` and `wordC w` is the offset of the affine map of `w`:
`w` takes `n` to `m` exactly when `2^|w| * n = 3^(wordB w) * m + wordC w`.

The theorems are stated for an arbitrary relation `R` that is reflexive, transitive, contains
`x ↦ shortcutStep x`, and contains the paid step `2m = 3^(e+1) v + 1 ⟹ R v m`; the relation
`Link e` of note `n-ff83474539` section 6 is such a relation, and so is `fun v n => P v → P n` for a
shortcut-invariant label `P` with `MulPow e P`.

* `wordLeaf_back`: `2^|w| n = 3^(wordB w) m + wordC w → R m n`.
* `wordLeaf_paid`: `2^(|w|+1) n = 3^(wordB w + e + 1) v + (2 wordC w + 3^(wordB w)) → R v n`.
* `wordLeaf_lt`: in that situation `2^(|w|+1) < 3^(wordB w + e + 1)` and `0 < n` give `v < n`
  (a direct leaf).
* `wordLeaf_label`: the same for a shortcut-invariant label with `MulPow e P`: `P v → P n`.
-/

namespace CollatzConjecture.WordLeaf

open Function TowerJumpIsCollatz CrestClassSuffices CrestMulPow

/-- Number of letters `b` (`true`) of a backward word. -/
def wordB : List Bool → ℕ
  | [] => 0
  | false :: w => wordB w
  | true :: w => wordB w + 1

/-- Offset of the affine map of a backward word: `2^|w| n = 3^(wordB w) m + wordC w`. -/
def wordC : List Bool → ℕ
  | [] => 0
  | false :: w => wordC w
  | true :: w => 3 * wordC w + 2 ^ w.length

theorem wordLeaf_back {R : ℕ → ℕ → Prop} (hrefl : ∀ n, R n n)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hstep : ∀ x, R x (shortcutStep x)) :
    ∀ (w : List Bool) (n m : ℕ), 2 ^ w.length * n = 3 ^ wordB w * m + wordC w → R m n
  | [], n, m, h => by
    simp [wordB, wordC] at h
    subst h; exact hrefl _
  | false :: w, n, m, h => by
    have h1 : 2 ^ w.length * (2 * n) = 3 ^ wordB w * m + wordC w := by
      simp only [List.length_cons, wordB, wordC, pow_succ] at h
      linarith
    have h2 : R m (2 * n) := wordLeaf_back hrefl htrans hstep w (2 * n) m h1
    have h3 : shortcutStep (2 * n) = n := by
      rw [ss_even (2 * n) (by omega)]; omega
    have h4 := hstep (2 * n)
    rw [h3] at h4
    exact htrans _ _ _ h2 h4
  | true :: w, n, m, h => by
    simp only [List.length_cons, wordB, wordC, pow_succ] at h
    -- h : 2^|w| * 2 * n = 3^(wordB w) * 3 * m + (3 * wordC w + 2^|w|)
    have hpos : 0 < 2 ^ w.length := by positivity
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h; omega
      · exact h0
    have hk : 2 ^ w.length * (2 * n - 1) = 3 * (3 ^ wordB w * m + wordC w) := by
      have : 2 ^ w.length * (2 * n - 1) + 2 ^ w.length = 2 ^ w.length * (2 * n) := by
        rw [← Nat.mul_succ]; congr 1; omega
      nlinarith
    have hcop : Nat.Coprime 3 (2 ^ w.length) := by
      apply Nat.Coprime.pow_right; decide
    have hdvd : 3 ∣ 2 * n - 1 := by
      have : 3 ∣ 2 ^ w.length * (2 * n - 1) := ⟨_, hk⟩
      exact hcop.dvd_of_dvd_mul_left this
    obtain ⟨x, hx⟩ := hdvd
    have h1 : 2 ^ w.length * x = 3 ^ wordB w * m + wordC w := by
      rw [hx] at hk
      have : 3 * (2 ^ w.length * x) = 3 * (3 ^ wordB w * m + wordC w) := by linarith
      omega
    have h2 : R m x := wordLeaf_back hrefl htrans hstep w x m h1
    have h3 : shortcutStep x = n := by
      rw [ss_odd x (by omega)]; omega
    have h4 := hstep x
    rw [h3] at h4
    exact htrans _ _ _ h2 h4

theorem wordLeaf_paid {R : ℕ → ℕ → Prop} (hrefl : ∀ n, R n n)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hstep : ∀ x, R x (shortcutStep x))
    (e : ℕ) (hpaid : ∀ m v, 2 * m = 3 ^ (e + 1) * v + 1 → R v m)
    (w : List Bool) (n v : ℕ)
    (h : 2 ^ (w.length + 1) * n = 3 ^ (wordB w + e + 1) * v + (2 * wordC w + 3 ^ wordB w)) :
    R v n := by
  have hfac : 3 ^ (wordB w + e + 1) * v + 3 ^ wordB w = 3 ^ wordB w * (3 ^ (e + 1) * v + 1) := by
    rw [show wordB w + e + 1 = wordB w + (e + 1) by omega, pow_add]; ring
  have hodd : (3 ^ wordB w) % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  have heven : (3 ^ (e + 1) * v + 1) % 2 = 0 := by
    have h5 : (3 ^ wordB w * (3 ^ (e + 1) * v + 1)) % 2 = 0 := by
      have h' : 2 * (2 ^ w.length * n) =
          3 ^ (wordB w + e + 1) * v + (2 * wordC w + 3 ^ wordB w) := by
        rw [← h, pow_succ]; ring
      rw [← hfac]
      omega
    rw [Nat.mul_mod, hodd] at h5
    simpa using h5
  obtain ⟨m, hm⟩ : ∃ m, 3 ^ (e + 1) * v + 1 = 2 * m := ⟨(3 ^ (e + 1) * v + 1) / 2, by omega⟩
  have h1 : 2 ^ w.length * n = 3 ^ wordB w * m + wordC w := by
    rw [pow_succ] at h
    have : 2 * (2 ^ w.length * n) = 2 * (3 ^ wordB w * m + wordC w) := by
      have : 3 ^ wordB w * (2 * m) = 3 ^ (wordB w + e + 1) * v + 3 ^ wordB w := by
        rw [hfac, hm]
      nlinarith
    omega
  exact htrans _ _ _ (hpaid m v hm.symm) (wordLeaf_back hrefl htrans hstep w n m h1)

theorem wordLeaf_lt (e : ℕ) (w : List Bool) (n v : ℕ) (hn : 0 < n)
    (h : 2 ^ (w.length + 1) * n = 3 ^ (wordB w + e + 1) * v + (2 * wordC w + 3 ^ wordB w))
    (hd : 2 ^ (w.length + 1) < 3 ^ (wordB w + e + 1)) : v < n := by
  by_contra hc
  have hc' : n ≤ v := Nat.le_of_not_lt hc
  have h1 : 3 ^ (wordB w + e + 1) * n ≤ 3 ^ (wordB w + e + 1) * v := Nat.mul_le_mul_left _ hc'
  have h2 : 2 ^ (w.length + 1) * n < 3 ^ (wordB w + e + 1) * n := Nat.mul_lt_mul_of_pos_right hd hn
  have h3 : 3 ^ (wordB w + e + 1) * n ≤
      3 ^ (wordB w + e + 1) * v + (2 * wordC w + 3 ^ wordB w) := le_trans h1 (Nat.le_add_right _ _)
  rw [← h] at h3
  exact absurd h3 (not_le.mpr h2)

theorem wordLeaf_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (e : ℕ)
    (hM : MulPow e P) (w : List Bool) (n v : ℕ)
    (h : 2 ^ (w.length + 1) * n = 3 ^ (wordB w + e + 1) * v + (2 * wordC w + 3 ^ wordB w)) :
    P v → P n := by
  refine wordLeaf_paid (R := fun a b => P a → P b) (fun _ => id) (fun _ _ _ f g x => g (f x))
    (fun x => (hp x).mp) e ?_ w n v h
  intro m v' hm hv
  have hodd : v' % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one v' with h0 | h0
    · exfalso
      have : (3 ^ (e + 1) * v') % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    · exact h0
  have h3 : P (3 ^ e * v') := hM v' hodd hv
  have hodd3 : (3 ^ e * v') % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, hodd]; simp
  have h4 : shortcutStep (3 ^ e * v') = m := by
    rw [ss_odd (3 ^ e * v') hodd3]
    have : 3 * (3 ^ e * v') = 3 ^ (e + 1) * v' := by rw [pow_succ]; ring
    omega
  rw [← h4]
  exact (hp _).mp h3

end CollatzConjecture.WordLeaf
