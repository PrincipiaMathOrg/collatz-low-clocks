import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Per-word uniqueness for arbitrary `c, q` and the lower-arm cap

Abstract core of jackrichardson's note `n-4b343ed185`, Theorems 1 and 3
(verification/formalization of his argument, not a new mechanism).

A licence landing equation, with denominators cleared, is

  `3^r * (A + 9 * S * 3^o * n + 2^L) = 2^(r+L) * (2^e * R + 1)`,

where `A = 3^o * (9c - 1) + K` (`K` is the chart-word constant, so
`2^L * alpha = A` for the note's `alpha`, and the `9 * S * 3^o * n` term is
`2^L * beta * n` for `beta = 9 * S * 3^o / 2^L`), `q` is tied to `S` by
`3^q ∣ S`, and `R = 737 + 2592h` (upper arm) or `R = 82 + 288h`
(lower arm).

For fixed word data `(K, L, o, r, e)` and fixed `c` modulo `3^q`, all upper
solutions have `h` in at most one class modulo `3^(r+o+q-2)`, and all lower
solutions have `h` in at most one class modulo `3^(r+o+q)`.  Hence, as `c`
ranges over its `3^q` classes, at most `3^q` residue classes of `h` occur
modulo `3^(r+o+q-2)` (upper) resp. `3^(r+o+q)` (lower): residue-class
counts only, no density statement.

Explicit remaining links (not proved here): identification of the cleared
equation with the actual licence landing equation (1) of the note
(chart word, constant parity, `alpha`/`beta` from the shortcut orbit),
the combinatorial constraints (P), (D), (E), priced/tariff bounds and the
word-count sum `S(tau)`, existence of licences with transfer `(T')`,
concentration `(C')`, and composition toward `Remaining`/`Q(B)` and either
row-314 callback.  Neither callback is discharged; Collatz is not proved.
-/

namespace PerWordUniqueness

/-- Upper-arm licence landing equation with denominators cleared:
`R = 737 + 2592h`. -/
def Upper (L o r e : ℕ) (K c S n h : ℤ) : Prop :=
  (3 : ℤ) ^ r * ((3 : ℤ) ^ o * (9 * c - 1) + K + 9 * S * (3 : ℤ) ^ o * n + 2 ^ L)
    = 2 ^ (r + L) * (2 ^ e * (737 + 2592 * h) + 1)

/-- Lower-arm licence landing equation with denominators cleared:
`R = 82 + 288h`. -/
def Lower (L o r e : ℕ) (K c S n h : ℤ) : Prop :=
  (3 : ℤ) ^ r * ((3 : ℤ) ^ o * (9 * c - 1) + K + 9 * S * (3 : ℤ) ^ o * n + 2 ^ L)
    = 2 ^ (r + L) * (2 ^ e * (82 + 288 * h) + 1)

/-- Cancelling a power of `3` and a coprime power of `2` from a divisibility. -/
theorem dvd_of_dvd_three_pow_mul_two_pow {a b m : ℕ} {x : ℤ}
    (h : (3 : ℤ) ^ a ∣ (3 : ℤ) ^ b * ((2 : ℤ) ^ m * x)) :
    (3 : ℤ) ^ (a - b) ∣ x := by
  by_cases hab : a ≤ b
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero]
    exact one_dvd x
  · have hab : b < a := Nat.lt_of_not_ge hab
    have hsplit : (3 : ℤ) ^ a = (3 : ℤ) ^ b * (3 : ℤ) ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hsplit] at h
    have hcancel : (3 : ℤ) ^ (a - b) ∣ (2 : ℤ) ^ m * x :=
      (mul_dvd_mul_iff_left (pow_ne_zero b (by norm_num : (3 : ℤ) ≠ 0))).mp h
    have hcop : IsCoprime ((3 : ℤ) ^ (a - b)) ((2 : ℤ) ^ m) :=
      IsCoprime.pow ⟨1, -1, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left hcancel

/-- `c` modulo `3^q` determines `A = 3^o * (9c - 1) + K` modulo
`3^(o+q+2)`. -/
theorem alpha_modEq {o q : ℕ} {K c c' : ℤ}
    (hc : c ≡ c' [ZMOD 3 ^ q]) :
    (3 : ℤ) ^ o * (9 * c - 1) + K ≡ (3 : ℤ) ^ o * (9 * c' - 1) + K
      [ZMOD 3 ^ (o + q + 2)] := by
  rw [Int.modEq_iff_dvd] at hc ⊢
  obtain ⟨d, hd⟩ := hc
  refine ⟨d, ?_⟩
  have hd' : c' - c = (3 : ℤ) ^ q * d := by exact_mod_cast hd
  simp only [pow_add]
  linear_combination (3 : ℤ) ^ o * 9 * hd'

/-- Generic landing uniqueness: if the `h`-coefficient of `R` is
`3^b * 2^t`, then fixed word data and fixed `c` modulo `3^q` determine
`h` modulo `3^(r+o+q+2-b)` (or there is no solution). -/
theorem unique_of_landing {L o r e q b t : ℕ}
    {K c c' S S' n n' h h' u : ℤ}
    (h1 : (3 : ℤ) ^ r *
        ((3 : ℤ) ^ o * (9 * c - 1) + K + 9 * S * (3 : ℤ) ^ o * n + 2 ^ L)
      = 2 ^ (r + L) * (2 ^ e * (u + (3 : ℤ) ^ b * (2 : ℤ) ^ t * h) + 1))
    (h2 : (3 : ℤ) ^ r *
        ((3 : ℤ) ^ o * (9 * c' - 1) + K + 9 * S' * (3 : ℤ) ^ o * n' + 2 ^ L)
      = 2 ^ (r + L) * (2 ^ e * (u + (3 : ℤ) ^ b * (2 : ℤ) ^ t * h') + 1))
    (hS : (3 : ℤ) ^ q ∣ S) (hS' : (3 : ℤ) ^ q ∣ S')
    (hc : c ≡ c' [ZMOD 3 ^ q]) :
    h ≡ h' [ZMOD 3 ^ (r + o + q + 2 - b)] := by
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨s', rfl⟩ := hS'
  rw [Int.modEq_iff_dvd] at hc
  obtain ⟨d, hd⟩ := hc
  have hd' : c' - c = (3 : ℤ) ^ q * d := by exact_mod_cast hd
  obtain ⟨d, rfl⟩ : ∃ d, c' = c + (3 : ℤ) ^ q * d :=
    ⟨d, by rw [← hd']; ring⟩
  have hdiff : (3 : ℤ) ^ (r + o + q + 2)
      ∣ (3 : ℤ) ^ b * ((2 : ℤ) ^ (r + L + e + t) * (h - h')) := by
    refine ⟨s * n - s' * n' - d, ?_⟩
    simp only [pow_add] at h1 h2 ⊢
    linear_combination h2 - h1
  have hdvd := dvd_of_dvd_three_pow_mul_two_pow hdiff
  rw [Int.modEq_iff_dvd]
  obtain ⟨w, hw⟩ := hdvd
  exact ⟨-w, by linear_combination -hw⟩

/-- Theorem 1 of `n-4b343ed185`: upper-arm per-word uniqueness.
`2592 = 3^4 * 2^5`, so `h` is determined modulo `3^(r+o+q-2)`. -/
theorem upper_unique {L o r e q : ℕ} {K c c' S S' n n' h h' : ℤ}
    (h1 : Upper L o r e K c S n h) (h2 : Upper L o r e K c' S' n' h')
    (hS : (3 : ℤ) ^ q ∣ S) (hS' : (3 : ℤ) ^ q ∣ S')
    (hc : c ≡ c' [ZMOD 3 ^ q]) :
    h ≡ h' [ZMOD 3 ^ (r + o + q - 2)] := by
  have e1 : (737 : ℤ) + 2592 * h = 737 + (3 : ℤ) ^ 4 * (2 : ℤ) ^ 5 * h := by ring
  have e2 : (737 : ℤ) + 2592 * h' = 737 + (3 : ℤ) ^ 4 * (2 : ℤ) ^ 5 * h' := by ring
  rw [Upper, e1] at h1
  rw [Upper, e2] at h2
  have hexp : r + o + q + 2 - 4 = r + o + q - 2 := by omega
  rw [← hexp]
  exact unique_of_landing h1 h2 hS hS' hc

/-- Theorem 3 of `n-4b343ed185`: lower-arm per-word uniqueness.
`288 = 3^2 * 2^5`, so `h` is determined modulo `3^(r+o+q)`, with no
factor-9 loss. -/
theorem lower_unique {L o r e q : ℕ} {K c c' S S' n n' h h' : ℤ}
    (h1 : Lower L o r e K c S n h) (h2 : Lower L o r e K c' S' n' h')
    (hS : (3 : ℤ) ^ q ∣ S) (hS' : (3 : ℤ) ^ q ∣ S')
    (hc : c ≡ c' [ZMOD 3 ^ q]) :
    h ≡ h' [ZMOD 3 ^ (r + o + q)] := by
  have e1 : (82 : ℤ) + 288 * h = 82 + (3 : ℤ) ^ 2 * (2 : ℤ) ^ 5 * h := by ring
  have e2 : (82 : ℤ) + 288 * h' = 82 + (3 : ℤ) ^ 2 * (2 : ℤ) ^ 5 * h' := by ring
  rw [Lower, e1] at h1
  rw [Lower, e2] at h2
  have hexp : r + o + q + 2 - 2 = r + o + q := by omega
  rw [← hexp]
  exact unique_of_landing h1 h2 hS hS' hc

/-- Residue-class count from a uniqueness statement: a family of solutions
whose `h` values are pairwise distinct modulo `3^m` has at most `3^q`
members, since `c` modulo `3^q` must already be distinct. -/
theorem card_le_of_unique {ι : Type*} {q m : ℕ} (s : Finset ι)
    (c h : ι → ℤ)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, c i ≡ c j [ZMOD 3 ^ q] →
      h i ≡ h j [ZMOD 3 ^ m])
    (hdist : ∀ i ∈ s, ∀ j ∈ s, h i ≡ h j [ZMOD 3 ^ m] → i = j) :
    s.card ≤ 3 ^ q := by
  haveI : NeZero (3 ^ q) := ⟨pow_ne_zero q (by norm_num)⟩
  calc s.card ≤ (Finset.univ : Finset (ZMod (3 ^ q))).card :=
        Finset.card_le_card_of_injOn (fun i => (c i : ZMod (3 ^ q)))
          (fun i _ => Finset.mem_univ _)
          (fun i hi j hj hij => by
            apply hdist i hi j hj
            apply huniq i hi j hj
            exact (ZMod.intCast_eq_intCast_iff (c i) (c j) (3 ^ q)).mp hij)
    _ = 3 ^ q := by rw [Finset.card_univ, ZMod.card]

/-- Upper-arm residue-class count: at most `3^q` classes of `h` modulo
`3^(r+o+q-2)` occur for fixed word data, as `c` ranges over all classes
modulo `3^q`. -/
theorem upper_card_le {ι : Type*} {L o r e q : ℕ} {K : ℤ} (s : Finset ι)
    (c S n h : ι → ℤ)
    (hsol : ∀ i ∈ s, Upper L o r e K (c i) (S i) (n i) (h i))
    (hS : ∀ i ∈ s, (3 : ℤ) ^ q ∣ S i)
    (hdist : ∀ i ∈ s, ∀ j ∈ s,
      h i ≡ h j [ZMOD 3 ^ (r + o + q - 2)] → i = j) :
    s.card ≤ 3 ^ q :=
  card_le_of_unique s c h
    (fun i hi j hj hc =>
      upper_unique (hsol i hi) (hsol j hj) (hS i hi) (hS j hj) hc)
    hdist

/-- Lower-arm residue-class count: at most `3^q` classes of `h` modulo
`3^(r+o+q)` occur for fixed word data. -/
theorem lower_card_le {ι : Type*} {L o r e q : ℕ} {K : ℤ} (s : Finset ι)
    (c S n h : ι → ℤ)
    (hsol : ∀ i ∈ s, Lower L o r e K (c i) (S i) (n i) (h i))
    (hS : ∀ i ∈ s, (3 : ℤ) ^ q ∣ S i)
    (hdist : ∀ i ∈ s, ∀ j ∈ s,
      h i ≡ h j [ZMOD 3 ^ (r + o + q)] → i = j) :
    s.card ≤ 3 ^ q :=
  card_le_of_unique s c h
    (fun i hi j hj hc =>
      lower_unique (hsol i hi) (hsol j hj) (hS i hi) (hS j hj) hc)
    hdist

#print axioms alpha_modEq
#print axioms upper_unique
#print axioms lower_unique
#print axioms upper_card_le
#print axioms lower_card_le

end PerWordUniqueness
